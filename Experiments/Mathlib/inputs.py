"""Immutable experiment inputs. Never import pilot.py (it runs the pilot on import)."""
from contextlib import contextmanager
import fcntl
import graphlib
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HOME = ROOT / '.lake/mathlib-eye'
TOOLS = HOME / 'tools'
PILOT = ROOT / '.lake/pilot/mathlib4-4.37.1'
TAG = 'v4.37.1'
REV = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
UPSTREAM = 'https://github.com/leanprover-community/mathlib4.git'
CHAIN = 'leanprover/lean4:' + TAG
DEV = {'Mathlib.Basic.Logic.Basic', 'Mathlib.Data.Nat.Basic', 'Mathlib.Data.List.Basic'}
COUNT = 8786
EXE = ROOT / '.lake/build/bin/eye_corpus'
EYE_LIB = ROOT / '.lake/build/lib/lean'


def encode(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'), allow_nan=False)


def digest(value):
    return hashlib.sha256(value if isinstance(value, bytes) else encode(value).encode()).hexdigest()


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


@contextmanager
def atomic(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False, mode='w', encoding='utf8') as f:
        try:
            yield f
            f.flush()
            os.fsync(f.fileno())
            f.close()
            os.replace(f.name, path)
        finally:
            Path(f.name).unlink(missing_ok=True)


def store(path, obj):
    with atomic(path) as f:
        f.write(encode(obj) + '\n')


def load(path):
    return json.loads(path.read_bytes())


@contextmanager
def exclusive():
    HOME.mkdir(parents=True, exist_ok=True)
    with (HOME / '.lock').open('a') as f:
        fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def directory(name):
    if not re.fullmatch('[a-zA-Z0-9_-]+', name) or name == 'tools' or (HOME / name).is_symlink():
        raise ValueError('invalid or reserved run ID')
    return HOME / name


def command(cwd, *args, stdin=None, output=None):
    env = {k: os.environ[k] for k in ('PATH', 'HOME', 'LANG', 'ELAN_HOME') if k in os.environ}
    env.update(LEAN_NUM_THREADS='4', GIT_TERMINAL_PROMPT='0', MATHLIB_CACHE_DIR=str(cwd.parent / 'cache'))
    return subprocess.run(args, cwd=cwd, input=stdin, text=True, check=True, env=env,
                          stdout=output or subprocess.PIPE, stderr=subprocess.STDOUT if output else None).stdout


def filename(module):
    return module.replace('.', '/') + '.lean'


def sources(base):
    files = sorted(['Mathlib.lean', *(p.relative_to(base).as_posix() for p in (base/'Mathlib').rglob('*.lean'))])
    if len(files) != COUNT or any((base / f).is_symlink() for f in files):
        raise ValueError('unexpected Mathlib source population')
    return {f: sha(base / f) for f in files}


def graph(base, files):
    modules = [f[:-5].replace('/', '.') for f in files]
    data = json.loads(command(base, 'lake', 'env', 'lean', '--deps-json', '--stdin', stdin='\n'.join(files)))
    if len(set(modules)) != len(files) or len(data['imports']) != len(files):
        raise ValueError('missing or duplicate module')
    dag = {}
    for mod, entry in zip(modules, data['imports'], strict=True):
        if entry['errors'] or not entry['result']:
            raise ValueError(f'failed import scan: {mod}')
        imports = entry['result']['imports']
        # The two implicit Init imports (meta and ordinary) are distinct.
        if len({encode(i) for i in imports}) != len(imports):
            raise ValueError(f'duplicate import: {mod}')
        dag[mod] = sorted({i['module'] for i in imports if i['module'].split('.')[0] == 'Mathlib'})
    if set(graphlib.TopologicalSorter(dag).static_order()) != set(modules):
        raise ValueError('missing Mathlib dependency')
    return dag


def paths(tree):
    parts = command(tree, 'lake', 'env', 'printenv', 'LEAN_PATH').strip().split(os.pathsep)
    if not all(parts):
        raise ValueError('empty LEAN_PATH component')
    return [(tree / p).resolve() for p in parts]


def artifacts(base):
    lib = base / '.lake/build/lib/lean'
    return {p.relative_to(lib).with_suffix('.lean').as_posix() for p in lib.glob('Mathlib/**/*.olean')} | (
        {'Mathlib.lean'} if (lib/'Mathlib.olean').is_file() else set())


def ready(base, files):
    missing = files.keys() - artifacts(base)
    if not missing:
        return
    with (base.parent / 'prepare.log').open('a') as log:
        command(base, 'lake', 'exe', 'cache', 'get', output=log)
        if files.keys() - artifacts(base):
            command(base, 'lake', 'build', 'Mathlib', output=log)
        for f in sorted(files.keys() - artifacts(base)):
            command(base, 'lake', 'build', '+' + f[:-5].replace('/', '.'), output=log)
    if files.keys() != artifacts(base):
        raise ValueError('incomplete dependency build')


def fingerprints():
    eye = [ROOT / p for p in ('Eye.lean', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json')]
    eye.extend((ROOT/'Eye').rglob('*.lean'))
    scripts = [p for p in HERE.iterdir() if p.suffix in ('.lean', '.py') and p.name != 'pilot.py']
    return {key: {str(p.relative_to(ROOT)): sha(p) for p in paths}
            for key, paths in [('eye', eye), ('experiment', scripts)]} | {'binary': sha(EXE)}


def identify(base):
    if command(base, 'git', 'rev-parse', 'HEAD').strip() != REV or base.is_symlink():
        raise ValueError('wrong upstream revision')
    if any((d/'lean-toolchain').read_text().strip() != CHAIN for d in [base, ROOT]):
        raise ValueError('wrong toolchain')
    if command(base, 'git', 'status', '--porcelain', '--untracked-files=no'):
        raise ValueError('modified upstream checkout')
    return {'sources': sources(base), 'manifest': sha(base/'lake-manifest.json'), **fingerprints()}


def prepare(run):
    import kimi
    import search
    from sandbox import Sandbox
    if sys.version_info[:2] != (3, 12):
        raise RuntimeError('Python 3.12 required')
    if run.exists() and (run / 'protocol.json').exists():
        raise FileExistsError('protocol already frozen; use smoke or resume')
    if not run.exists():
        run.mkdir(mode=0o700)
    base = run / 'base'
    if not base.exists():
        if any(run.iterdir()):
            raise FileExistsError('refusing unrelated run directory')
        command(run, 'git', 'clone', '--depth', '1', '--branch', TAG, UPSTREAM, 'base')
    pinned = identify(base)
    if PILOT.exists() and sources(PILOT) != pinned['sources']:
        raise ValueError('pilot and upstream source inputs differ')
    ready(base, pinned['sources'])
    dag = graph(base, pinned['sources'])
    if not DEV <= dag.keys() or identify(base) != pinned:
        raise ValueError('upstream changed during preparation')
    options = json.loads(command(ROOT, 'lake', 'env', 'lean', '-DElab.async=false', '--stdin',
                                 stdin='import Eye\nset_option eye.stats true\n#eye_config\n'))
    if options['eye.fuel'] != 64:
        raise ValueError('nonstandard fuel')
    tools = kimi.install(TOOLS)
    box = Sandbox(ROOT, run)
    try:
        protocol = dict(pinned, version=1, revision=REV, toolchain=CHAIN, dev=sorted(DEV),
                        python=platform.python_version(), lean=command(ROOT, 'lean', '--version').strip(),
                        lake=command(ROOT, 'lake', '--version').strip(), codex=tools, sandbox=box.config,
                        options=options, dag=digest(dag), prompt=search.PROMPT,
                        full_prompt=search.FULL_PROMPT, instructions=kimi.INSTRUCTIONS,
                        search=['bare', 'premises:1,4,8', 'intermediates:2', 'sketch', 'term', 'kimi:4+2'],
                        formatting={'width': 100, 'order': ['lines', 'tokens', 'chars', 'utf8']},
                        threads=2, workers=2, asyncElab=False, model='kimi-k3.1-pro')
    finally:
        box.close()
    store(run / 'dag.json', dag)
    store(run / 'protocol.json', protocol)
    store(run / 'state.json', {'phase': 'prepared', 'protocol': digest(protocol)})
    return protocol


def validate(run):
    protocol = load(run / 'protocol.json')
    if digest(protocol) != load(run/'state.json')['protocol'] or digest(load(run/'dag.json')) != protocol['dag']:
        raise ValueError('protocol or graph hash mismatch')
    if any(protocol[k] != v for k, v in identify(run/'base').items()):
        raise ValueError('input mismatch; use a new run ID')
    if protocol['python'] != platform.python_version() or command(ROOT, 'lean', '--version').strip() != protocol['lean']:
        raise ValueError('runtime mismatch')
    return protocol
