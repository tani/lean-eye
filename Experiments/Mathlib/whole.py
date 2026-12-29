"""Reproducible whole-Mathlib Eye experiment. Run from lean-eye."""
import argparse
from collections import Counter
from contextlib import closing
import graphlib
import platform
import resource
import signal
import sys
import time

from corpus import Corpus
from inputs import (DEV, EYE_LIB, ROOT, TOOLS, digest, directory, encode, exclusive, filename,
                    load, paths, prepare, sha, store, validate)
import kimi
import ledger
import metrics
import release
from sandbox import Sandbox, ChildError
from trials import Trials


def cpu():
    own = resource.getrusage(resource.RUSAGE_SELF)
    child = resource.getrusage(resource.RUSAGE_CHILDREN)
    return sum(r.ru_utime+r.ru_stime for r in (own, child))


def update(run, phase, **fields):
    state = load(run/'state.json')
    now = time.time()
    if phase not in ('paused', 'inventory') and state['phase'] == 'paused':
        state.pop('last', None)
        state.pop('reason', None)
    if phase == 'inventory':
        state.update(started=now, cpu_start=cpu(), prior_elapsed=state.get('elapsed_seconds', 0),
                     prior_cpu=state.get('process_seconds', 0))
    if 'started' in state:
        state['elapsed_seconds'] = state['prior_elapsed'] + now - state['started']
        state['process_seconds'] = state['prior_cpu'] + cpu() - state['cpu_start']
    state.update(fields)
    store(run/'state.json', dict(state, phase=phase, updated=now))
    print(phase, flush=True)


def status(run):
    state = load(run/'state.json') if (run/'state.json').exists() else {'phase': 'not prepared'}
    for label, folder in [('smoke', run/'smoke'), ('population', run)]:
        path = folder/'state.sqlite3'
        if path.exists():
            state[label] = ledger.status(path)
    return state


def api(run, protocol):
    if kimi.install(TOOLS) != protocol['codex']:
        raise ValueError('changed Codex installation')
    return kimi.Client(ROOT.parent/'.env', TOOLS)


def anchors(units):
    counts = Counter(u['decl'] for u in units)
    if counts['Nat.succ_injective'] != 1 or counts['List.eq_replicate_length'] != 2:
        raise RuntimeError('development inventory missing a theorem or equation branch')
    fields = {u['original'] for u in units if u['decl'] == 'Nat.instLinearOrder'}
    required = {'@Nat.le_refl','@Nat.le_trans','@Nat.le_antisymm','@Nat.le_total','@Nat.lt_iff_le_and_not_ge'}
    if not required <= fields:
        raise RuntimeError(f'missing proof fields: {sorted(required-fields)}')


def audit_one(trials, module, dependencies, tree=None):
    c = trials.c
    record = c.records(module)
    selected = trials.selections(module, complete=tree is not None)
    source, mapped = release.render(c.source(module), record['summary']['import_at'], selected)
    if tree and source != (tree/filename(module)).read_bytes():
        raise ValueError(f'non-proof text or replacement changed: {module}')
    start = time.monotonic()
    rows = c.audit(module, source, mapped, dependencies, partial=tree is None)
    before = {u['id']: set(u['axioms']) for u in record['units']}
    axioms = {r['id']: {'added': sorted(set(r['axioms']) - before[r['id']]),
                        'removed': sorted(before[r['id']] - set(r['axioms']))} for r in rows[:-1]}
    return dict(sha256=digest(source), units=len(mapped), axioms=axioms,
                declarations=len(rows[-1]['declarations']), seconds=time.monotonic()-start)


def smoke(trials):
    c = trials.c
    modules = sorted(DEV)
    update(c.run, 'smoke: connectivity')
    with api(c.run, c.protocol) as client:
        try:
            if not (c.directory/'connection.json').exists():
                result, = client.wave(['For Lean `example (P : Prop) (h : P) : P := by exact h`, '
                                       'return exactly {"proof":"by eye"}.'])
                if result['answer'] != {'proof': 'by eye'}:
                    raise kimi.Paused('unexpected connectivity response')
                store(c.directory/'connection.json', result['stats'])
            update(c.run, 'smoke: inventory')
            c.inventory(modules)
            units = [u for m in modules for u in c.records(m)['units']]
            anchors(units)
            update(c.run, 'smoke: fixed')
            c.parallel(modules, trials.fixed)
            sample = [u['id'] for u in units if u['goal'] and u['goals'] == 1][:25]
            if len(sample) != 25:
                raise RuntimeError('insufficient development examples for ramp')
            update(c.run, 'smoke: ramp')
            client.width = 1
            trials.agents(modules, client, sample=set(sample))
        finally:
            history = c.directory/'waves.json'
            store(history, (load(history) if history.exists() else []) + client.history)
    update(c.run, 'smoke: combined verification')
    c.parallel(modules, lambda m: trials.select(m, ramp=True))
    selected = [p for _, _, state, p in c.db.rows('selected') if state == 'verified']
    adopted = sum(p['method'] == 'kimi' for p in selected)
    if not adopted:
        raise RuntimeError('no verified Kimi proof adopted in smoke')
    c.parallel(modules, lambda m: store(c.directory/'audit'/f'{m}.json',
                                       audit_one(trials, m, [EYE_LIB, *c.original])))
    summary = dict(protocol=digest(c.protocol), total=len(units), verified=len(selected),
                   unsolved=len(units)-len(selected), adopted=adopted, waves=load(history))
    store(c.directory/'passed.json', summary)
    update(c.run, 'smoke passed', smoke_hash=digest(summary))
    return summary


class Selections:
    """Release consumes one module at a time, not a second copy of the inventory."""
    def __init__(self, trials, modules):
        self.trials, self.modules = trials, modules

    def keys(self):
        return set(self.modules)

    def items(self):
        for m in self.modules:
            yield m, self.trials.selections(m)


def aggregate(trials, modules, tree=None, validated=()):
    c = trials.c
    if sha(c.directory/'inventory.jsonl') != load(c.directory/'inventory.sha256'):
        raise ValueError('inventory digest mismatch')
    state = load(c.run/'state.json')
    extra = dict(modules=modules, validated=validated, machine=platform.machine(), system=platform.system(),
                 workers=c.workers, threads=c.protocol['threads'],
                 original_seconds=sum(r['seconds'] for _, _, s, r in c.db.rows('scan') if s=='verified'),
                 elapsed_seconds=state.get('elapsed_seconds', 0),
                 process_seconds=state.get('process_seconds', 0))
    if tree:
        extra['trees'] = [c.base, tree]
    return metrics.report(c.directory, c.db, DEV, bool(validated), extra)


def audit(trials, modules, tree, replay=False):
    c = trials.c
    deps = paths(tree)
    if any(p.is_relative_to(c.base) for p in deps) or EYE_LIB not in deps:
        raise ValueError('wrong integrated search path')
    folder = c.directory/'audit'
    def check(m):
        result = audit_one(trials, m, deps, tree)
        path = folder/f'{m}.json'
        if replay:
            expected = load(path)
            if any(result[k] != expected[k] for k in ('sha256','units','declarations','axioms')):
                raise ValueError(f'audit drift: {m}')
        else:
            store(path, result)
    c.parallel(modules, check)


def replay(trials, modules, tree):
    c = trials.c
    expected = load(c.run/'materialized.json')['files']
    if any(sha(tree/name) != checksum for name,checksum in expected.items()):
        raise ValueError('tree differs from saved materialization')
    if not release._manifest_ok(load(c.base/'lake-manifest.json'), load(tree/'lake-manifest.json')):
        raise ValueError('integrated dependency drift')
    start = time.monotonic()
    audit(trials, modules, tree, replay=True)
    replay_time = time.monotonic()-start
    prior = load(c.run/'metrics.json')
    selected_hash = sha(c.run/'selected.jsonl')
    result = aggregate(trials, modules, tree, ['selected'])
    if selected_hash != sha(c.run/'selected.jsonl') or any(prior[k] != result[k] for k in
            ('all','evaluation','development','modules','whole_files')):
        raise ValueError('replay metrics or choices differ')
    store(c.run/'replay.json', dict(seconds=replay_time, modules=len(modules), selected=selected_hash))
    return result['all']


def build(trials, modules):
    c = trials.c
    while True:
        tree = release.materialize(ROOT, c.run, modules, Selections(trials, modules), c.protocol)
        try:
            release.build(tree, modules)
            return tree
        except release.BuildFailure as exc:
            # A successful original-dependency probe is not an integrated success.
            module = exc.module
            deps = paths(tree)
            if any(p.is_relative_to(c.base) for p in deps):
                raise RuntimeError('original dependency in build repair')
            record = c.records(module)
            failed = trials.selections(module)
            fingerprint = digest({i:r['hash'] for i,r in failed.items()})
            marker = c.directory/'repairs'/f'{module}-{fingerprint}.json'
            if marker.exists() or not failed:
                raise
            store(marker, {'module': module, 'selection': fingerprint})
            if not trials.repair(module, record, deps, failed, lambda: api(c.run, c.protocol)):
                raise
            trials.fuels(module)


def run_all(trials, modules):
    c = trials.c
    smoke_record = load(c.run/'smoke/passed.json')
    if (smoke_record['protocol'] != digest(c.protocol) or
            digest(smoke_record) != load(c.run/'state.json')['smoke_hash']):
        raise ValueError('missing or invalid smoke gate')
    update(c.run, 'inventory')
    inventory = c.inventory(modules)
    update(c.run, 'fixed', inventory=inventory)
    c.parallel(modules, trials.fixed)
    update(c.run, 'kimi')
    with api(c.run, c.protocol) as client:
        try:
            trials.agents(modules, client)
        finally:
            store(c.run/'waves.json', client.history)
    update(c.run, 'combined verification')
    c.parallel(modules, trials.select)
    update(c.run, 'fuel sensitivity')
    c.parallel(modules, trials.fuels)
    result = aggregate(trials, modules)
    if not result['all']['conditions']['selected']['complete']:
        raise RuntimeError('unresolved proofs: see unsolved.jsonl; release prohibited')
    update(c.run, 'integrated build')
    tree = build(trials, modules)
    update(c.run, 'audit')
    audit(trials, modules, tree)
    aggregate(trials, modules, tree, ['selected'])
    update(c.run, 'offline replay')
    summary = replay(trials, modules, tree)
    validate(c.run)
    release.promote(ROOT, c.run, tree, c.protocol)
    update(c.run, 'complete')
    return summary


def execute(action, run):
    if action == 'status':
        return status(run)
    if action == 'prepare':
        protocol = prepare(run)
        return dict(protocol=digest(protocol), sources=len(protocol['sources']), backend=protocol['sandbox']['backend'])
    protocol = validate(run)
    state = load(run/'state.json')
    modules = list(graphlib.TopologicalSorter(load(run/'dag.json')).static_order())
    if action == 'run' and (run/'state.sqlite3').exists():
        raise ValueError('existing production state: use resume')
    if action in ('run','resume') and 'smoke_hash' not in state:
        raise ValueError('must pass smoke first')
    if action == 'resume' and not (run/'state.sqlite3').exists():
        raise ValueError('no production ledger')
    if action == 'smoke' and 'smoke_hash' in state:
        return load(run/'smoke/passed.json')
    if state['phase']=='complete' and action not in ('report','replay'):
        raise ValueError('completed experiment')
    folder = run/'smoke' if action == 'smoke' else run
    folder.mkdir(exist_ok=True)
    if action in ('report','replay') and not (folder/'inventory.jsonl').is_file():
        raise ValueError('no frozen inventory yet')
    with closing(ledger.Ledger(folder/'state.sqlite3', digest(protocol))) as db:
        if action not in ('report','replay'):
            db.resume()
        if action == 'report':
            complete = state['phase'] == 'complete'
            tree = ROOT.parent/release.FINAL if complete else None
            trials = Trials(Corpus(run, folder, protocol, None, db))
            return aggregate(trials, modules, tree, ['selected'] if complete else [])['all']
        with closing(Sandbox(ROOT, run, protocol['sandbox'])) as box:
            trials = Trials(Corpus(run, folder, protocol, box, db))
            if action == 'replay':
                if state['phase'] != 'complete':
                    raise ValueError('no complete audited release to replay')
                return replay(trials, modules, ROOT.parent/release.FINAL)
            return smoke(trials) if action == 'smoke' else run_all(trials, modules)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['prepare','smoke','run','resume','status','report','replay'])
    parser.add_argument('--run', required=True)
    args = parser.parse_args()
    run = directory(args.run)
    if args.action == 'status':
        print(encode(status(run)))
        return 0
    with exclusive():
        try:
            print(encode(execute(args.action, run)))
            return 0
        except (KeyboardInterrupt, Exception) as error:
            if args.action in ('smoke','run','resume') and (run/'state.json').exists():
                state = load(run/'state.json')
                if state['phase'] not in ('complete','prepared','smoke passed'):
                    update(run, 'paused', last=state['phase'], reason=type(error).__name__)
            print(f'{type(error).__name__}: {error}', file=sys.stderr)
            if isinstance(error, ChildError) and error.results:
                print(encode(error.results[-1])[:2000], file=sys.stderr)
            return 1


if __name__ == '__main__':
    signal.signal(signal.SIGTERM, signal.default_int_handler)
    sys.exit(main())
