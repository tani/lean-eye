"""Splice accepted Eye proofs into a fresh Mathlib tree, build it and promote it.

`root` is lean-eye and `run` the run directory holding the pristine `base` clone.
The tree under construction is a sibling of `root`, so that its
`require Eye from "../lean-eye"` resolves; nothing is ever written into `base`.
"""
import json
import os
import re
import shutil
import signal
import subprocess
import tempfile
from pathlib import Path
from urllib.parse import urlsplit

from inputs import atomic, digest, encode, load, sha, store
from kimi import load_env

NOTICE = b"-- Modified for the mathlib4-by-eye experiment.\n"
IMPORT = b"\nimport Eye\n"
# The only options a rewritten command may be wrapped in.
OPTIONS = frozenset(("eye.suggestions", "eye.grind.suggestions"))
FINAL = "mathlib4-by-eye"
RECORDS = "ByEye"
MANIFEST = "lake-manifest.json"
OWNER = ".lake/by-eye-owner.json"
STAMP = ".lake/by-eye-build.json"
LOG = ".lake/by-eye-build.log"
REQUIRE = 'require Eye from "../lean-eye"'
SELECTED_KEYS = frozenset((
    "id", "module", "decl", "kind", "goals", "source_sha256", "original", "source", "hints", "hash",
    "method", "classification", "lines", "chars", "tokens", "seconds", "heartbeats", "start", "end",
    "kimi", "line"))
# `sandbox` describes the local machine and is not part of the public record.
PRIVATE_PROTOCOL = frozenset(("sandbox",))


class ReleaseError(RuntimeError):
    pass


class BuildFailure(ReleaseError):
    """Lean rejected `module`; `diagnostic` is its block of the Lake log."""

    def __init__(self, module, diagnostic):
        super().__init__(f"{module} failed to build\n{diagnostic}")
        self.module, self.diagnostic = module, diagnostic


def module_file(module):
    return "/".join(module.split(".")) + ".lean"


def partial_path(root, run):
    return root.parent / f".{FINAL}-{run.name}.partial"


def _notice_offset(source):
    """The notice goes below the leading copyright comment, if there is one."""
    if not source.startswith(b"/-"):
        return 0
    depth = 0
    for match in re.finditer(rb"/-|-/", source):
        depth += 1 if match[0] == b"/-" else -1
        if not depth:
            newline = source.find(b"\n", match.end())
            if newline < 0:
                break
            return newline + 1
    raise ReleaseError("unterminated header comment")


def _insertions(helpers, options):
    """Validate the blocks to insert, listing helpers before options."""
    blocks = []
    for anchor, block in (helpers or {}).items():
        if not isinstance(block, (bytes, str)):
            raise ReleaseError(f"helpers at {anchor}: expected text")
        try:
            if isinstance(block, str):
                block = block.encode()
            else:
                block.decode()
        except UnicodeError:
            raise ReleaseError(f"helpers at {anchor}: invalid UTF-8") from None
        if block:
            blocks.append((anchor, "helpers", block if block.endswith(b"\n") else block + b"\n"))
    for anchor, keys in (options or {}).items():
        if (not isinstance(keys, (list, tuple))
                or not all(isinstance(key, str) and key in OPTIONS for key in keys)
                or len(set(keys)) != len(keys)):
            raise ReleaseError(f"options at {anchor}: expected distinct keys out of {sorted(OPTIONS)}")
        if keys:
            block = "".join(f"set_option {key} true in\n" for key in keys).encode()
            blocks.append((anchor, "options", block))
    return blocks


def render(source, import_at, selections, *, helpers=None, options=None):
    """Return the rewritten module and the selections relocated into it.

    Offsets are UTF-8 bytes into `source`; `import Eye` and the modification
    notice are added exactly when something is replaced or inserted. `helpers`
    maps a command's start offset to the source inserted before that command and
    `options` maps it to the `OPTIONS` keys that are set for that command only.
    """
    if helpers or options:
        return render_refactor(source, import_at, selections, helpers, options)[:2]
    return _render(source, import_at, selections, [], IMPORT, NOTICE)[:2]


def render_refactor(source, import_at, selections, helpers=None, options=None, *, private_exports=()):
    """`render` that also reports where the inserted blocks landed.

    Returns `(result, relocated, placed_helpers, placed_options)`; the last two list
    the `{"anchor", "start", "end"}` byte ranges of `result` in source order, where
    `anchor` is the offset into `source` that keyed the block. Whether an anchor
    starts a command is for the caller to check.
    """
    blocks = _insertions(helpers, options)
    imports = IMPORT
    # Both plain Eye's portfolio and eye_prop emit private Eye.valuation.
    # Public meta definitions can reuse specializations from Reflection;
    # Lean 4.37.1 requires those to be accessible to downstream modules.
    if re.search(rb"(?m)^module\b", source[:import_at]):
        if re.search(rb"\bmeta\b", source):
            imports += b"public meta import Eye.Heuristic.Reflection\n"
        imports += b"import all Eye.Heuristic.Reflection\n"
    # Trusted scan offsets only, not an agent-selectable option. Mirror
    # Frontend.needsAsync while keeping the library synchronous by default.
    if selections or blocks:
        blocks.extend((pos, "options", b"set_option Elab.async true in\n") for pos in private_exports)
    return _render(source, import_at, selections, blocks, imports, b"-- Modified for mathlib4-by-eye.\n")


def _render(source, import_at, selections, blocks, imports, notice):
    if not selections and not blocks:
        return source, {}, [], []
    source_hash = digest(source)
    notice_at = _notice_offset(source)
    if not notice_at <= import_at <= len(source):
        raise ReleaseError(f"import offset {import_at} outside the module body")
    # Sorting is stable: at one offset the header lines, helpers and options keep this order.
    edits = [(notice_at, notice_at, notice, None, None), (import_at, import_at, imports, None, None)]
    for anchor, kind, block in blocks:
        if type(anchor) is not int or not import_at <= anchor < len(source):
            raise ReleaseError(f"{kind} at {anchor!r}: offset outside the module body")
        if source[anchor] & 0xC0 == 0x80:
            raise ReleaseError(f"{kind} at {anchor}: offset splits a character")
        edits.append((anchor, anchor, block, kind, anchor))
    for uid, item in selections.items():
        start, end = item["start"], item["end"]
        if item["source_sha256"] != source_hash or item["import_at"] != import_at:
            raise ReleaseError(f"{uid}: stale selection")
        if not import_at < start < end <= len(source) or not import_at <= item["measure_start"] <= start:
            raise ReleaseError(f"{uid}: invalid range {start}:{end}")
        # A range splitting a UTF-8 sequence starts or ends on a continuation byte.
        if any(at < len(source) and source[at] & 0xC0 == 0x80 for at in (start, end)):
            raise ReleaseError(f"{uid}: range splits a character")
        if "original" in item and source[start:end] != item["original"].encode():
            raise ReleaseError(f"{uid}: original text mismatch")
        edits.append((start, end, item["source"].encode(), "unit", uid))
    edits.sort(key=lambda edit: edit[:2])

    chunks, placed = [], []
    inserted = {"helpers": [], "options": []}
    position = length = 0
    for start, end, text, kind, key in edits:
        if start < position:
            raise ReleaseError(f"{key}: overlapping replacements")
        new_start = length + start - position
        if kind == "unit":
            gap = start - selections[key]["measure_start"]
            if gap > start - position:
                raise ReleaseError(f"{key}: delimiter inside another replacement")
            placed.append((key, new_start, new_start + len(text), new_start - gap))
        elif kind:
            inserted[kind].append({"anchor": key, "start": new_start, "end": new_start + len(text)})
        chunks += source[position:start], text
        length += start - position + len(text)
        position = end
    chunks.append(source[position:])
    result = b"".join(chunks)

    relocated = {}
    line, counted = 1, 0
    for uid, start, end, measure_start in placed:
        line += result.count(b"\n", counted, measure_start)
        counted = measure_start
        relocated[uid] = dict(selections[uid], start=start, end=end, measure_start=measure_start,
                              line=line)
    return result, relocated, inserted["helpers"], inserted["options"]


def _lakefile(source):
    """Require the sibling Eye package and elaborate `Mathlib` synchronously."""
    lines = source.decode().split("\n")
    requires = [i for i, line in enumerate(lines) if line.startswith("require ")]
    if not requires:
        raise ReleaseError("lakefile.lean has no require group")
    after = requires[-1] + 1
    while after < len(lines) and lines[after].startswith((" ", "\t")):
        after += 1
    lines.insert(after, REQUIRE)
    text, count = re.subn(
        r"(?m)^(lean_lib Mathlib where\n(?:(?:[ \t].*)?\n)*?[ \t]+leanOptions := mathlibLeanOptions)$",
        r"\1.push ⟨`Elab.async, false⟩", "\n".join(lines))
    if count != 1:
        raise ReleaseError("lakefile.lean: unexpected `lean_lib Mathlib` configuration")
    return NOTICE + text.encode()


def _manifest_ok(original, updated):
    """`updated` is `original` plus exactly the path dependency on Eye."""
    def pins(manifest):
        return {package["name"]: tuple(package.get(key) for key in ("type", "url", "rev", "subDir", "dir"))
                for package in manifest["packages"]}

    before, after = pins(original), pins(updated)
    return (len(after) == len(updated["packages"])
            and after.pop("Eye", None) == ("path", None, None, None, "../lean-eye") and after == before)


def _verify_inputs(root, base, protocol):
    pinned = protocol["eye"]
    required = {"Eye.lean", "lean-toolchain", "lakefile.toml",
                *(p.relative_to(root).as_posix() for p in (root / "Eye").rglob("*.lean"))}
    if missing := required - pinned.keys():
        raise ReleaseError(f"protocol does not pin Eye files: {sorted(missing)}")
    for name, expected in pinned.items():
        if not (root / name).is_file() or sha(root / name) != expected:
            raise ReleaseError(f"Eye input changed: {name}")
    if sha(base / MANIFEST) != protocol["manifest"]:
        raise ReleaseError("upstream lake-manifest.json changed")
    if (base / "lean-toolchain").read_bytes() != (root / "lean-toolchain").read_bytes():
        raise ReleaseError("Mathlib and Eye toolchains differ")


def _git(directory, *args):
    env = {key: os.environ[key] for key in ("PATH", "HOME") if key in os.environ}
    result = subprocess.run(["git", "-C", str(directory), *args], env=env, capture_output=True)
    if result.returncode:
        raise ReleaseError(f"git {' '.join(args)}: {result.stderr.decode(errors='replace').strip()}")
    return result.stdout


def _tracked(base):
    """Map each published upstream path to its permission bits. CI workflows stay behind."""
    _git(base, "diff", "--quiet", "--no-ext-diff")
    files = {}
    for entry in _git(base, "ls-files", "--stage", "-z").decode().split("\0")[:-1]:
        info, name = entry.split("\t", 1)
        mode = info.split(" ", 1)[0]
        if name.startswith((".github/", f"{RECORDS}/")):
            continue
        if mode not in ("100644", "100755"):
            raise ReleaseError(f"unsupported upstream entry {name} ({mode})")
        files[name] = 0o755 if mode == "100755" else 0o644
    return files


def _owner(run, protocol):
    return {"run": str(run), "protocol": digest(protocol)}


def _claim(tree, owner):
    """Create the tree, or confirm that an earlier call with the same inputs did."""
    marker = tree / OWNER
    if tree.is_symlink() or tree.exists():
        if tree.is_symlink() or not marker.is_file() or load(marker) != owner:
            raise ReleaseError(f"refusing to overwrite foreign tree {tree}")
        return
    tree.mkdir()
    store(marker, owner)


def _copy_packages(base, tree):
    """Reuse the dependencies (not Mathlib) already built at the manifest revisions."""
    manifest = load(base / MANIFEST)
    packages = Path(manifest.get("packagesDir", ".lake/packages"))
    for package in manifest["packages"]:
        name = package["name"]
        target = tree / packages / name
        if package["type"] == "path" or target.exists():  # Path packages are tracked sources.
            continue
        source = base / packages / name
        if package["type"] != "git" or not source.is_dir():
            raise ReleaseError(f"dependency {name} is not available in the upstream checkout")
        if _git(source, "rev-parse", "HEAD").decode().strip() != package["rev"]:
            raise ReleaseError(f"dependency {name} is not at its manifest revision")
        target.parent.mkdir(parents=True, exist_ok=True)
        staging = target.parent / f".{name}.copying"
        shutil.rmtree(staging, ignore_errors=True)
        shutil.copytree(source, staging, symlinks=True)
        staging.rename(target)


def _sync(path, data, mode, scratch):
    """Atomically give `path` this content, leaving identical files untouched."""
    if path.is_symlink():
        raise ReleaseError(f"refusing to write through symlink {path}")
    if path.is_file() and path.read_bytes() == data:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=scratch, delete=False) as handle:
        handle.write(data)
    os.chmod(handle.name, mode)
    os.replace(handle.name, path)


def materialize(root, run, modules, selections, protocol):
    """Write the rewritten source tree for `selections` and return its path.

    Calling again for the same run and protocol updates the tree in place and keeps
    `.lake`, so a build repair only recompiles what changed.
    """
    root, run = root.resolve(), run.resolve()
    base = run / "base"
    if root.name != "lean-eye" or not re.fullmatch(r"[a-zA-Z0-9_-]+", run.name):
        raise ReleaseError("root must be lean-eye and the run ID alphanumeric")
    _verify_inputs(root, base, protocol)
    tracked = _tracked(base)
    sources = protocol["sources"]
    files = {module: module_file(module) for module in modules}
    if stray := selections.keys() - files.keys():
        raise ReleaseError(f"selections for unknown modules: {sorted(stray)}")
    if missing := [name for name in files.values() if name not in sources or name not in tracked]:
        raise ReleaseError(f"modules without pinned sources: {missing[:5]}")
    for name, expected in sources.items():
        if sha(base / name) != expected:
            raise ReleaseError(f"upstream source changed: {name}")

    # Render everything before touching the tree, so a bad selection changes nothing.
    changed = {"lakefile.lean": _lakefile((base / "lakefile.lean").read_bytes())}
    accepted = {}
    for module, items in selections.items():
        if not items:
            continue
        name = files[module]
        import_at = next(iter(items.values()))["import_at"]
        changed[name] = render((base / name).read_bytes(), import_at, items)[0]
        accepted.update((uid, digest(item["source"].encode())) for uid, item in items.items())

    tree = partial_path(root, run)
    _claim(tree, _owner(run, protocol))
    (tree / STAMP).unlink(missing_ok=True)
    shutil.rmtree(tree / RECORDS, ignore_errors=True)
    _copy_packages(base, tree)
    written = {}
    for name, mode in tracked.items():
        data = changed[name] if name in changed else (base / name).read_bytes()
        if name == MANIFEST:
            # `build` adds Eye to the manifest; keep that update across repairs.
            current = tree / name
            if current.is_file() and _manifest_ok(json.loads(data), load(current)):
                continue
        else:
            written[name] = digest(data)
        _sync(tree / name, data, mode, tree / ".lake")
    store(run / "materialized.json",
          {"files": written, "changed": sorted(changed), "accepted": accepted})
    return tree


def _files(tree):
    """Publishable source files: everything but Lake output, Git data and our records."""
    for directory, subdirectories, names in os.walk(tree):
        here = Path(directory)
        if here == tree:
            subdirectories[:] = [d for d in subdirectories if d not in (".lake", ".git", RECORDS)]
        for name in [*names, *(d for d in subdirectories if (here / d).is_symlink())]:
            yield (here / name).relative_to(tree).as_posix()


def _tree_digest(tree):
    return digest({name: sha(tree / name) for name in _files(tree)})


def _environment():
    """A clean environment: no inherited `LEAN_PATH`, credentials or artifact cache."""
    keep = ("PATH", "HOME", "ELAN_HOME", "LANG", "LC_ALL", "TMPDIR")
    env = {key: os.environ[key] for key in keep if key in os.environ}
    env.update(LEAN_NUM_THREADS="4", MATHLIB_NO_CACHE_ON_UPDATE="1", LAKE_ARTIFACT_CACHE="false",
               GIT_TERMINAL_PROMPT="0")
    return env


def _lake(tree, modules, *args):
    """Run Lake, appending to the build log; attribute failures to the first bad module."""
    log = tree / LOG
    with log.open("ab") as output:
        offset = output.tell()
        process = subprocess.Popen(["lake", *args], cwd=tree, env=_environment(), stdout=output,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            process.wait()
        except BaseException:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            raise
    with log.open("rb") as handle:
        handle.seek(offset)
        text = handle.read().decode(errors="replace")
    command = " ".join(args[:4])
    if "PANIC" in text:
        raise ReleaseError(f"`lake {command}` panicked; see {log}")
    if not process.returncode:
        return
    for match in re.finditer(r"^✖ \[\d+/\d+\] \S+ (\S+)", text, re.M):
        module = match[1].split(":")[0]
        if module in modules:
            end = re.compile(r"^(?:[✔✖⚠ℹ] \[|Some required)", re.M).search(text, match.end())
            raise BuildFailure(module, text[match.start():end.start() if end else None][:8000])
    raise ReleaseError(f"`lake {command}` failed without a module diagnostic; see {log}\n"
                       f"{text[-2000:]}")


def _update_eye(tree, known):
    """Add the sibling Eye to the manifest, keeping every other pin and the toolchain."""
    original = load(tree / MANIFEST)
    if any(package["name"] == "Eye" for package in original["packages"]):
        return
    toolchain = (tree / "lean-toolchain").read_bytes()
    _lake(tree, known, "--keep-toolchain", "update", "Eye")
    if not _manifest_ok(original, load(tree / MANIFEST)) or (
            tree / "lean-toolchain").read_bytes() != toolchain:
        raise ReleaseError("`lake update Eye` changed other dependencies or the toolchain")


def build(tree, modules):
    """Build `Mathlib` and every module from the rewritten sources alone."""
    tree = tree.resolve()
    if not (tree / OWNER).is_file():
        raise ReleaseError(f"not a materialized tree: {tree}")
    (tree / STAMP).unlink(missing_ok=True)
    targets = sorted(modules)
    known = frozenset(targets)
    _update_eye(tree, known)
    sources = _tree_digest(tree)
    _lake(tree, known, "--no-cache", "--no-ansi", "build", "Mathlib")
    # Also checks modules unreachable from the root; up-to-date ones are no-ops.
    for start in range(0, len(targets), 1000):
        _lake(tree, known, "--no-cache", "--no-ansi", "build",
              *("+" + module for module in targets[start:start + 1000]))
    library = tree / ".lake/build/lib/lean"
    if absent := [m for m in targets if not (library / module_file(m)).with_suffix(".olean").is_file()]:
        raise ReleaseError(f"modules left unbuilt: {absent[:5]}")
    if _tree_digest(tree) != sources:
        raise ReleaseError("sources changed during the build")
    store(tree / STAMP, {"sources": sources, "modules": targets})


def _complete_selection(run, accepted):
    """Require a fully verified, audited run whose selections are the ones materialized."""
    metrics = load(run / "metrics.json")
    everything = metrics["all"]
    selected = everything["conditions"]["selected"]
    total = everything["proof_units"]
    if not (metrics["audited"] is True and selected["complete"] and selected["validated"]
            and selected["verified_units"] == total):
        raise ReleaseError("run is not completely verified and audited")
    if (run / "unsolved.jsonl").stat().st_size:
        raise ReleaseError("unsolved proof units remain")
    seen = set()
    with (run / "selected.jsonl").open(encoding="utf-8") as handle:
        for line in handle:
            record = json.loads(line)
            uid = record["id"]
            if extra := record.keys() - SELECTED_KEYS:
                raise ReleaseError(f"{uid}: unpublishable fields {sorted(extra)}")
            if uid in seen or accepted.get(uid) != digest(record["source"].encode()):
                raise ReleaseError(f"{uid}: selection differs from the built tree")
            seen.add(uid)
    if len(seen) != total or seen != accepted.keys():
        raise ReleaseError("selected.jsonl does not cover the built tree")


def _scan(root, paths):
    """Reject credentials, endpoints and personal paths in anything we add or modify."""
    url, key = load_env(root.parent / ".env")
    needles = {"API key": key, "endpoint URL": url.rstrip("/"), "endpoint host": urlsplit(url).hostname,
               "workspace path": str(root.parent), "home path": str(Path.home())}
    patterns = [(label, re.compile(re.escape(value.encode()))) for label, value in needles.items()]
    patterns.append(("bearer token", re.compile(rb"Bearer\s+[A-Za-z0-9._~+/-]{8,}")))
    for path in paths:
        data = path.read_bytes()
        for label, pattern in patterns:
            if pattern.search(data):
                raise ReleaseError(f"{label} found in {path}")


def _require_absent(destination, tree):
    if destination.is_symlink() or destination.exists():
        raise ReleaseError(f"{destination} already exists; the candidate stays in {tree}")


def _publish(tree, destination):
    """Move a verified tree to `destination` as a new local repository.

    Nothing is committed or pushed. An existing destination is never touched; it
    must be on the same filesystem as `tree`.
    """
    _require_absent(destination, tree)
    _git(tree, "-c", "init.defaultBranch=main", "init", "--quiet")
    destination.mkdir()  # Fails if it appeared meanwhile; rename then only replaces our empty directory.
    tree.rename(destination)
    for name in (OWNER, STAMP, LOG):
        (destination / name).unlink(missing_ok=True)


def promote(root, run, tree, protocol):
    """Publish a complete, built tree as the new local repository `../mathlib4-by-eye`.

    Nothing is committed or pushed. An existing destination is never touched.
    """
    root, run, tree = root.resolve(), run.resolve(), tree.resolve()
    marker = tree / OWNER
    if tree != partial_path(root, run) or not marker.is_file() or load(marker) != _owner(run, protocol):
        raise ReleaseError(f"{tree} is not the tree of this run")
    destination = root.parent / FINAL
    _require_absent(destination, tree)
    base = run / "base"
    _verify_inputs(root, base, protocol)
    materialized = load(run / "materialized.json")
    written = materialized["files"]
    present = set(_files(tree))
    if unexpected := present ^ (written.keys() | {MANIFEST}):
        raise ReleaseError(f"tree has extra or missing files: {sorted(unexpected)[:5]}")
    if altered := [name for name, expected in written.items() if sha(tree / name) != expected]:
        raise ReleaseError(f"files changed after materialization: {altered[:5]}")
    library = sorted(name[:-5].replace("/", ".") for name in protocol["sources"]
                     if name == "Mathlib.lean" or name.startswith("Mathlib/"))
    if not (tree / STAMP).is_file() or load(tree / STAMP) != {
            "sources": _tree_digest(tree), "modules": library}:
        raise ReleaseError("the tree has not been built in its current state")
    if not _manifest_ok(load(base / MANIFEST), load(tree / MANIFEST)):
        raise ReleaseError("unexpected lake-manifest.json")
    _complete_selection(run, materialized["accepted"])

    records = tree / RECORDS
    shutil.rmtree(records, ignore_errors=True)
    try:
        public = {key: value for key, value in protocol.items() if key not in PRIVATE_PROTOCOL}
        with atomic(records / "protocol.json") as handle:
            handle.write(encode(public) + "\n")
        shutil.copyfile(run / "selected.jsonl", records / "selected.jsonl")
        shutil.copyfile(run / "metrics.json", records / "metrics.json")
        _scan(root, [*(tree / name for name in [*materialized["changed"], MANIFEST]),
                     *sorted(records.iterdir())])
    except BaseException:
        shutil.rmtree(records, ignore_errors=True)
        raise
    _publish(tree, destination)
