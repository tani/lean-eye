"""Mathlib v4.37.1 pilot. Run from lean-eye using a pinned Mathlib checkout.

lake build Eye
(cd "$MATHLIB" && lake exe cache get Mathlib/Basic/Logic/Basic.lean Mathlib/Data/Nat/Basic.lean Mathlib/Data/List/Basic.lean)
python3 pilot.py "$MATHLIB"

Each file is checked separately against its original dependencies. The proof
metric counts lines from the line ending in := by through the indented body,
including unsuccessful attempts. Whole files include any added import.
Advice is hand-selected by original source line, not automatically inferred.
Use --matrix to test each disabled feature and --minimize to prune advice.
Use --audit to inspect the generated declarations with #print axioms. Each probe measures all goals
without advice. Only successful, rechecked variants count as replacements.
Inspect .lake/results for trials, diagnostics, and verified copies.
"""
import argparse
import json
import tempfile
from concurrent.futures import ThreadPoolExecutor
import time
import os
from pathlib import Path
import re
import subprocess
import sys
import textwrap

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("mathlib", type=Path)
parser.add_argument("--set", action="append", default=[], metavar="eye.KEY=VALUE")
for flag in ("matrix", "audit", "minimize"):
    parser.add_argument("--" + flag, action="store_true")
args = parser.parse_args()
overrides = {}
for value in args.set:
    key, sep, raw = value.partition("=")
    if not sep or not re.fullmatch(r"eye(?:[.][a-zA-Z][a-zA-Z0-9]*)+", key) or key in overrides:
        parser.error(f"Invalid or repeated option {key}")
    if not re.fullmatch(r"(true|false|[0-9]+)", raw):
        if not re.fullmatch(r"[a-zA-Z0-9,:]*", raw):
            parser.error(f"Invalid value for {key}")
        raw = json.dumps(raw)
    overrides[key] = raw

data = Path(__file__).resolve().parent / "data"
root = data.parents[2]
mathlib = args.mathlib.resolve()
if (mathlib / "lean-toolchain").read_text().strip() != (root / "lean-toolchain").read_text().strip():
    raise ValueError("Mathlib and Eye must use the same toolchain")
out = root / ".lake" / "results"
out.mkdir(parents=True, exist_ok=True)
out = Path(tempfile.mkdtemp(prefix="run-", dir=out))
print(f"Results: {out}", flush=True)
(out / "arguments.json").write_text(json.dumps(sys.argv[1:], indent=2))
expected = {"Basic/Logic/Basic": 59, "Data/Nat/Basic": 10, "Data/List/Basic": 92}
modules = list(expected)
paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                cwd=mathlib, text=True).strip()
env = dict(os.environ, LEAN_PATH=f"{root}/.lake/build/lib/lean:{paths}")


def check(file, probe=False):
    run = subprocess.run(["lean", "-j2", "-DElab.async=false", str(file)], cwd=mathlib, env=env,
                         capture_output=True, text=True, timeout=240)
    log = run.stdout + run.stderr
    file.with_suffix(".log").write_text(log)
    if "PANIC" in log or (run.returncode and (not probe or ": error" not in log)) or re.search(r"uses [`']sorry[`']", log):
        raise RuntimeError(log[:1500])
    return log


def audit(file, source, positions):
    """Print dependencies just after each declaration, in its own namespace."""
    lines = file.read_text().splitlines()
    ends = {i: n for n, i in positions.items()}
    for i, end in sorted(ends.items(), reverse=True):
        while source[i].startswith(" "):
            i -= 1
        name = re.search(r"(?:theorem|lemma) (\S+)", source[i])[1].split(".{")[0]
        # Resolve protected names and avoid ambiguity from open namespaces.
        namespace = {"Data_Nat_Basic": "Nat.", "Data_List_Basic": "List."}.get(file.stem, "")
        if not name.startswith("_root_."):
            name = "_root_." + namespace + name
        lines.insert(end, f"#print axioms {name}")
    path = file.with_suffix(".audit.lean")
    path.write_text("\n".join(lines) + "\n")
    log = check(path)
    dependencies = re.findall(r"depends on axioms: \[([^\]]*)\]", log)
    checked = len(dependencies) + log.count("does not depend on any axioms")
    used = {ax.strip() for group in dependencies for ax in group.split(",")}
    unexpected = used - {"propext", "Classical.choice", "Quot.sound"}
    if checked != len(ends) or unexpected:
        raise RuntimeError(f"{path}: audited {checked}/{len(ends)}, unexpected {unexpected}")
    print(f"{path.name}: checked {checked} proofs, axioms {sorted(used)}", flush=True)


def arguments(hint):
    # The fixed manifests use no string literals or unparenthesized binders
    # containing commas in their advice lists.
    # A top-level match owns its scrutinee and pattern commas.
    if hint.lstrip().startswith("match "):
        return [hint]
    depth = start = 0
    args = []
    for i, ch in enumerate(hint):
        depth += int(ch in "([{⟨⦃") - int(ch in ")]}⟩⦄")
        if ch == "," and not depth:
            args.append(hint[start:i].strip())
            start = i+1
    return args + [hint[start:].strip()]


def sample(module, mode):
    source = mathlib / "Mathlib" / (module + ".lean")
    check_copy = out / mode / (module.replace("/", "_") + ".lean")
    check_copy.parent.mkdir(exist_ok=True)
    lines = source.read_text().splitlines()
    if mode == "full":
        check_copy.write_text(source.read_text())
        check(check_copy)
    # Restrict to top-level declarations with an indented tactic block.
    candidates = {}
    for i, line in enumerate(lines):
        if not line.endswith(":= by"):
            continue
        start = i
        while start and lines[start].startswith(" "):
            start -= 1
        if not re.match(r"^(?:@\[.*?\] )?(?:protected |private )?(?:theorem|lemma) ", lines[start]):
            continue
        if any(":=" in s or s.endswith(" where") for s in lines[start:i]):
            continue
        end = i + 1
        while end < len(lines) and lines[end].startswith(" "):
            end += 1
        if end > i + 1 and not any(
            "--" in s or "/-" in s for s in lines[i:end]
        ) and (end == len(lines) or not lines[end].strip() or not lines[end].startswith("|")):
            candidates[i] = end

    if len(candidates) != expected[module]:
        raise ValueError(f"{module}: expected {expected[module]} proofs, found {len(candidates)}. Check Mathlib v4.37.1.")

    disabled = features if mode == "baseline" else ([] if mode == "full" else [mode])
    config = overrides | {f"eye.{name}": "false" for name in disabled}
    settings = [f"set_option {key} {v}" for key, v in config.items()]

    def render(hints, probe=False):
        result = []
        last_import = max(i for i, line in enumerate(lines) if re.match(r"^(?:public |meta )*import ",line))
        positions = {}
        i = 0
        while i < len(lines):
            if i in hints:
                pos = len(result)
                tactic = "eye"
                if hints[i]:
                    tactic += f" [{hints[i]}]"
                if "\n" in tactic:
                    result.append(lines[i])
                    result.extend("  " + line for line in tactic.splitlines())
                elif len(lines[i]) + 1 + len(tactic) > 100:
                    result.append(lines[i])
                    result.extend(textwrap.wrap(tactic, width=100, initial_indent="  ",
                                                subsequent_indent="    ", break_long_words=False,
                                                break_on_hyphens=False))

                else:
                    result.append(lines[i] + " " + tactic)
                for n in range(pos+1,len(result)+1):
                    positions[n] = i
                i = candidates[i]
            else:
                result.append(lines[i])
                if i == last_import:
                    result.append("import Eye")
                    result.extend(settings)
                    if probe and "eye.stats" not in config:
                        result.append("set_option eye.stats true")
                i += 1
        return "\n".join(result) + "\n", positions

    def trial(label, choices):
        text, positions = render(choices, True)
        path = check_copy.with_suffix(f".{label}.lean")
        path.write_text(text)
        start = time.monotonic()
        log = check(path, probe=True)
        elapsed = time.monotonic() - start
        # A diagnostic may point into a wrapped hint. Map only within the
        # generated proof span, never to a neighbouring declaration.
        loc = positions
        errors = re.findall(r":(\d+):\d+: error(?:\([^)]+\))?: (.*)", log)
        failed = set()
        for line, msg in errors:
            if int(line) not in loc or (label == "plain" and "eye exhausted" not in msg):
                raise RuntimeError(f"Unexpected error in {path}:{line} {msg}")
            failed.add(loc[int(line)])
        hb = [int(h) for h in re.findall(r"eye-hb (\d+)", log)]
        cache = [(int(a),int(b)) for a,b in re.findall(r"eye-cache (\d+) (\d+)", log)]
        if label == "plain" and config.get("eye.stats") != "false" and len(hb) != len(choices):
            raise RuntimeError(f"Missing probe data in {path}: {len(hb)}")
        if label == "plain":
            check_copy.with_suffix(".plain-failures.json").write_text(json.dumps(sorted(i+1 for i in failed)))
        return ({i:h for i,h in choices.items() if i not in failed},
                dict(seconds=round(elapsed, 2), heartbeats=sum(hb),
                     hits=sum(a for a,b in cache), lookups=sum(b for a,b in cache)))

    chosen, stats = trial("plain", dict.fromkeys(candidates, ""))
    print(mode, module, "bare", len(chosen), stats, flush=True)
    hints = {int(n)-1:h for n,h in advice[module].items()}
    sketches = {int(n)-1:h for n,h in partial_terms[module].items()}
    full = hints | sketches
    names = {int(n)-1:h for n,h in short[module].items()}
    if not (full.keys() | names.keys()) <= candidates.keys() or any("?_" not in h for h in sketches.values()):
        raise ValueError("Invalid advice manifest")
    if any(re.search(r"\b(by|sorry|admit|exact|tactic)\b|<;>|--|/-", h) for h in [*full.values(), *names.values()]):
        raise ValueError("Only term advice is permitted")
    bare = len(chosen)
    for label, pool in [("names", names), ("terms", full)]:
        todo = {i:h for i,h in pool.items() if i not in chosen or len(h) < len(chosen[i])}
        if todo:
            passed, _ = trial(label, todo)
            chosen.update(passed)
    # Remove one top-level argument at a time, including trailing lemmas
    # after sketches. Only keep deletions that compile in the source context.
    if args.minimize:
        parts = {i:arguments(h) for i,h in chosen.items() if h}
        for j in reversed(range(max(map(len, parts.values()), default=0))):
            todo = {i:", ".join(h[:j]+h[j+1:]) for i,h in parts.items()
                    if len(h)>max(1,j) and "?_" not in h[j]}
            if todo:
                passed, _ = trial(f"trim{j}", todo)
                chosen.update(passed)
                for i in passed:
                    parts[i].pop(j)
    if len(chosen) != len(candidates):
        print(f"Unsolved {module}: {[i+1 for i in candidates if i not in chosen]}")
        if mode == "full" and not overrides:
            raise RuntimeError("Full mode must replace every sampled proof")
    check_copy.with_suffix(".unsolved.json").write_text(json.dumps(sorted(
        i+1 for i in candidates if i not in chosen)))
    final, positions = render(chosen)
    rendered = final.splitlines()
    for n, i in positions.items():
        if len(rendered[n-1]) > 100 and rendered[n-1] != lines[i]:
            raise ValueError(f"Generated line exceeds 100 characters at {module}:{n}")
    check_copy.with_suffix(".selected.json").write_text(json.dumps(
        {i+1:chosen[i] for i in sorted(chosen)}, ensure_ascii=False, indent=2))
    check_copy.write_text(final)
    check(check_copy)
    if args.audit and chosen:
        audit(check_copy, lines, positions)
    before = sum(j-i for i,j in candidates.items())
    overhead = ["import Eye"] + settings
    chars = sum(len(s) for i,j in candidates.items() for s in lines[i:j])
    stats.update(bare=bare, replaced=len(chosen), total=len(candidates),
                 sketches=sum("?_" in h for h in chosen.values()),
                 lines=before + len(final.splitlines()) - len(lines) - len(overhead), original=before,
                 chars=chars+sum(map(len,final.splitlines()))-sum(map(len,lines))-sum(map(len,overhead)),
                 original_chars=chars, file=len(final.splitlines()), original_file=len(lines))
    print(mode, module, stats, flush=True)
    return stats


partial_terms = json.loads((data / "sketches.json").read_text())
advice = json.loads((data / "advice.json").read_text())
short = json.loads((data / "short.json").read_text())
features = ["library","skeleton","memo","generalize","specialize"]
modes = ["full"]
if args.matrix and any("eye." + k in overrides for k in features):
    parser.error("--matrix controls its five ablated features")
if args.matrix:
    modes.extend(["baseline"]+features)
for mode in modes:
    directory = out / mode
    directory.mkdir()
    disabled = features if mode == "baseline" else ([] if mode == "full" else [mode])
    config = overrides | {f"eye.{name}": "false" for name in disabled}
    config_file = directory / "Settings.lean"
    config_file.write_text("import Eye\n" + "".join(
        f"set_option {k} {v}\n" for k, v in config.items()) + "#eye_config\n")
    effective = json.loads(check(config_file))
    (directory / "settings.json").write_text(json.dumps(effective, indent=2))
with ThreadPoolExecutor(6) as pool:
    jobs = {(m,mod):pool.submit(sample,mod,m) for mod in modules[::-1] for m in modes}
    for mode in modes:
        rows = {mod:jobs[mode,mod].result() for mod in modules}
        total = {k:sum(row[k] for row in rows.values()) for k in rows[modules[0]]}
        total["line_ratio"] = (total["lines"] / total["original"]
                               if total["replaced"] == total["total"] else None)
        print(mode, total, flush=True)
        (out / mode / "metrics.json").write_text(json.dumps(dict(rows, total=total),indent=2)+"\n")
