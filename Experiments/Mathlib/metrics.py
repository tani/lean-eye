"""Aggregate verified proof replacements into metrics.json, selected.jsonl and unsolved.jsonl.

Inventory and ledger rows are streamed through a private on-disk SQLite database,
so memory stays bounded by one module plus the per-module summaries.
"""
import json
import os
import sqlite3
import tempfile
from collections import Counter
from contextlib import closing, contextmanager
from itertools import groupby
from operator import itemgetter
from pathlib import Path

# Ledger stage -> eye.fuel. "bare" is hint-free, "fixed" the fixed procedure, "selected"
# the adopted proof after Kimi; 32/128 replay bare and adopted proofs at other fuels.
CONDITIONS = {"bare": 64, "fixed": 64, "selected": 64,
              "bare32": 32, "fuel32": 32, "bare128": 128, "fuel128": 128}
CLASSES = ("bare", "lemma", "intermediate", "sketch", "full", "wrapped")
AMOUNTS = ("lines", "chars", "tokens")
# Stages whose rows explain why a unit has no adopted proof, latest last.
HISTORY = ("bare", "fixed", "kimi", "selected")


def dumps(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                      allow_nan=False)


@contextmanager
def atomic(path):
    handle = tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=path.parent,
                                         prefix=path.name + ".", delete=False)
    try:
        with handle:
            yield handle
            handle.flush()
            os.fsync(handle.fileno())
            os.fchmod(handle.fileno(), 0o644)
        os.replace(handle.name, path)
    except BaseException:
        Path(handle.name).unlink(missing_ok=True)
        raise


def load_inventory(db, path):
    with path.open(encoding="utf-8") as lines:
        db.executemany(
            "insert into units values (?,?,?,?,?)",
            ((u["id"], u["module"], u["line"], u["start"], dumps({
                k: u.get(k) for k in (
                    "decl", "kind", "end", "command", "theorem", "goals",
                    "source_sha256", "lines", "chars", "tokens")}))
             for u in map(json.loads, lines)))


def load_ledger(db, ledger):
    """Keep verified results per condition and the latest failure per unit."""
    for stage in CONDITIONS:
        db.executemany(
            "insert into results values (?,?,?)",
            ((uid, stage, dumps(payload))
             for uid, attempt, status, payload in ledger.rows(stage)
             if attempt == 0 and status == "verified"))
    for rank, stage in enumerate(HISTORY):
        for uid, attempt, status, payload in ledger.rows(stage):
            if status == "verified":
                continue
            reason = payload.get("error") or payload.get("diagnostic") or status
            db.execute(
                "insert into failures values (?,?,?,?,?,?) on conflict(id) do update set "
                "rank=excluded.rank, stage=excluded.stage, attempt=excluded.attempt, "
                "status=excluded.status, reason=excluded.reason "
                "where excluded.rank >= failures.rank",
                (uid, rank * 1000 + attempt, stage, attempt, status, reason))


def generation(ledger):
    """Sum Kimi request statistics; each request's stats are copied to all its units."""
    seen, usage = set(), Counter()
    total = dict.fromkeys(("requests", "sends", "retries", "seconds", "transport_errors",
                           "requests_without_usage", "rows_without_stats"), 0)
    for _, _, _, payload in ledger.rows("kimi"):
        stats = payload.get("stats")
        if not stats:
            total["rows_without_stats"] += 1
            continue
        if stats["request_id"] in seen:
            continue
        seen.add(stats["request_id"])
        total["requests"] += 1
        for name in ("sends", "retries", "seconds"):
            total[name] += stats[name]
        total["transport_errors"] += len(stats["transport_errors"])
        if stats["usage"] is None:
            total["requests_without_usage"] += 1
        else:
            usage.update({k: v for k, v in stats["usage"].items() if v is not None})
    return total | {"usage": dict(usage)}


def cover(last, key, start, count):
    """Add lines [start, start+count) to the union for `key`; starts never decrease."""
    end = start + count - 1
    seen = last.get(key, 0)
    last[key] = max(seen, end)
    return max(0, end - max(start - 1, seen))


def tally_module(rows, selected, unsolved):
    """Accumulate one module's units, ordered by position, into a flat counter."""
    total, last, delta, declarations = Counter(), {}, Counter(), {}
    for _, group in groupby(rows, key=itemgetter(0)):
        group = list(group)
        uid, module, line, start, unit_json = group[0][:5]
        unit = json.loads(unit_json)
        results = {stage: json.loads(payload) for *_, stage, payload in group if stage}
        goals = unit["goals"] or 1
        termination = unit["kind"] == "decreasing_by"
        original = {
            "lines": cover(last, "original", line, unit["lines"]),
            "chars": unit["chars"], "tokens": unit["tokens"]}
        total["units"] += 1
        total["goals"] += goals
        total["termination_blocks"] += termination
        total["termination_goals"] += goals if termination else 0
        total.update({("original", k): v for k, v in original.items()})
        if unit["theorem"]:
            key = (unit["command"], unit["decl"])
            declarations.setdefault(key, set()).update(CONDITIONS.keys() - results.keys())

        for stage, result in results.items():
            # Units never overlap, so earlier replacements shift this one by their growth.
            new_line = line + delta[stage]
            delta[stage] += result["lines"] - unit["lines"]
            cls = result["classification"]
            old = {"lines": cover(last, (stage, "old"), line, unit["lines"]),
                   "chars": unit["chars"], "tokens": unit["tokens"]}
            new = {"lines": cover(last, (stage, "new"), new_line, result["lines"]),
                   "chars": result["chars"], "tokens": result["tokens"]}
            class_old = {"lines": cover(last, (stage, cls, "old"), line, unit["lines"]),
                         "chars": unit["chars"], "tokens": unit["tokens"]}
            class_new = {"lines": cover(last, (stage, cls, "new"), new_line, result["lines"]),
                         "chars": result["chars"], "tokens": result["tokens"]}
            total[stage, "verified"] += 1
            total[stage, "termination_blocks"] += termination
            total[stage, "termination_goals"] += goals if termination else 0
            total[stage, "class", cls, "units"] += 1
            for name in AMOUNTS:
                total[stage, "original", name] += old[name]
                total[stage, "replaced", name] += new[name]
                total[stage, "class", cls, "original", name] += class_old[name]
                total[stage, "class", cls, "replaced", name] += class_new[name]
            for name in ("seconds", "heartbeats"):
                if result.get(name) is None:
                    total[stage, "missing", name] += 1
                else:
                    total[stage, name] += result[name]

        before = {"line": line, "start": start, "end": unit["end"],
                  "lines": unit["lines"], "chars": unit["chars"], "tokens": unit["tokens"]}
        identity = {"id": uid, "module": module, "decl": unit["decl"], "kind": unit["kind"],
                    "goals": goals, "source_sha256": unit["source_sha256"], "original": before}
        result = results.get("selected")
        if result is None:
            failure = unsolved.failure(uid)
            unsolved.write(dumps(identity | failure) + "\n")
            continue
        kimi = result["method"] == "kimi"
        total["selected", "kimi"] += kimi
        selected.write(dumps(identity | {
            name: result.get(name) for name in (
                "source", "hints", "hash", "method", "classification", "lines", "chars",
                "tokens", "seconds", "heartbeats", "start", "end")
        } | {"kimi": kimi, "line": result.get("line", line + delta["selected"]
                                              - (result["lines"] - unit["lines"]))}) + "\n")

    total["theorem_declarations"] = len(declarations)
    for missing in declarations.values():
        total.update((stage, "theorem_declarations") for stage in CONDITIONS
                     if stage not in missing)
    return total


def summary(total, validated):
    """Render a flat counter. `validated` is the set of stages whose ratios may be shown."""
    units = total["units"]

    def amounts(*prefix):
        return {name: total[(*prefix, name)] for name in AMOUNTS}

    conditions = {}
    for stage, fuel in CONDITIONS.items():
        verified = total[stage, "verified"]
        complete = units > 0 and verified == units
        shown = complete and stage in validated
        ratios = {}
        for name in AMOUNTS:
            denominator = total["original", name]
            ratios[name[:-1] + "_ratio"] = (
                total[stage, "replaced", name] / denominator if shown and denominator else None)
        line_ratio = ratios["line_ratio"]
        conditions[stage] = ratios | {
            "fuel": fuel,
            "verified_units": verified,
            "replacement_rate": verified / units if units else None,
            "complete": complete,
            "validated": stage in validated,
            "line_reduction": None if line_ratio is None else 1 - line_ratio,
            "replaced": amounts(stage, "replaced") if complete else None,
            "paired_success_only": {"units": verified, "original": amounts(stage, "original"),
                                    "replaced": amounts(stage, "replaced")},
            "theorem_declarations_verified": total[stage, "theorem_declarations"],
            "termination_blocks_verified": total[stage, "termination_blocks"],
            "termination_goals_verified": total[stage, "termination_goals"],
            # Empty classes are omitted: thousands of module records stay small.
            "classification": {cls: {
                "units": total[stage, "class", cls, "units"],
                "original": amounts(stage, "class", cls, "original"),
                "replaced": amounts(stage, "class", cls, "replaced")}
                for cls in CLASSES if total[stage, "class", cls, "units"]},
            "seconds": total[stage, "seconds"],
            "heartbeats": total[stage, "heartbeats"],
            "missing": {name: total[stage, "missing", name]
                        for name in ("seconds", "heartbeats")},
        }
    conditions["selected"]["kimi_adopted_units"] = total["selected", "kimi"]
    return {"proof_units": units, "goals": total["goals"],
            "theorem_declarations": total["theorem_declarations"],
            "termination_blocks": total["termination_blocks"],
            "termination_goals": total["termination_goals"],
            "original": amounts("original"), "conditions": conditions}


def whole_files(original, replaced):
    """Whole-source sizes, including the inserted import and modification notice."""
    total = {"files": 0, "original": Counter(), "replaced": Counter()}
    for path in [original / "Mathlib.lean", *(original / "Mathlib").rglob("*.lean")]:
        total["files"] += 1
        for side, file in (("original", path), ("replaced", replaced / path.relative_to(original))):
            text = file.read_bytes().decode("utf-8")
            newlines = text.count("\n")
            total[side].update(lines=newlines + (not text.endswith("\n") and bool(text)),
                               chars=len(text) - newlines)
    return total


class Unsolved:
    def __init__(self, db, handle):
        self.db, self.write = db, handle.write

    def failure(self, uid):
        row = self.db.execute(
            "select stage, attempt, status, reason from failures where id=?", (uid,)).fetchone()
        return dict(zip(("stage", "attempt", "status", "reason"),
                        row or (None, None, None, "not attempted")))


def report(directory, ledger, dev, audited, extra):
    """Write metrics.json, selected.jsonl and unsolved.jsonl under `directory`.

    A ratio is shown only if the run is `audited`, its stage is listed in
    `extra["validated"]`, and every inventoried unit is verified in that stage.
    Optional `extra["modules"]` adds records for modules without targets, and
    `extra["trees"] = (original_root, replaced_root)` adds whole-file sizes. The
    remaining `extra` entries are published verbatim, so must be free of secrets
    and personal paths.
    """
    run = dict(extra)
    validated = set(run.pop("validated", ())) if audited else set()
    trees = run.pop("trees", None)
    totals = {"all": Counter(), "evaluation": Counter(), "development": Counter()}
    modules = {name: summary(Counter(), validated) for name in run.pop("modules", ())}

    # An empty filename is a private database SQLite deletes on close.
    with closing(sqlite3.connect("")) as db:
        db.executescript(
            "create table units(id text primary key, module text, line int, start int, data text);"
            "create table results(id text, stage text, payload text, primary key(id, stage));"
            "create table failures(id text primary key, rank int, stage text, attempt int,"
            " status text, reason text);")
        load_inventory(db, directory / "inventory.jsonl")
        load_ledger(db, ledger)
        db.execute("create index position on units(module, line, start)")
        rows = db.execute(
            "select u.id, u.module, u.line, u.start, u.data, r.stage, r.payload from units u "
            "left join results r on r.id = u.id order by u.module, u.line, u.start, u.id")
        with atomic(directory / "selected.jsonl") as selected, \
                atomic(directory / "unsolved.jsonl") as unsolved:
            writer = Unsolved(db, unsolved)
            for module, group in groupby(rows, key=itemgetter(1)):
                total = tally_module(group, selected, writer)
                totals["all"].update(total)
                totals["development" if module in dev else "evaluation"].update(total)
                modules[module] = summary(total, validated)

    metrics = {name: summary(total, validated) for name, total in totals.items()}
    metrics.update(modules=modules, audited=audited, generation=generation(ledger), run=run,
                   whole_files=whole_files(*map(Path, trees)) if trees else None)
    with atomic(directory / "metrics.json") as handle:
        handle.write(dumps(metrics) + "\n")
    return metrics
