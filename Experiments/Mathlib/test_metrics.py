import json
import tempfile
import unittest
from pathlib import Path

import metrics


class Rows:
    """The part of the ledger interface report() reads."""

    def __init__(self, *rows):
        self.stored = rows

    def rows(self, stage):
        return iter([(uid, attempt, status, payload)
                     for uid, s, attempt, status, payload in self.stored if s == stage])


def unit(uid, line, lines, start, module="M", kind="term", command=0, decl="d",
         theorem=False, goals=1):
    return {"id": uid, "module": module, "line": line, "lines": lines, "start": start,
            "end": start + 1, "chars": 10, "tokens": 4, "goals": goals, "kind": kind,
            "command": command, "decl": decl, "theorem": theorem, "source_sha256": "0" * 64}


def ok(uid, lines, stage="selected", method="bare", classification="bare"):
    return (uid, stage, 0, "verified", {
        "lines": lines, "chars": 5, "tokens": 2, "classification": classification,
        "method": method, "source": "eye", "hints": [[]], "hash": "h", "seconds": 1.5,
        "heartbeats": 7})


class MetricsTest(unittest.TestCase):
    def report(self, units, *rows, validated=("selected",), audited=True, dev=(), **extra):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / "inventory.jsonl").write_text(
                "".join(json.dumps(u) + "\n" for u in units))
            result = metrics.report(directory, Rows(*rows), set(dev), audited,
                                    dict(extra, validated=list(validated)))
            self.assertEqual(result, json.loads((directory / "metrics.json").read_text()))
            read = lambda name: [json.loads(x) for x in
                                 (directory / name).read_text().splitlines()]
            return result, read("selected.jsonl"), read("unsolved.jsonl")

    def test_ratio_is_total_new_lines_over_total_original_lines(self):
        units = [unit("M:0:1", 1, 2, 0), unit("M:9:10", 10, 8, 9)]
        result, selected, unsolved = self.report(units, ok("M:9:10", 2), ok("M:0:1", 3))
        adopted = result["all"]["conditions"]["selected"]
        self.assertEqual(adopted["line_ratio"], 0.5)
        self.assertEqual(adopted["line_reduction"], 0.5)
        self.assertEqual(adopted["char_ratio"], 0.5)
        self.assertEqual(adopted["token_ratio"], 0.5)
        self.assertEqual([r["id"] for r in selected], ["M:0:1", "M:9:10"])
        # The first proof grew by one line, so the second one starts a line later.
        self.assertEqual([r["line"] for r in selected], [1, 11])
        self.assertEqual(unsolved, [])

    def test_one_failure_nulls_whole_ratios_and_pairs_partial_sums(self):
        units = [unit("M:0:1", 1, 2, 0), unit("M:9:10", 10, 8, 9)]
        result, _, unsolved = self.report(
            units, ok("M:0:1", 3),
            ("M:9:10", "fixed", 0, "rejected", {"diagnostic": "old"}),
            ("M:9:10", "kimi", 1, "rejected", {"diagnostic": "type mismatch"}),
            ("M:9:10", "kimi", 0, "rejected", {"diagnostic": "earlier"}))
        adopted = result["all"]["conditions"]["selected"]
        self.assertEqual(adopted["replacement_rate"], 0.5)
        for name in ("line_ratio", "char_ratio", "token_ratio", "line_reduction", "replaced"):
            self.assertIsNone(adopted[name], name)
        self.assertEqual(adopted["paired_success_only"], {
            "units": 1, "original": {"lines": 2, "chars": 10, "tokens": 4},
            "replaced": {"lines": 3, "chars": 5, "tokens": 2}})
        self.assertEqual(
            [(r["id"], r["stage"], r["attempt"], r["reason"]) for r in unsolved],
            [("M:9:10", "kimi", 1, "type mismatch")])

    def test_complete_stage_needs_validation_and_audit(self):
        units = [unit("M:0:1", 1, 2, 0)]
        rows = [ok("M:0:1", 1), ok("M:0:1", 1, stage="bare")]
        result = self.report(units, *rows)[0]["all"]["conditions"]
        self.assertEqual(result["selected"]["line_ratio"], 0.5)
        self.assertIsNone(result["bare"]["line_ratio"])
        result = self.report(units, *rows, audited=False)[0]["all"]["conditions"]
        self.assertIsNone(result["selected"]["line_ratio"])

    def test_shared_lines_count_once(self):
        units = [unit("M:0:1", 5, 1, 0), unit("M:2:3", 5, 1, 2)]
        adopted = self.report(units, ok("M:0:1", 2), ok("M:2:3", 1))[0]["all"]
        self.assertEqual(adopted["original"]["lines"], 1)
        # The second proof now starts on the last line of the grown first one.
        self.assertEqual(adopted["conditions"]["selected"]["replaced"]["lines"], 2)

    def test_theorem_needs_every_branch_and_termination_goals_are_counted(self):
        units = [
            unit("M:0:1", 1, 1, 0, theorem=True, kind="equation"),
            unit("M:2:3", 2, 1, 2, theorem=True, kind="equation"),
            unit("M:4:5", 3, 1, 4, theorem=True, kind="decreasing_by", goals=3),
            unit("N:0:1", 1, 1, 0, module="N", theorem=True)]
        result = self.report(
            units, ok("M:0:1", 1), ok("M:4:5", 1), ok("N:0:1", 1, method="kimi"),
            dev=["N"], modules=["M", "N", "Empty"])[0]
        total = result["all"]
        self.assertEqual(
            (total["proof_units"], total["theorem_declarations"],
             total["termination_blocks"], total["termination_goals"]), (4, 2, 1, 3))
        adopted = total["conditions"]["selected"]
        self.assertEqual(adopted["theorem_declarations_verified"], 1)
        self.assertEqual(adopted["kimi_adopted_units"], 1)
        self.assertEqual(result["development"]["proof_units"], 1)
        self.assertEqual(result["evaluation"]["proof_units"], 3)
        self.assertIsNone(result["modules"]["Empty"]["conditions"]["selected"]["line_ratio"])
        self.assertEqual(result["modules"]["N"]["conditions"]["selected"]["line_ratio"], 1.0)

    def test_request_statistics_count_once_per_request(self):
        stats = {"request_id": "r", "sends": 3, "retries": 2, "seconds": 4.0,
                 "usage": {"prompt_tokens": 10, "completion_tokens": 5, "total_tokens": 15},
                 "finish_reason": "stop", "model": "m", "transport_errors": ["429", "503"]}
        units = [unit("M:0:1", 1, 1, 0), unit("M:2:3", 2, 1, 2)]
        result = self.report(units, *(
            (uid, "kimi", 0, "rejected", {"stats": stats}) for uid in ("M:0:1", "M:2:3")))[0]
        generation = result["generation"]
        self.assertEqual(
            (generation["requests"], generation["sends"], generation["retries"],
             generation["transport_errors"], generation["usage"]["total_tokens"]),
            (1, 3, 2, 2, 15))


if __name__ == "__main__":
    unittest.main()
