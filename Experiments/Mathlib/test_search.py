import json
import unittest

import search


def unit(**fields):
    base = {"id": "M:10:20", "module": "M", "start": 10, "kind": "term", "column": 25,
            "indent": 0, "prefix": "theorem t (p : P) : P := ", "suffix": "",
            "measure_prefix": ":= ", "comments": [], "annotation": None, "goals": 1,
            "original": "by exact p", "goal": "P", "locals": ["p : P"], "premises": [],
            "intermediates": [], "sketch": None, "terms": [], "declaration": "theorem t"}
    return {**base, **fields}


class Probe:
    """Accept a candidate when `accept(hints)`; record every call."""

    def __init__(self, accept):
        self.accept, self.calls = accept, []

    def __call__(self, mapping, combined=False):
        self.calls.append(mapping)
        return [{"id": i, "hash": c["hash"], "ok": bool(self.accept(c["hints"])),
                 "diagnostic": "x" * 10000, "tokens": 2 + sum(map(len, c["hints"])),
                 "classification": "lemma" if any(c["hints"]) else "bare"}
                for i, cs in mapping.items() for c in cs]


class RenderTest(unittest.TestCase):
    def test_short_proof_stays_on_the_delimiter_line(self):
        self.assertEqual(search.render(unit(), [["a", "b"]]), "by eye [a, b]")

    def test_long_list_breaks_after_by_within_width_without_splitting_tokens(self):
        hints = [f"Namespace.very_long_lemma_name_number_{n}" for n in range(8)]
        hints.append('f "a string with several separate words that must not be broken apart at all"')
        source = search.render(unit(), [hints])
        self.assertTrue(source.startswith("by\n  eye ["))
        self.assertTrue(all(len(line) <= 100 for line in source.split("\n")), source)
        for hint in hints[:-1]:
            self.assertIn(hint, source)
        self.assertIn('"a string with several separate words that must not be broken apart at all"',
                      source)

    def test_suffix_counts_toward_width(self):
        source = search.render(unit(column=80, suffix="x" * 20), [[]])
        self.assertEqual(source, "by\n  eye")

    def test_comments_are_kept_in_order_before_the_proof(self):
        source = search.render(unit(comments=["-- one", "/- two -/"]), [[]])
        self.assertEqual(source, "-- one\n  /- two -/\n  by eye")

    def test_where_and_annotation_and_multiple_termination_goals(self):
        self.assertEqual(search.render(unit(kind="where"), [[]]), ":= by eye")
        self.assertEqual(search.render(unit(annotation="P"), [["h"]]), "(by eye [h] : P)")
        where = dict(kind="decreasing_by", column=14, prefix="decreasing_by ", goals=2)
        self.assertEqual(search.render(unit(**where), [[], ["h"]]), "\n  eye\n  eye [h]")
        own = dict(kind="decreasing_by", column=2, prefix="  ", indent=2, goals=2)
        self.assertEqual(search.render(unit(**own), [[], []]), "eye\n  eye")


class FixedTest(unittest.TestCase):
    def test_stops_at_first_stage_and_minimizes_from_the_back(self):
        probe = Probe(lambda hints: "c" in hints[0])
        out = search.fixed([unit(premises=["a", "b", "c", "d", "e"], terms=["c"])], probe)
        result = out["M:10:20"]
        self.assertFalse(result["bare"]["ok"])
        self.assertEqual(result["fixed"]["hints"], [["c"]])
        self.assertEqual(result["fixed"]["method"], "premises4")
        self.assertLessEqual(len(result["fixed"]["diagnostic"]), 4100)

    def test_original_term_is_tried_and_classified_as_wrapped(self):
        probe = Probe(lambda hints: hints[0] == ["id p"])
        result = search.fixed([unit(original="id p -- by comment")], probe)["M:10:20"]
        self.assertEqual(result["fixed"]["classification"], "wrapped")
        self.assertEqual(result["fixed"]["method"], "original")

    def test_tactic_original_and_elided_terms_are_not_proposed(self):
        probe = Probe(lambda hints: False)
        result = search.fixed([unit(terms=["f ⋯"])], probe)["M:10:20"]
        self.assertFalse(result["fixed"]["ok"])
        self.assertEqual(sum(len(c) for call in probe.calls for c in call.values()), 1)

    def test_measures_include_delimiter(self):
        result = search.improve([unit(measure_prefix=":=\n  ")], {"M:10:20": [[]]},
                                Probe(lambda hints: True))["M:10:20"]
        self.assertEqual((result["lines"], result["chars"]), (2, len(":=  by eye")))


class PromptTest(unittest.TestCase):
    def test_batches_are_ordered_bounded_and_hold_valid_json(self):
        units = [unit(id=f"M:{n}", start=n) for n in reversed(range(10))]
        units.append(unit(id="N:0", module="N", start=0, declaration="d" * 40000))
        units.append(unit(id="N:1", module="N", start=1, goal=""))
        out = list(search.batches(units, {}))
        self.assertEqual([ids for ids, _ in out],
                         [[f"M:{n}" for n in range(8)], ["M:8", "M:9"], ["N:0"]])
        for ids, prompt in out:
            data = json.loads(prompt.split("\nDATA:\n")[1])
            self.assertEqual([item["id"] for item in data["items"]], ids)
        self.assertLess(len(out[0][1].encode()), 32 * 1024)
        compact = list(search.batches(units[-2:], {}, compact=True))
        self.assertLess(len(compact[0][1]), 10000)

    def test_parse_drops_unknown_duplicate_and_malformed_items(self):
        units = [unit(id=i) for i in "abcde"]
        answer = {"items": [
            {"id": "a", "hints": [["x", " y "]]}, {"id": "b", "hints": [[]]},
            {"id": "b", "hints": [[]]}, {"id": "c", "hints": [[], []]},
            {"id": "d", "hints": [["x -- ]"]]}, {"id": "z", "hints": [[]]},
            {"id": "e", "hints": "x"}]}
        self.assertEqual(search.parse(answer, units), {"a": [["x", "y"]]})
        self.assertEqual(search.parse(None, units), {})


if __name__ == "__main__":
    unittest.main()
