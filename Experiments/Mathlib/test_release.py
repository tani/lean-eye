"""Release tests on a three-module stand-in for Mathlib and a one-macro stand-in for Eye."""
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

import release
from inputs import digest, sha

A = """/-
Copyright (c) 2014 Someone. Ünïcode header.
-/
module

public section

/-- ✓ first -/
theorem first : True ∧ True := by
  exact ⟨trivial, trivial⟩

theorem second : True := by
  trivial
"""
B = """module

public section

theorem third : True := by
  trivial
"""
LAKEFILE = """import Lake
open Lake DSL

abbrev mathlibLeanOptions : Array LeanOption := #[⟨`autoImplicit, false⟩]

package mathlib

require "leanprover-community" / "none" @ git "main"

@[default_target]
lean_lib Mathlib where
  -- Enforce options.
  leanOptions := mathlibLeanOptions
"""
EYE = """module

public section
macro "eye" : tactic => `(tactic| first | trivial | exact ⟨trivial, trivial⟩)
"""


def selection(text, old, new="by eye"):
    source = text.encode()
    start = source.index(old.encode())
    return {"source": new, "original": old, "start": start, "end": start + len(old.encode()),
            "measure_start": source.rindex(b":=", 0, start),
            "import_at": source.index(b"\nmodule\n" if b"\nmodule\n" in source else b"module")
            + (7 if b"\nmodule\n" in source else 6),
            "source_sha256": digest(source)}


def selections():
    return {"Mathlib.A": {"a1": selection(A, "by\n  exact ⟨trivial, trivial⟩"),
                          "a2": selection(A, "by\n  trivial")},
            "Mathlib.B": {"b": selection(B, "by\n  trivial")}}


class RenderTest(unittest.TestCase):
    def test_relocates_offsets_and_touches_only_proofs(self):
        chosen = selections()["Mathlib.A"]
        result, moved = release.render(A.encode(), chosen["a1"]["import_at"], chosen)
        for item in moved.values():
            self.assertEqual(result[item["start"]:item["end"]], b"by eye")
            self.assertEqual(result[item["measure_start"]:item["start"]], b":= ")
            self.assertEqual(result.split(b"\n")[item["line"] - 1].count(b":= by eye"), 1)
        self.assertLess(moved["a1"]["line"], moved["a2"]["line"])
        self.assertIn(b"-/\n" + release.NOTICE + b"module\nimport Eye\n\n", result)
        restored = result.replace(release.NOTICE, b"").replace(release.IMPORT, b"")
        expected = A.replace("by\n  exact ⟨trivial, trivial⟩", "by eye").replace("by\n  trivial", "by eye")
        self.assertEqual(restored, expected.encode())

    def test_rejects_overlap_stale_source_and_split_characters(self):
        item = selections()["Mathlib.A"]["a1"]
        inside = dict(item, start=item["start"] + 3)
        del inside["original"]
        split = A.encode().index("⟨".encode()) + 1
        for chosen in ({"a": item, "b": inside}, {"a": dict(item, source_sha256="0" * 64)},
                       {"a": dict(inside, start=split)}):
            with self.assertRaises(release.ReleaseError):
                release.render(A.encode(), item["import_at"], chosen)


@unittest.skipUnless(shutil.which("lake") and shutil.which("git"), "needs lake and git")
class TreeTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.workspace = Path(temporary.name).resolve()
        self.root, self.run_dir = self.workspace / "lean-eye", self.workspace / "trial"
        self.base = self.run_dir / "base"
        toolchain = (Path(__file__).resolve().parents[2] / "lean-toolchain").read_text()
        for path, text in {
            self.workspace / ".env": "RIKYU_BASE_URL=https://rikyu.invalid/v1\n"
                                     "RIKYU_API_KEY=sk-test-only-secret\n",
            self.root / "lean-toolchain": toolchain,
            self.root / "lakefile.toml": 'name = "Eye"\n[[lean_lib]]\nname = "Eye"\n',
            self.root / "Eye.lean": EYE,
            self.base / "lean-toolchain": toolchain,
            self.base / "lakefile.lean": LAKEFILE.replace(
                'require "leanprover-community" / "none" @ git "main"\n',
                'require Dummy from "dummy"\n'),
            self.base / "dummy/lakefile.toml": 'name = "Dummy"\n',
            self.base / "lake-manifest.json": json.dumps({
                "version": "1.2.0", "packagesDir": ".lake/packages", "name": "mathlib",
                "lakeDir": ".lake", "packages": [{
                    "type": "path", "scope": "", "name": "Dummy", "inherited": False,
                    "dir": "dummy", "manifestFile": "lake-manifest.json",
                    "configFile": "lakefile.toml"}]}),
            self.base / "Mathlib.lean": "module\n\npublic import Mathlib.A\n",
            self.base / "Mathlib/A.lean": A,
            self.base / "Mathlib/B.lean": B,
            self.base / ".github/workflows/ci.yml": "on: push\n",
        }.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        subprocess.run(["git", "init", "--quiet", self.base], check=True)
        subprocess.run(["git", "-C", self.base, "add", "."], check=True)
        self.modules = ["Mathlib", "Mathlib.A", "Mathlib.B"]
        self.protocol = {
            "sources": {release.module_file(m): sha(self.base / release.module_file(m))
                        for m in self.modules},
            "manifest": sha(self.base / "lake-manifest.json"),
            "eye": {name: sha(self.root / name)
                    for name in ("Eye.lean", "lean-toolchain", "lakefile.toml")},
            "sandbox": {"root": str(self.workspace)},
        }

    def materialize(self, chosen=None, protocol=None):
        return release.materialize(self.root, self.run_dir, self.modules,
                                   selections() if chosen is None else chosen,
                                   protocol or self.protocol)

    def finish_run(self, chosen, **overrides):
        records = [{"id": uid, "source": item["source"]}
                   for items in chosen.values() for uid, item in items.items()]
        state = {"complete": True, "validated": True, "verified_units": len(records)} | overrides
        (self.run_dir / "metrics.json").write_text(json.dumps({
            "audited": True,
            "all": {"proof_units": len(records), "conditions": {"selected": state}}}))
        (self.run_dir / "selected.jsonl").write_text(
            "".join(json.dumps(record) + "\n" for record in records))
        (self.run_dir / "unsolved.jsonl").write_text("")

    def test_materialize_rewrites_only_its_own_tree(self):
        original = {path: path.read_bytes() for path in self.base.rglob("*.lean")}
        tree = release.partial_path(self.root, self.run_dir)
        stale = selections()
        stale["Mathlib.B"]["b"]["source_sha256"] = "0" * 64
        with self.assertRaises(release.ReleaseError):
            self.materialize(stale)
        self.assertFalse(tree.exists())

        tree.mkdir()
        (tree / "mine.txt").write_text("keep")
        with self.assertRaisesRegex(release.ReleaseError, "foreign"):
            self.materialize()
        self.assertEqual([p.name for p in tree.iterdir()], ["mine.txt"])
        shutil.rmtree(tree)

        self.assertEqual(self.materialize(), tree)
        self.assertFalse((tree / ".github").exists())
        lakefile = (tree / "lakefile.lean").read_text()
        self.assertIn('require Eye from "../lean-eye"\n', lakefile)
        self.assertIn("leanOptions := mathlibLeanOptions.push ⟨`Elab.async, false⟩\n", lakefile)
        (tree / ".lake/cache").write_text("kept")
        self.materialize({"Mathlib.A": selections()["Mathlib.A"]})
        self.assertEqual((tree / "Mathlib/B.lean").read_text(), B)
        self.assertTrue((tree / ".lake/cache").is_file())
        with self.assertRaisesRegex(release.ReleaseError, "foreign"):
            self.materialize(protocol=self.protocol | {"version": 2})
        self.assertEqual({path: path.read_bytes() for path in original}, original)

        (self.root / "Eye.lean").write_text(EYE + "\n")
        with self.assertRaisesRegex(release.ReleaseError, "Eye input changed"):
            self.materialize()

    def test_build_blames_unreachable_module_and_accepts_its_repair(self):
        broken = selections()
        broken["Mathlib.B"]["b"]["source"] = "by exact False.elim ?_"
        tree = self.materialize(broken)
        with self.assertRaises(release.BuildFailure) as failure:
            release.build(tree, self.modules)
        self.assertEqual(failure.exception.module, "Mathlib.B")
        self.assertIn("error:", failure.exception.diagnostic)
        self.materialize()
        release.build(tree, self.modules)
        manifest = json.loads((tree / "lake-manifest.json").read_text())
        self.assertEqual({p["name"] for p in manifest["packages"]}, {"Dummy", "Eye"})

    def test_promote_requires_complete_built_secretless_tree_and_free_destination(self):
        chosen = selections()
        tree = self.materialize(chosen)
        self.finish_run(chosen)
        promote = lambda: release.promote(self.root, self.run_dir, tree, self.protocol)
        with self.assertRaisesRegex(release.ReleaseError, "not been built"):
            promote()
        release.build(tree, self.modules)

        self.finish_run(chosen, complete=False, verified_units=2)
        with self.assertRaisesRegex(release.ReleaseError, "not completely verified"):
            promote()
        self.finish_run(chosen)

        destination = self.workspace / "mathlib4-by-eye"
        destination.mkdir()
        with self.assertRaisesRegex(release.ReleaseError, "already exists"):
            promote()
        self.assertEqual(list(destination.iterdir()), [])
        destination.rmdir()

        metrics = (self.run_dir / "metrics.json").read_text()
        (self.run_dir / "metrics.json").write_text(
            metrics[:-1] + ', "run": "sk-test-only-secret"}')
        with self.assertRaisesRegex(release.ReleaseError, "API key"):
            promote()
        self.assertFalse((tree / release.RECORDS).exists())
        (self.run_dir / "metrics.json").write_text(metrics)

        (tree / "notes.txt").write_text("stray")
        with self.assertRaisesRegex(release.ReleaseError, "extra or missing"):
            promote()
        (tree / "notes.txt").unlink()

        promote()
        self.assertFalse(tree.exists())
        self.assertEqual({p.name for p in (destination / "ByEye").iterdir()},
                         {"protocol.json", "selected.jsonl", "metrics.json"})
        self.assertNotIn("sandbox", json.loads((destination / "ByEye/protocol.json").read_text()))
        self.assertFalse((destination / release.OWNER).exists())
        git = ["git", "-C", str(destination)]
        self.assertEqual(subprocess.check_output([*git, "remote"]), b"")
        self.assertNotEqual(subprocess.run([*git, "rev-parse", "--verify", "HEAD"],
                                           capture_output=True).returncode, 0)


if __name__ == "__main__":
    unittest.main()
