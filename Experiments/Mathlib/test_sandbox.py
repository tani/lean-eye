"""Isolation and child handling, with a tiny stand-in for ``eye_corpus``."""

import shutil
import subprocess
import tempfile
import threading
import time
import unittest
from pathlib import Path

import sandbox

PROJECT = Path(__file__).resolve().parents[2]

# The stand-in selects its behaviour from the request and reports what it can see.
FAKE_CORPUS = r"""
import Lean.Data.Json
open Lean

def main (args : List String) : IO UInt32 := do
  let [mode, module, source, request, result] := args | return 2
  let req ← IO.ofExcept (Json.parse (← IO.FS.readFile request))
  let act := (req.getObjValAs? String "act").toOption.getD ""
  let out ← IO.FS.Handle.mk result .write
  out.putStrLn "{\"first\":true}"
  out.flush
  if act == "hang" then IO.sleep 600000
  if act == "exit" then return 1
  if act == "panic" then IO.eprintln "PANIC: injected"
  if act == "link" then
    IO.FS.removeFile result
    discard <| IO.Process.output { cmd := "/bin/ln", args := #["-s", ← IO.ofExcept (req.getObjValAs? String "target"), result] }
    return 0
  let path? := (req.getObjValAs? String "types").toOption
  let types ← match path? with
    | some path =>
      if mode == "scan" then IO.FS.writeFile path s!"types of {module}"
      IO.FS.readFile path
    | none => pure ""
  let first := ((← IO.getEnv "LEAN_PATH").getD "").splitOn ":" |>.headD ""
  out.putStrLn <| Json.compress <| Json.mkObj
    [("module", module), ("source", ← IO.FS.readFile source), ("types", types),
     ("dependency", ← IO.FS.readFile (System.FilePath.mk first / "marker"))]
  return 0
"""


class SandboxTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory()
        base = Path(cls._tmp.name).resolve()
        cls.root = base / "workspace" / "project"
        build = cls.root / ".lake/build/bin"
        cls.lib = cls.root / ".lake/build/lib/lean"
        build.mkdir(parents=True)
        cls.lib.mkdir(parents=True)
        (cls.lib / "marker").write_text("from the search path")
        shutil.copy(PROJECT / "lean-toolchain", cls.root)
        (cls.root / "lakefile.toml").write_text('name = "fake"\n')
        (base / "Fake.lean").write_text(FAKE_CORPUS)
        shutil.copy(PROJECT / "lean-toolchain", base)
        for command in (["lean", "-c", "Fake.c", "Fake.lean"], ["leanc", "-O0", "-o", str(build / "eye_corpus"), "Fake.c"]):
            subprocess.run(command, cwd=base, check=True, capture_output=True, timeout=300)
        cls.secret = base / "workspace" / ".env"
        cls.secret.write_text('{"leaked":true}\n')
        cls.run_dir = base / "run"
        cls.sandbox = sandbox.Sandbox(cls.root, cls.run_dir)

    @classmethod
    def tearDownClass(cls):
        cls.sandbox.close()
        cls._tmp.cleanup()

    def call(self, mode="probe", request=None, timeout=120, types=None, box=None):
        return (box or self.sandbox).call(
            mode, "Example.Module", "theorem α : True := trivial\n".encode(), request or {}, [self.lib], timeout, types
        )

    def failure(self, act, **extra) -> sandbox.ChildError:
        with self.assertRaises(sandbox.ChildError) as caught:
            self.call(request={"act": act, **extra})
        return caught.exception

    def test_scan_publishes_types_that_audit_reads(self):
        types = self.run_dir / "Example.types"
        scanned = self.call("scan", types=types)
        self.assertEqual(types.read_text(), "types of Example.Module")
        audited = self.call("audit", types=types)
        for records in (scanned, audited):
            self.assertEqual(records[-1], {
                "module": "Example.Module",
                "source": "theorem α : True := trivial\n",
                "types": "types of Example.Module",
                "dependency": "from the search path",
            })

    def test_refuses_mounts_that_expose_the_workspace(self):
        for exposed in (self.root, self.root.parent, Path("/")):
            with self.subTest(exposed=exposed), self.assertRaises(sandbox.SandboxError):
                self.sandbox.call("probe", "M", b"", {}, [exposed], 60)
        with self.assertRaises(sandbox.SandboxError):
            self.call("audit", types=self.secret.parent)

    def test_stalled_child_is_killed_with_partial_results(self):
        with self.assertRaises(sandbox.ChildError) as caught:
            self.call(request={"act": "hang"}, timeout=3)
        self.assertEqual(caught.exception.kind, "timeout")
        self.assertEqual(caught.exception.results, [{"first": True}])

    def test_failures_are_classified_and_keep_records(self):
        for act, kind in (("exit", "exit"), ("panic", "panic")):
            with self.subTest(act=act):
                error = self.failure(act)
                self.assertEqual(error.kind, kind)
                self.assertEqual(error.results[0], {"first": True})

    def test_result_symlink_is_not_followed(self):
        if self.sandbox.config["backend"] != "docker":
            self.skipTest("the bwrap sandbox contains no program that can create a symlink")
        error = self.failure("link", target=str(self.secret))
        self.assertEqual((error.kind, error.results), ("output", []))

    def test_close_interrupts_running_calls(self):
        box = sandbox.Sandbox(self.root, self.run_dir, self.sandbox.config)
        outcome = []

        def run():
            try:
                outcome.append(self.call(request={"act": "hang"}, timeout=600, box=box))
            except sandbox.SandboxError as error:
                outcome.append(error)

        thread = threading.Thread(target=run)
        thread.start()
        time.sleep(2)
        box.close()
        thread.join(30)
        self.assertFalse(thread.is_alive())
        self.assertIsInstance(outcome[0], sandbox.SandboxError)
        with self.assertRaises(sandbox.SandboxError):
            self.call(box=box)

    def test_recorded_configuration_must_still_hold(self):
        with self.assertRaises(sandbox.SandboxError):
            sandbox.Sandbox(self.root, self.run_dir, {**self.sandbox.config, "threads": 64})


if __name__ == "__main__":
    unittest.main()
