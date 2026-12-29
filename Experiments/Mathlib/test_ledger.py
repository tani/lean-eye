"""Ledger behaviour across interruption, restart, identity and tampering."""

from __future__ import annotations

import signal
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import ledger
from ledger import Ledger, LedgerError, StaleGeneration

HERE = Path(__file__).resolve().parent

# A parent that dies without any cleanup, leaving one row in every live state.
KILLED_PARENT = """
import os, signal, sys
from pathlib import Path
from ledger import Ledger
book = Ledger(Path(sys.argv[1]), "protocol")
book.start("sent", "kimi", 0, "in-sent")
g = book.start("answered", "kimi", 0, "in-answered")
book.save("answered", "kimi", 0, g, "proposed", {"hints": [["Nat.succ_injective"]]})
g = book.start("done", "kimi", 0, "in-done")
book.save("done", "kimi", 0, g, "verified", {"source": "by eye"})
os.kill(os.getpid(), signal.SIGKILL)
"""


class LedgerTestCase(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name).resolve() / "state ?#.sqlite3"

    def open(self, protocol: str = "protocol") -> Ledger:
        book = Ledger(self.path, protocol)
        self.addCleanup(book.close)
        return book


class LedgerRestartTest(LedgerTestCase):
    def test_killed_parent_resumes_without_resending_persisted_work(self) -> None:
        child = subprocess.run(
            [sys.executable, "-c", KILLED_PARENT, str(self.path)], cwd=HERE, timeout=20
        )
        self.assertEqual(child.returncode, -signal.SIGKILL)

        book = self.open()
        self.assertEqual(book.resume(), 1)
        self.assertEqual(book.get("sent", "kimi", 0, "in-sent"), ("pending", {}))
        self.assertEqual(
            book.get("answered", "kimi", 0, "in-answered"),
            ("proposed", {"hints": [["Nat.succ_injective"]]}),
        )
        self.assertEqual(
            book.get("done", "kimi", 0, "in-done"), ("verified", {"source": "by eye"})
        )

        # Re-verification claims the proposal without discarding it.
        generation = book.start("answered", "kimi", 0, "in-answered")
        self.assertEqual(book.get("answered", "kimi", 0, "in-answered")[0], "proposed")
        with self.assertRaises(LedgerError):
            book.save("answered", "kimi", 0, generation, "proposed", {})
        book.save("answered", "kimi", 0, generation, "verified", {"source": "by eye [h]"})

        generation = book.start("sent", "kimi", 0, "in-sent")
        book.save("sent", "kimi", 0, generation, "rejected", {"diagnostic": "failed"})
        self.assertEqual(
            [(id, state) for id, _, state, _ in book.rows("kimi")],
            [("answered", "verified"), ("done", "verified"), ("sent", "rejected")],
        )

    def test_results_from_superseded_generations_are_refused(self) -> None:
        book = self.open()
        before_resume = book.start("a", "fixed", 0, "in")
        proposal = book.start("b", "fixed", 0, "in")
        book.save("b", "fixed", 0, proposal, "proposed", {"source": "by eye"})
        book.resume()

        with self.assertRaises(StaleGeneration):
            book.save("a", "fixed", 0, before_resume, "verified", {})
        with self.assertRaises(StaleGeneration):
            book.save("b", "fixed", 0, proposal, "verified", {})

        first = book.start("a", "fixed", 0, "in")
        second = book.start("a", "fixed", 0, "in")
        with self.assertRaises(StaleGeneration):
            book.save("a", "fixed", 0, first, "verified", {"source": "late"})
        book.save("a", "fixed", 0, second, "verified", {"source": "current"})
        self.assertEqual(book.get("a", "fixed", 0, "in"), ("verified", {"source": "current"}))

    def test_a_finished_attempt_is_adopted_only_once(self) -> None:
        book = self.open()
        for id, outcome in (("ok", "verified"), ("no", "rejected")):
            generation = book.start(id, "selected", 0, "in")
            book.save(id, "selected", 0, generation, outcome, {"n": 1})
            with self.assertRaises(LedgerError):
                book.start(id, "selected", 0, "in")
            with self.assertRaises(LedgerError):
                book.save(id, "selected", 0, generation, "verified", {"n": 2})
            self.assertEqual(book.get(id, "selected", 0, "in"), (outcome, {"n": 1}))
        # Later attempts and other stages are independent rows.
        self.assertIsNone(book.get("no", "selected", 1, "in"))
        self.assertIsNone(book.get("no", "bare", 0, "in"))
        book.start("no", "selected", 1, "other")


class LedgerIdentityTest(LedgerTestCase):
    def test_changed_input_is_refused_in_every_state(self) -> None:
        book = self.open()
        book.start("a", "kimi", 0, "old")
        for _ in ("running", "pending"):
            with self.assertRaises(LedgerError):
                book.get("a", "kimi", 0, "new")
            with self.assertRaises(LedgerError):
                book.start("a", "kimi", 0, "new")
            book.resume()
        generation = book.start("a", "kimi", 0, "old")
        book.save("a", "kimi", 0, generation, "verified", {})
        with self.assertRaises(LedgerError):
            book.get("a", "kimi", 0, "new")

    def test_other_protocol_cannot_open_or_alter_the_ledger(self) -> None:
        book = Ledger(self.path, "protocol")
        book.start("a", "kimi", 0, "in")
        book.close()

        with self.assertRaises(LedgerError):
            Ledger(self.path, "changed")

        self.assertEqual(ledger.status(self.path)["protocol_hash"], "protocol")
        self.assertEqual(self.open().get("a", "kimi", 0, "in"), ("running", {}))


class LedgerIntegrityTest(LedgerTestCase):
    def test_tampered_payload_is_never_returned(self) -> None:
        book = self.open()
        generation = book.start("a", "selected", 0, "in")
        book.save("a", "selected", 0, generation, "verified", {"source": "by eye"})
        other = sqlite3.connect(self.path)
        with other:
            other.execute("""UPDATE attempts SET payload = '{"source":"sorry"}'""")
        other.close()

        with self.assertRaises(LedgerError):
            book.get("a", "selected", 0, "in")
        with self.assertRaises(LedgerError):
            list(book.rows("selected"))

    def test_damaged_file_is_refused(self) -> None:
        self.path.write_bytes(b"not a database" * 100)
        with self.assertRaises(sqlite3.DatabaseError):
            Ledger(self.path, "protocol")

    def test_unserialisable_result_leaves_the_claim_usable(self) -> None:
        book = self.open()
        generation = book.start("a", "bare", 0, "in")
        with self.assertRaises(ValueError):
            book.save("a", "bare", 0, generation, "verified", {"seconds": float("nan")})
        with self.assertRaises(ValueError):
            book.save("a", "bare", 0, generation, "running", {})
        book.save("a", "bare", 0, generation, "verified", {"seconds": 1.0})


class LedgerInvalidationTest(LedgerTestCase):
    def adopt(self, book: Ledger, id: str, stage: str, source: str, attempt: int = 0) -> None:
        generation = book.start(id, stage, attempt, "in")
        book.save(id, stage, attempt, generation, "verified", {"source": source})

    def archived(self, book: Ledger) -> dict[str, list]:
        """Archive stage -> rows."""
        return {
            stage: list(book.rows(stage))
            for stage in book.status()["stages"]
            if stage.startswith("invalidated:")
        }

    def test_only_chosen_rows_are_retracted_and_each_version_is_kept(self) -> None:
        book = self.open()
        for stage in ("selected", "fuel32", "fixed"):
            self.adopt(book, "broken", stage, "first")
        self.adopt(book, "broken", "selected", "retry", attempt=1)
        self.adopt(book, "other", "selected", "keep")

        book.invalidate(["broken"], ["selected", "fuel32", "fuel128"])

        self.assertIsNone(book.get("broken", "selected", 0, "in"))
        self.assertIsNone(book.get("broken", "selected", 1, "in"))
        self.assertIsNone(book.get("broken", "fuel32", 0, "in"))
        self.assertEqual(book.get("broken", "fixed", 0, "in"), ("verified", {"source": "first"}))
        self.assertEqual(book.get("other", "selected", 0, "in"), ("verified", {"source": "keep"}))
        self.assertEqual(book.status()["counts"], {"verified": 2})

        self.adopt(book, "broken", "selected", "second")
        book.invalidate(["broken"], ["selected"])

        archive = self.archived(book)
        self.assertEqual(
            sorted(stage.rsplit(":", 1)[1] for stage in archive), ["fuel32", "selected", "selected"]
        )
        self.assertEqual(
            sorted(payload["source"] for rows in archive.values() for *_, payload in rows),
            ["first", "first", "retry", "second"],
        )

    def test_claims_made_before_invalidation_stay_stale(self) -> None:
        book = self.open()
        stale = book.start("a", "selected", 0, "in")
        book.invalidate(["a"], ["selected"])
        with self.assertRaises(LedgerError):
            book.save("a", "selected", 0, stale, "verified", {})

        # The changed dependencies may also change the input of the new attempt.
        current = book.start("a", "selected", 0, "changed")
        with self.assertRaises(StaleGeneration):
            book.save("a", "selected", 0, stale, "verified", {})
        book.save("a", "selected", 0, current, "verified", {})

    def test_failed_invalidation_changes_nothing(self) -> None:
        book = self.open()
        self.adopt(book, "a", "selected", "first")
        other = sqlite3.connect(self.path)
        with other:
            other.execute(
                "CREATE TRIGGER fail BEFORE DELETE ON attempts BEGIN SELECT RAISE(ABORT, 'x'); END"
            )
        other.close()

        with self.assertRaises(sqlite3.DatabaseError):
            book.invalidate(["a"], ["selected"])
        self.assertEqual(book.get("a", "selected", 0, "in"), ("verified", {"source": "first"}))
        self.assertEqual(self.archived(book), {})


class LedgerReadTest(LedgerTestCase):
    def test_readers_see_committed_state_beside_a_writer(self) -> None:
        book = self.open()
        generation = book.start("a", "fixed", 0, "in")
        book.save("a", "fixed", 0, generation, "verified", {})
        book.start("b", "kimi", 0, "in")

        writer = sqlite3.connect(self.path, isolation_level=None)
        self.addCleanup(writer.close)
        writer.execute("BEGIN IMMEDIATE")
        writer.execute("UPDATE attempts SET status = 'rejected'")
        summary = ledger.status(self.path)

        self.assertEqual(summary["counts"], {"verified": 1, "running": 1})
        self.assertEqual(summary["stages"], {"fixed": {"verified": 1}, "kimi": {"running": 1}})
        writer.execute("ROLLBACK")
        self.assertEqual(book.status(), summary)

    def test_status_works_after_close_and_never_creates_a_ledger(self) -> None:
        with self.assertRaises(FileNotFoundError):
            ledger.status(self.path)
        self.assertFalse(self.path.exists())

        book = Ledger(self.path, "protocol")
        book.start("a", "fixed", 0, "in")
        book.close()
        self.assertEqual(ledger.status(self.path)["counts"], {"running": 1})

    def test_saving_while_iterating_visits_each_row_once(self) -> None:
        book = self.open()
        keys = [(id, attempt) for id in ("a", "b", "c") for attempt in (0, 1)]
        for id, attempt in reversed(keys):
            book.start(id, "kimi", attempt, "in")

        seen = []
        with mock.patch.object(ledger, "PAGE", 2):
            for id, attempt, _, _ in book.rows("kimi"):
                seen.append((id, attempt))
                generation = book.start(id, "kimi", attempt, "in")
                book.save(id, "kimi", attempt, generation, "verified", {})

        self.assertEqual(seen, keys)


if __name__ == "__main__":
    unittest.main()
