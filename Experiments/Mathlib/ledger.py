"""Durable attempt ledger for the whole-Mathlib run (plan section 4.6).

One database belongs to one protocol; a row is one (stage, id, attempt) and moves
``pending -> running -> proposed -> verified | rejected``.  Only the parent
process writes; it holds the run lock before calling :meth:`Ledger.resume`.
Other processes read with :func:`status`.  :meth:`Ledger.invalidate` moves rows
to an ``invalidated:<version>:<stage>`` archive stage.
"""

from __future__ import annotations

import hashlib
import json
import sqlite3
import threading
import time
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path

PAGE = 1000
ARCHIVE = "invalidated:"

_SOURCES = {
    "proposed": ("running",),
    "verified": ("running", "proposed"),
    "rejected": ("running", "proposed"),
}

_SCHEMA = (
    "CREATE TABLE IF NOT EXISTS meta(key TEXT PRIMARY KEY, value TEXT NOT NULL) WITHOUT ROWID",
    """CREATE TABLE IF NOT EXISTS attempts(
        stage TEXT NOT NULL,
        id TEXT NOT NULL,
        attempt INTEGER NOT NULL,
        input_hash TEXT NOT NULL,
        status TEXT NOT NULL
            CHECK(status IN ('pending', 'running', 'proposed', 'verified', 'rejected')),
        generation INTEGER NOT NULL,
        payload TEXT NOT NULL,
        output_hash TEXT NOT NULL,
        created REAL NOT NULL,
        updated REAL NOT NULL,
        PRIMARY KEY(stage, id, attempt)
    ) WITHOUT ROWID""",
)


class LedgerError(RuntimeError):
    """The ledger refused an operation or its content is not trustworthy."""


class StaleGeneration(LedgerError):
    """A result arrived for a generation that has since been superseded."""


def _digest(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def _decode(stage: str, id: str, attempt: int, text: str, output_hash: str) -> dict:
    if _digest(text) != output_hash:
        raise LedgerError(f"payload hash mismatch: {stage}/{id}/{attempt}")
    return json.loads(text)


def _summary(db: sqlite3.Connection) -> dict:
    """Counts from one snapshot; the caller owns the surrounding transaction."""
    protocol = db.execute("SELECT value FROM meta WHERE key = 'protocol_hash'").fetchone()
    counts: dict[str, int] = {}
    stages: dict[str, dict[str, int]] = {}
    updated = None
    for stage, state, count, latest in db.execute(
        "SELECT stage, status, COUNT(*), MAX(updated) FROM attempts "
        "GROUP BY stage, status ORDER BY stage, status"
    ):
        stages.setdefault(stage, {})[state] = count
        if not stage.startswith(ARCHIVE):
            counts[state] = counts.get(state, 0) + count
        updated = latest if updated is None else max(updated, latest)
    return {
        "protocol_hash": protocol[0] if protocol else None,
        "counts": counts,
        "stages": stages,
        "updated": updated,
    }


def status(db: Path) -> dict:
    """Read-only summary, safe while another process is writing.

    Returns ``{protocol_hash, counts: {status: n}, stages: {stage: {status: n}},
    updated: unix time of the latest transition | None}``.  ``counts`` covers live
    rows only; archive stages appear in ``stages``.
    """
    if not db.is_file():
        raise FileNotFoundError(db)
    connection = sqlite3.connect(f"{db.resolve().as_uri()}?mode=ro", uri=True, isolation_level=None)
    try:
        connection.execute("BEGIN")
        return _summary(connection)
    finally:
        connection.close()


class Ledger:
    def __init__(self, db: Path, protocol_hash: str) -> None:
        self._lock = threading.RLock()
        self._db = sqlite3.connect(db, isolation_level=None, check_same_thread=False)
        try:
            if self._db.execute("PRAGMA journal_mode=WAL").fetchone()[0] != "wal":
                raise LedgerError(f"WAL mode unavailable: {db}")
            self._db.execute("PRAGMA synchronous=FULL")
            check = self._db.execute("PRAGMA quick_check").fetchone()[0]
            if check != "ok":
                raise LedgerError(f"database integrity check failed: {db}: {check}")
            with self._transaction():
                for statement in _SCHEMA:
                    self._db.execute(statement)
                self._db.execute(
                    "INSERT OR IGNORE INTO meta VALUES('protocol_hash', ?)", (protocol_hash,)
                )
                stored = self._db.execute(
                    "SELECT value FROM meta WHERE key = 'protocol_hash'"
                ).fetchone()[0]
                if stored != protocol_hash:
                    raise LedgerError(
                        f"protocol mismatch: ledger {stored}, requested {protocol_hash}; "
                        "use a new run ID"
                    )
        except BaseException:
            self._db.close()
            raise

    @contextmanager
    def _transaction(self, mode: str = "IMMEDIATE") -> Iterator[None]:
        with self._lock:
            self._db.execute(f"BEGIN {mode}")
            try:
                yield
                self._db.execute("COMMIT")
            except BaseException:
                if self._db.in_transaction:
                    self._db.execute("ROLLBACK")
                raise

    def _next(self, counter: str) -> int:
        """Advance a persistent counter; the caller owns the transaction."""
        return int(
            self._db.execute(
                "INSERT INTO meta VALUES(?, 1) ON CONFLICT(key) "
                "DO UPDATE SET value = CAST(value AS INTEGER) + 1 RETURNING value",
                (counter,),
            ).fetchall()[0][0]
        )

    def _row(self, id: str, stage: str, attempt: int) -> tuple | None:
        return self._db.execute(
            "SELECT input_hash, status, generation, payload, output_hash FROM attempts "
            "WHERE stage = ? AND id = ? AND attempt = ?",
            (stage, id, attempt),
        ).fetchone()

    def resume(self) -> int:
        """Requeue interrupted work and invalidate every outstanding generation.

        ``running`` rows become ``pending``; ``proposed`` rows keep their payload
        for re-verification.  Returns the number of requeued rows.
        """
        with self._transaction():
            self._db.execute(
                "UPDATE attempts SET generation = generation + 1 WHERE status = 'proposed'"
            )
            return self._db.execute(
                "UPDATE attempts SET status = 'pending', generation = generation + 1, "
                "updated = ? WHERE status = 'running'",
                (time.time(),),
            ).rowcount

    def get(self, id: str, stage: str, attempt: int, input_hash: str) -> tuple[str, dict] | None:
        with self._lock:
            row = self._row(id, stage, attempt)
        if row is None:
            return None
        stored_input, state, _, payload, output_hash = row
        if stored_input != input_hash:
            raise LedgerError(f"input hash mismatch: {stage}/{id}/{attempt}")
        return state, _decode(stage, id, attempt, payload, output_hash)

    def start(self, id: str, stage: str, attempt: int, input_hash: str) -> int:
        """Claim an attempt and return the generation that :meth:`save` must quote.

        A new, ``pending`` or ``running`` row becomes ``running``.  A ``proposed``
        row stays ``proposed`` (claimed for re-verification only).  Finished rows
        and changed inputs are refused.  Generations are never reused, even after
        :meth:`invalidate` removes a row.
        """
        with self._transaction():
            row = self._row(id, stage, attempt)
            now = time.time()
            if row is None:
                generation = self._next("generation")
                self._db.execute(
                    "INSERT INTO attempts VALUES(?, ?, ?, ?, 'running', ?, '{}', ?, ?, ?)",
                    (stage, id, attempt, input_hash, generation, _digest("{}"), now, now),
                )
                return generation
            stored_input, state, _, _, _ = row
            if stored_input != input_hash:
                raise LedgerError(f"input hash mismatch: {stage}/{id}/{attempt}")
            if state in ("verified", "rejected"):
                raise LedgerError(f"attempt already {state}: {stage}/{id}/{attempt}")
            generation = self._next("generation")
            self._db.execute(
                "UPDATE attempts SET status = ?, generation = ?, updated = ? "
                "WHERE stage = ? AND id = ? AND attempt = ?",
                ("proposed" if state == "proposed" else "running",
                 generation, now, stage, id, attempt),
            )
            return generation

    def save(
        self,
        id: str,
        stage: str,
        attempt: int,
        generation: int,
        status: str,
        payload: dict,
    ) -> None:
        """Commit ``proposed``, ``verified`` or ``rejected`` for a claimed attempt."""
        sources = _SOURCES.get(status)
        if sources is None:
            raise ValueError(f"not a result status: {status!r}")
        text = json.dumps(
            payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False
        )
        with self._transaction():
            row = self._row(id, stage, attempt)
            if row is None:
                raise LedgerError(f"attempt never started: {stage}/{id}/{attempt}")
            _, state, current, _, _ = row
            if current != generation:
                raise StaleGeneration(
                    f"stale generation {generation} (current {current}): {stage}/{id}/{attempt}"
                )
            if state not in sources:
                raise LedgerError(f"illegal transition {state} -> {status}: {stage}/{id}/{attempt}")
            self._db.execute(
                "UPDATE attempts SET status = ?, payload = ?, output_hash = ?, updated = ? "
                "WHERE stage = ? AND id = ? AND attempt = ?",
                (status, text, _digest(text), time.time(), stage, id, attempt),
            )

    def invalidate(self, ids: list[str], stages: list[str]) -> None:
        """Retract every attempt of ``ids`` in ``stages``, atomically.

        The rows move unchanged to ``invalidated:<version>:<stage>``, with a
        version unique to this call, so they can be attempted again.
        """
        keys = [(stage, id) for stage in stages for id in ids]
        with self._transaction():
            prefix = f"{ARCHIVE}{self._next('invalidations')}:"
            self._db.executemany(
                "INSERT INTO attempts SELECT ? || stage, id, attempt, input_hash, status, "
                "generation, payload, output_hash, created, updated FROM attempts "
                "WHERE stage = ? AND id = ?",
                ((prefix, *key) for key in keys),
            )
            self._db.executemany("DELETE FROM attempts WHERE stage = ? AND id = ?", keys)

    def rows(self, stage: str) -> Iterator[tuple[str, int, str, dict]]:
        """Yield ``(id, attempt, status, payload)`` ordered by ``(id, attempt)``.

        Paged by key, so saving while iterating neither repeats nor skips rows.
        """
        after = ("", -1)
        while True:
            with self._lock:
                page = self._db.execute(
                    "SELECT id, attempt, status, payload, output_hash FROM attempts "
                    "WHERE stage = ? AND (id, attempt) > (?, ?) ORDER BY id, attempt LIMIT ?",
                    (stage, *after, PAGE),
                ).fetchall()
            for id, attempt, state, payload, output_hash in page:
                yield id, attempt, state, _decode(stage, id, attempt, payload, output_hash)
            if len(page) < PAGE:
                return
            after = page[-1][:2]

    def status(self) -> dict:
        """Same shape as the module-level :func:`status`."""
        with self._transaction("DEFERRED"):
            return _summary(self._db)

    def close(self) -> None:
        with self._lock:
            self._db.close()
