import concurrent.futures as cf
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from corpus import Corpus
from sandbox import ChildError


def failure(kind):
    return ChildError(kind, None, '', [{'id': 'last'}])


class CorpusSlots(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        with patch('corpus.paths', return_value=[]):
            self.corpus = Corpus(self.root, self.root, {'workers': 8}, None, None)
        disk = patch('corpus.shutil.disk_usage', return_value=type('Disk', (), {'free': 20 * 2**30})())
        memory = patch('pathlib.Path.read_text', return_value='MemAvailable: 999999999 kB')
        disk.start()
        memory.start()
        self.addCleanup(disk.stop)
        self.addCleanup(memory.stop)

    def test_timeout_and_crash_retry_without_reducing_slots(self):
        for kind in ('timeout', 'crash'):
            calls = []

            def operation(module):
                calls.append(module)
                if len(calls) == 1:
                    raise failure(kind)
                return 'ok'

            self.assertEqual(self.corpus.task(operation, kind), 'ok')
            self.assertEqual(calls, [kind, kind])
            self.assertEqual(self.corpus.workers, 8)

    def test_oom_reduces_and_successes_restore_cap(self):
        calls = 0

        def operation(module):
            nonlocal calls
            calls += 1
            if calls == 1:
                raise failure('oom')
            return module

        self.assertEqual(self.corpus.task(operation, 'M'), 'M')
        self.assertEqual(self.corpus.workers, 4)
        for _ in range(6):
            self.corpus.task(lambda module: module, 'M')
        self.assertEqual(self.corpus.workers, 4)
        self.corpus.task(lambda module: module, 'M')
        self.assertEqual(self.corpus.workers, 8)

    def test_failure_resets_recovery_and_failed_retry_is_recorded(self):
        self.corpus._failure(True)
        for _ in range(7):
            self.corpus.task(lambda module: module, 'M')
        with patch('corpus.store') as store:
            with self.assertRaises(ChildError):
                self.corpus.task(lambda module: (_ for _ in ()).throw(failure('timeout')), 'M')
        store.assert_called_once_with(self.root / 'isolated' / 'M.json',
                                      {'reason': 'timeout', 'last_id': 'last'})
        self.assertEqual(self.corpus.workers, 4)
        for _ in range(7):
            self.corpus.task(lambda module: module, 'M')
        self.assertEqual(self.corpus.workers, 4)
        self.corpus.task(lambda module: module, 'M')
        self.assertEqual(self.corpus.workers, 8)

    def test_concurrent_oom_and_recovery_are_serialized(self):
        with cf.ThreadPoolExecutor(max_workers=8) as pool:
            list(pool.map(lambda _: self.corpus._failure(True), range(3)))
        self.assertEqual(self.corpus.workers, 1)
        with cf.ThreadPoolExecutor(max_workers=8) as pool:
            list(pool.map(lambda _: self.corpus.task(lambda module: module, 'M'), range(24)))
        self.assertEqual(self.corpus.workers, 8)

    def test_unretryable_failure_does_not_reduce_slots(self):
        with self.assertRaises(ChildError):
            self.corpus.task(lambda module: (_ for _ in ()).throw(failure('exit')), 'M')
        self.assertEqual(self.corpus.workers, 8)


if __name__ == '__main__':
    unittest.main()
