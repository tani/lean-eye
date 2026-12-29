"""Module sized, immutable scan records and transient elaboration requests."""
import concurrent.futures as cf
from pathlib import Path
import shutil
import threading
import time

from inputs import EYE_LIB, atomic, digest, encode, filename, load, paths, sha, store
from sandbox import ChildError

IMPORT = b'\nimport Eye\n'


def enrich(module, source, rows):
    if not rows or rows[-1].get('complete') is not True:
        raise ValueError(f'incomplete scan: {module}')
    summary = rows[-1]
    cursor = summary['import_at']
    if not 0 <= cursor <= len(source) or summary.get('unresolved'):
        raise ValueError(f'unclassified syntax: {module}')
    units = []
    fingerprint = digest(source)
    for item in sorted(rows[:-1], key=lambda r: r['start']):
        start, end = item['start'], item['end']
        measure = item['measure_start']
        if not (cursor <= measure <= start < end <= len(source)) or item['id'] != f'{module}:{start}:{end}':
            raise ValueError(f'invalid ranges: {module}:{start}:{end}')
        cursor = end
        a, b = item['command_start'], item['command_end']
        if not 0 <= a <= start < end <= b <= len(source):
            raise ValueError(f'invalid command bounds: {item["id"]}')
        prefix = source[source.rfind(b'\n', 0, start)+1:start].decode()
        eol = source.find(b'\n', end)
        text = source[measure:end].decode()
        units.append(dict(item, module=module, source_sha256=fingerprint, import_at=summary['import_at'],
                          original=source[start:end].decode(), declaration=source[a:b].decode(),
                          prefix=prefix, suffix=source[end:eol if eol >= 0 else None].decode(),
                          indent=len(prefix)-len(prefix.lstrip()), column=len(prefix),
                          measure_prefix=source[measure:start].decode(), line=source.count(b'\n', 0, measure)+1,
                          lines=1+text.count('\n'), chars=len(text.replace('\n', '').replace('\r', ''))))
    return units, summary


class Corpus:
    def __init__(self, run, directory, protocol, box, db):
        self.run, self.directory, self.protocol = run, directory, protocol
        self.base, self.box, self.db = run/'base', box, db
        self.original = paths(self.base)
        if EYE_LIB in self.original:
            raise ValueError('Eye leaked into original search path')
        self._worker_cap = protocol['workers']
        self._workers = self._worker_cap
        self._successes = 0
        self._slots_lock = threading.Lock()
        self.stop = threading.Event()
        self.retry = threading.Lock()

    @property
    def workers(self):
        with self._slots_lock:
            return self._workers

    def _success(self):
        with self._slots_lock:
            if self._workers < self._worker_cap:
                self._successes += 1
                if self._successes >= 8:
                    self._workers = min(self._worker_cap, self._workers * 2)
                    self._successes = 0

    def _failure(self, oom):
        with self._slots_lock:
            self._successes = 0
            if oom:
                self._workers = max(1, self._workers // 2)

    def task(self, operation, module):
        for attempt in range(2):
            while True:
                if self.stop.is_set():
                    raise InterruptedError
                if shutil.disk_usage(self.run).free < 15 * 2**30:
                    raise RuntimeError('less than 15 GiB free')
                mem = Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]
                if int(mem) >= 8 * 2**20:
                    break
                self.stop.wait(2)
            try:
                if not attempt:
                    result = operation(module)
                else:
                    with self.retry:
                        result = operation(module)
                self._success()
                return result
            except ChildError as exc:
                self._failure(exc.kind == 'oom')
                if exc.kind not in ('timeout', 'crash', 'oom'):
                    raise
                if attempt:
                    store(self.directory/'isolated'/f'{module}.json',
                          {'reason': exc.kind, 'last_id': exc.results[-1].get('id') if exc.results else None})
                    raise
            except BaseException:
                self._failure(False)
                raise

    def parallel(self, modules, operation):
        queue = iter(modules)
        pool = cf.ThreadPoolExecutor(self._worker_cap)
        active = set()
        try:
            while True:
                while len(active) < self.workers and (m := next(queue, None)) is not None:
                    active.add(pool.submit(self.task, operation, m))
                if not active:
                    return
                done, active = cf.wait(active, return_when=cf.FIRST_COMPLETED)
                for future in done:
                    future.result()
        except BaseException:
            self.stop.set()
            self.box.close()
            raise
        finally:
            pool.shutdown(cancel_futures=True)

    def source(self, module):
        path = filename(module)
        source = (self.base/path).read_bytes()
        if digest(source) != self.protocol['sources'][path]:
            raise ValueError(f'changed source: {module}')
        return source

    def records(self, module):
        path = self.directory/'scans'/f'{module}.json'
        saved = self.db.get(module, 'scan', 0, self.protocol['sources'][filename(module)])
        if not saved or saved[0] != 'verified' or sha(path) != saved[1]['sha256']:
            raise ValueError(f'unverified scan: {module}')
        return load(path)

    def scan(self, module):
        path = self.directory/'scans'/f'{module}.json'
        key = self.protocol['sources'][filename(module)]
        row = self.db.get(module, 'scan', 0, key)
        if row and row[0] == 'verified':
            self.records(module)
            return
        generation = self.db.start(module, 'scan', 0, key)
        source = self.source(module)
        path.parent.mkdir(exist_ok=True, parents=True)
        types = path.with_suffix('.types')
        start = time.monotonic()
        rows = self.box.call('scan', module, source, {}, self.original, 900, types=types)
        seconds = time.monotonic() - start
        units, summary = enrich(module, source, rows)
        store(path, dict(units=units, summary=summary, types_sha256=sha(types), seconds=seconds))
        self.db.save(module, 'scan', 0, generation, 'verified',
                     dict(sha256=sha(path), units=len(units), seconds=seconds))

    def inventory(self, modules):
        self.parallel(modules, self.scan)
        inventory = self.directory/'inventory.jsonl'
        checksum = self.directory/'inventory.sha256'
        with atomic(inventory) as stream:
            for module in sorted(modules):
                for unit in self.records(module)['units']:
                    stream.write(encode(unit) + '\n')
            stream.flush()
            fingerprint = sha(Path(stream.name))
            if checksum.exists() and load(checksum) != fingerprint:
                raise ValueError('inventory drift')
        store(checksum, fingerprint)
        return fingerprint

    def prober(self, module, record, fuel=64, dependencies=None):
        source = self.source(module)
        at = record['summary']['import_at']
        source = source[:at] + IMPORT + source[at:]
        locations = {u['id']: dict(id=u['id'], start=u['start']+len(IMPORT), end=u['end']+len(IMPORT))
                     for u in record['units']}
        lean_path = [EYE_LIB, *self.original] if dependencies is None else dependencies

        def probe(mapping, combined=False):
            if not mapping:
                return []
            items = [dict(locations[k], candidates=[{x: c[x] for x in ('hash', 'source', 'hints')} for c in cs])
                     for k, cs in mapping.items()]
            request = dict(fuel=fuel, items=items, combined=combined)
            rows = self.box.call('probe', module, source, request, lean_path, max(240, 3*record['seconds']))
            expected = sorted((k, c['hash']) for k, cs in mapping.items() for c in cs)
            if sorted((r['id'], r['hash']) for r in rows) != expected or any(type(r['ok']) != bool for r in rows):
                raise ValueError(f'missing, duplicated or unexpected probe result: {module}')
            return rows
        return probe

    def audit(self, module, source, items, dependencies, partial=False):
        record = self.records(module)
        types = self.directory/'scans'/f'{module}.types'
        expected = {u['id'] for u in record['units']}
        if sha(types) != record['types_sha256'] or not items.keys() <= expected or (not partial and items.keys() != expected):
            raise ValueError(f'untrusted snapshot or incomplete coverage: {module}')
        request = dict(items=list(items.values()), declarations=record['summary']['declarations'])
        rows = self.box.call('audit', module, source, request, dependencies,
                             max(240, 3*record['seconds']), types=types)
        if not rows or not rows[-1].get('complete') or sorted(x['id'] for x in rows[:-1]) != sorted(items):
            raise ValueError(f'incomplete audit: {module}')
        return rows
