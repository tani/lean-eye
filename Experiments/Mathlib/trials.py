"""The ledger is authoritative; no resubmission of an already persisted proposal."""
from collections import defaultdict
from itertools import batched

import kimi
import search
from inputs import digest


def done(row):
    return row and row[0] in ('verified', 'rejected')


def needs_agent(unit, result):
    return (not result['ok'] or result['classification'] in ('full', 'wrapped') or
            (any(result['hints']) and result['lines'] >= unit['lines']))


def invalid(reason, hints=None):
    return dict(ok=False, diagnostic=reason, hints=hints or [], method='kimi')


class Trials:
    def __init__(self, corpus):
        self.c = corpus
        self.db = corpus.db

    def get(self, u, stage, attempt=0):
        return self.db.get(u['id'], stage, attempt, u['source_sha256'])

    def start(self, u, stage, attempt=0):
        return self.db.start(u['id'], stage, attempt, u['source_sha256'])

    def finish(self, u, stage, result, attempt=0):
        saved = self.get(u, stage, attempt)
        if done(saved):
            if saved[1].get('hash') != result.get('hash'):
                raise ValueError(f'inconsistent result for {u["id"]}')
            return
        gen = self.start(u, stage, attempt)
        self.db.save(u['id'], stage, attempt, gen, 'verified' if result['ok'] else 'rejected', result)

    def fixed(self, module):
        record = self.c.records(module)
        pending = [u for u in record['units'] if not done(self.get(u, 'fixed'))]
        if not pending:
            return
        for u in pending:
            self.start(u, 'fixed')
        results = search.fixed(pending, self.c.prober(module, record))
        for u in pending:
            for stage in ('bare', 'fixed'):
                self.finish(u, stage, results[u['id']][stage])

    def jobs(self, units, attempt, single=False, stage='kimi'):
        pending, previous = {}, {}
        for u in units:
            row = self.get(u, stage, attempt)
            if done(row) or (row and row[0] == 'proposed'):
                continue
            if stage == 'kimi':
                fixed = self.get(u, 'fixed')[1]
                if not needs_agent(u, fixed) or (attempt and fixed['ok']):
                    continue
                if attempt:
                    earlier = self.get(u, stage, attempt-1)
                    if not done(earlier) or earlier[0] == 'verified' or earlier[1].get('terminal'):
                        continue
                    previous[u['id']] = earlier[1]
                else:
                    previous[u['id']] = fixed
            if not u.get('goal'):
                self.finish(u, stage, dict(invalid('missing goal'), terminal=True), attempt)
                continue
            pending[u['id']] = u
        groups = ([u] for u in pending.values()) if single else [list(pending.values())]
        for group in groups:
            compact = any(previous.get(u['id'], {}).get('diagnostic') == 'context' for u in group)
            for ids, prompt in search.batches(group, previous, full=attempt >= 4, compact=compact):
                yield [pending[i] for i in ids], prompt

    def propose(self, client, jobs, attempt, stage):
        generations = {u['id']: self.start(u, stage, attempt) for units, _ in jobs for u in units}
        paused = None
        try:
            replies = client.wave([prompt for _, prompt in jobs])
        except kimi.Paused as exc:
            replies, paused = exc.results, exc
        for (units, prompt), reply in zip(jobs, replies, strict=True):
            if reply is None:
                continue
            stats = reply['stats']
            hints = search.parse(reply['answer'], units)
            for u in units:
                i = u['id']
                payload = dict(stats=stats, prompt_sha256=digest(prompt.encode()), hints=hints.get(i),
                               diagnostic=reply['error'] or ('' if i in hints else 'invalid item'))
                self.db.save(i, stage, attempt, generations[i], 'proposed', payload)
        return paused

    def verify(self, module, stage, attempt, dependencies=None):
        record = self.c.records(module)
        proposed = {u['id']: (u, row[1]) for u in record['units']
                    if (row := self.get(u, stage, attempt)) and row[0] == 'proposed'}
        if not proposed:
            return
        parsed = {k: p['hints'] for k, (_, p) in proposed.items() if p['hints'] is not None}
        found = search.improve(record['units'], parsed, self.c.prober(module, record, dependencies=dependencies))
        for i, (u, payload) in proposed.items():
            result = found.get(i) or invalid(payload['diagnostic'])
            self.finish(u, stage, payload | result, attempt)

    def agents(self, modules, client, sample=None):
        stage = 'ramp' if sample else 'kimi'
        for attempt in range(1 if sample else 6):
            # Previously proposed items are deliberately not part of new prompts.
            def pending():
                for m in modules:
                    units = self.c.records(m)['units']
                    if sample:
                        units = [u for u in units if u['id'] in sample]
                    yield from self.jobs(units, attempt, single=bool(sample), stage=stage)
            verify = lambda m: self.verify(m, stage, attempt)
            self.c.parallel(modules, verify)
            for group in batched(pending(), 25 if sample else 20):
                cursor = 0
                outstanding = set()
                paused = None
                while cursor < len(group):
                    jobs = group[cursor:cursor + client.width]
                    paused = self.propose(client, jobs, attempt, stage)
                    outstanding.update(units[0]['module'] for units, _ in jobs)
                    cursor += len(jobs)
                    if paused or len(outstanding) >= 20 or (sample and cursor >= 20):
                        self.c.parallel(sorted(outstanding), verify)
                        outstanding.clear()
                    if paused:
                        raise paused
                self.c.parallel(sorted(outstanding), verify)

    def choices(self, units, ramp=False):
        found = {}
        for u in units:
            rows = [self.get(u, 'fixed')]
            if ramp:
                rows.insert(0, self.get(u, 'ramp'))
            else:
                rows.extend(self.get(u, 'kimi', n) for n in range(6))
            passed = [row[1] for row in rows if row and row[0] == 'verified']
            if passed:
                found[u['id']] = min(passed, key=search.score)
        return found

    def repair(self, module, record, dependencies, failed, client_factory):
        """Try surviving proofs and then unused model attempts under rewritten dependencies."""
        units = record['units']
        probe = self.c.prober(module, record, dependencies=dependencies)
        pool = {}
        for u in units:
            rows = [self.get(u, 'fixed'), self.get(u, 'bare')]
            rows.extend(self.get(u, 'kimi', n) for n in range(6))
            pool[u['id']] = {r[1]['hash']: r[1] for r in rows if r and r[0] == 'verified'}
        tests = probe({k: list(options.values()) for k, options in pool.items()})
        passed = defaultdict(list)
        previous = {}
        for r in tests:
            i = r['id']
            result = pool[i][r['hash']] | r
            if r['ok']:
                passed[i].append(result)
            else:
                previous[i] = result
        chosen = {i: min(rs, key=search.score) for i, rs in passed.items()}
        pending = [u for u in units if u['id'] not in chosen]
        if pending:
            with client_factory() as client:
                for n in range(6):
                    todo = [u for u in pending if not done(self.get(u, 'kimi', n))]
                    if not todo:
                        continue
                    queued = [u for u in todo if (self.get(u, 'kimi', n) or ('',))[0] != 'proposed']
                    by_id = {u['id']: u for u in queued}
                    for ids, prompt in search.batches(queued, previous, full=n>=4):
                        paused = self.propose(client, [([by_id[i] for i in ids], prompt)], n, 'kimi')
                        if paused:
                            raise paused
                    self.verify(module, 'kimi', n, dependencies)
                    for u in todo:
                        row = self.get(u, 'kimi', n)
                        if done(row):
                            previous[u['id']] = row[1]
                            if row[0] == 'verified':
                                chosen[u['id']] = row[1]
                    pending = [u for u in pending if u['id'] not in chosen]
                    if not pending:
                        break
        if all(i in chosen and chosen[i]['hash'] == old['hash'] for i, old in failed.items()):
            return False
        self.db.invalidate(list(failed), ['selected', 'fuel32', 'fuel128'])
        self.commit_choices(module, record, chosen, probe)
        return all(self.get(u, 'selected')[0] == 'verified' for u in units)

    def select(self, module, ramp=False):
        record = self.c.records(module)
        units = record['units']
        if all(done(self.get(u, 'selected')) for u in units):
            return
        self.commit_choices(module, record, self.choices(units, ramp), self.c.prober(module, record))

    def commit_choices(self, module, record, chosen, probe):
        from release import render
        units = record['units']
        tested = probe({k: [v] for k, v in chosen.items()}, combined=True)
        rejected = {r['id']: r['diagnostic'] for r in tested if not r['ok']}
        valid = {u['id']: u | chosen[u['id']] for u in units if u['id'] in chosen and u['id'] not in rejected}
        _, positions = render(self.c.source(module), record['summary']['import_at'], valid)
        for u in units:
            i = u['id']
            if i not in valid:
                last = next((r[1] for n in reversed(range(6)) if done(r := self.get(u, 'kimi', n))), None)
                fallback = last or self.get(u, 'fixed')[1]
                result = invalid(rejected.get(i, fallback['diagnostic']))
            else:
                result = dict(chosen[i], **{k: positions[i][k] for k in ('start', 'end', 'line')})
            self.finish(u, 'selected', result)

    def selections(self, module, complete=True):
        found = {}
        for u in self.c.records(module)['units']:
            row = self.get(u, 'selected')
            if row and row[0] == 'verified':
                r = row[1]
                if digest(r['source'].encode()) != r['hash'] or search.render(u, r['hints']) != r['source']:
                    raise ValueError(f'inconsistent selection: {u["id"]}')
                found[u['id']] = r | u | {k: r[k] for k in ('lines', 'chars', 'tokens')}
            elif complete:
                raise ValueError(f'unsolved: {u["id"]}')
        return found

    def fuels(self, module):
        record = self.c.records(module)
        for fuel in (32, 128):
            mapping = defaultdict(dict)
            jobs = []
            for u in record['units']:
                for key, stage in [('bare', f'bare{fuel}'), ('selected', f'fuel{fuel}')]:
                    if done(self.get(u, stage)):
                        continue
                    _, result = self.get(u, key)
                    if 'hash' not in result:
                        self.finish(u, stage, invalid('no verified hints'))
                        continue
                    mapping[u['id']][result['hash']] = result
                    jobs.append((u, stage, result))
            responses = self.c.prober(module, record, fuel)({i: list(v.values()) for i,v in mapping.items()})
            table = {(r['id'], r['hash']): r for r in responses}
            for u, stage, old in jobs:
                response = table[u['id'], old['hash']]
                self.finish(u, stage, old | response | {'classification': old['classification']})
