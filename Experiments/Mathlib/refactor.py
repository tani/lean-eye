"""Kimi-owned Mathlib refactoring, separate from the compression experiment."""
import argparse
import concurrent.futures as cf
from collections import deque
from contextlib import ExitStack, closing
from graphlib import TopologicalSorter
import os
import signal
import sys
import threading
import time

from coding import INSTRUCTIONS, Owner, clean, converse
from corpus import Corpus
from inputs import (ROOT, HOME, TOOLS, CHAIN, REV, EYE_LIB, artifacts, digest, encode,
                    exclusive, filename, graph, identify, load, paths, sha, store)
import kimi
from ledger import Ledger
import release
from sandbox import ChildError, Sandbox

W = HOME/'kimi-refactor-v4371'
BASE = HOME/'itp-v4371/base'
TREE = release.partial_path(ROOT, W)
FINAL = ROOT.parent/release.FINAL
FIRST = ('Mathlib.Basic.Nontrivial.Defs', 'Mathlib.Data.Nat.Basic')


def absent(*targets):
    for target in targets:
        if os.path.lexists(target):
            raise FileExistsError(f'refusing to overwrite {target}')


def inputs():
    if sys.version_info[:2] != (3, 12):
        raise RuntimeError('Python 3.12 required')
    if BASE.is_symlink():
        raise ValueError('unexpected upstream symlink')
    base = BASE.resolve(strict=True)
    pins = identify(base)
    if artifacts(base) != pins['sources'].keys():
        raise ValueError('incomplete original Mathlib build')
    return dict(pins, base=str(base), revision=REV, chain=CHAIN)


def checker(pins):
    return digest([pins['binary'], pins['experiment'], pins['eye']])


def initialize():
    absent(FINAL, TREE, W)
    pins = inputs()
    dag = graph(BASE, pins['sources'])
    codex = kimi.install(TOOLS)
    W.mkdir(mode=0o700)
    (W/'base').symlink_to(pins['base'], target_is_directory=True)
    with closing(Sandbox(ROOT, W)) as box:
        protocol = dict(pins, workers=2, codex=codex, sandbox=box.config, dag=digest(dag))
    store(W/'dag.json', dag)
    store(W/'protocol.json', protocol)
    store(W/'state.json', dict(protocol=digest(protocol), checker=checker(pins), phase='initializing'))
    return protocol, dag


def restore():
    protocol, state, dag = load(W/'protocol.json'), load(W/'state.json'), load(W/'dag.json')
    if (W.is_symlink() or os.readlink(W/'base') != protocol['base'] or
            digest(protocol) != state['protocol'] or digest(dag) != protocol['dag']):
        raise ValueError('unexpected base link, protocol or graph')
    pins = inputs()
    # The immutable protocol still identifies the original ledger and tree.
    # A reviewed Eye upgrade is pinned separately; never adopt a live edit.
    if pins['eye'] != state.get('eye', protocol['eye']) or any(
            pins[k] != protocol[k] for k in ('base', 'sources', 'manifest', 'revision', 'chain')):
        raise ValueError('original Mathlib or Eye changed')
    if state['checker'] != checker(pins):
        with closing(Ledger(W/'state.sqlite3', digest(protocol))) as db:
            db.invalidate(list(dag), ['scan'])
        for path in (W/'modules').glob('*.json'):
            draft = load(path)
            draft.update(checked=None, verified=None, built=None, phase='recheck', best=0,
                         passing={}, audit=None,
                         finished=draft.get('finished', draft['phase'] in ('ready', 'done')),
                         result='Checker changed. Recheck saved edits before finishing.')
            store(path, draft)
        state.update(checker=checker(pins), phase='recheck', scan_failures={})
        store(W/'state.json', state)
    return protocol, dag


def status():
    if not (W/'state.json').exists():
        return {'phase': 'not started'}
    state = load(W/'state.json')
    result = dict(phase=state['phase'], total=len(load(W/'dag.json')),
                  assigned=0, modified=0, verified=0, built=0, proofs=0, helpers=0,
                  staged=0, staged_proofs=0, editing=0, blocked=0, peak=state.get('peak', 0),
                  scan_failed=len(state.get('scan_failures', {})),
                  unresolved=state.get('scan_failures', {}))
    for path in (W/'modules').glob('*.json'):
        s = load(path)
        result['assigned'] += 1
        result['modified'] += bool(s['proofs'])
        result['built'] += s.get('built') == s['revision']
        if s.get('verified') == s['revision']:
            result['verified'] += 1
            result['proofs'] += s['total']
            result['helpers'] += s.get('helper_count', 0)
        elif s['phase'] == 'blocked':
            result['blocked'] += 1
            result['unresolved'][path.stem] = s['reason']
        else:
            if s['phase'] == 'ready':
                result['staged'] += 1
                result['staged_proofs'] += s['total']
            result['editing'] += s['phase'] == 'editing'
            result['unresolved'][path.stem] = s['phase']
    return result


def integrated(tree):
    deps = paths(tree)
    if EYE_LIB not in deps or any(p.is_relative_to(BASE.resolve()) for p in deps):
        raise ValueError('original Mathlib leaked into integrated build')
    return deps


def anchors(owner):
    units = list(owner.units.values())
    names = [u['decl'] for u in units]
    if owner.module == FIRST[0] and 'Function.Injective.exists_ne' not in names:
        raise ValueError('missing Function.Injective.exists_ne')
    if owner.module == FIRST[1]:
        fields = {u['original'] for u in units if u['decl'] == 'Nat.instLinearOrder'}
        expected = {'@Nat.le_refl', '@Nat.le_trans', '@Nat.le_antisymm', '@Nat.le_total',
                    '@Nat.lt_iff_le_and_not_ge'}
        if not expected <= fields or names.count('Nat.succ_injective') != 1:
            raise ValueError('missing Nat proofs: ' + str(expected-fields))
    if owner.module == 'Mathlib.Data.List.Basic' and names.count('List.eq_replicate_length') != 2:
        raise ValueError('missing List.eq_replicate_length branches')


def repair(owner, diagnostic):
    state = owner.state
    state.update(checked=None, verified=None, built=None, phase='editing', result=clean(diagnostic))
    if state.get('failed_build') == state['revision']:
        owner.handoff('same version failed integration again')
    state['failed_build'] = state['revision']
    owner.save()


class Assembly:
    """Each module needs two signals: its draft and all integrated imports."""

    def __init__(self, dag):
        self.sorter = TopologicalSorter(dag)
        self.sorter.prepare()
        self.imports = set(self.sorter.get_ready())
        self.drafts = set()
        self.ready = deque()
        self.completed = set()

    def stage(self, module, *, integrated=False):
        # A restored child can finish loading before its parents. Propagate
        # cached success only once the graph has actually released that child.
        if integrated:
            self.completed.add(module)
        if module not in self.imports:
            self.drafts.add(module)
            return
        queue = [module]
        while queue:
            m = queue.pop()
            if m not in self.completed:
                self.ready.append(m)
                continue
            self.imports.remove(m)
            self.completed.remove(m)
            self.sorter.done(m)
            for child in self.sorter.get_ready():
                self.imports.add(child)
                if child in self.drafts:
                    self.drafts.remove(child)
                    queue.append(child)


class Run:
    def __init__(self, corpus, dag, tree, tracked):
        self.c, self.dag, self.tree = corpus, dag, tree
        self.checkpoint = corpus.directory/'state.json'
        self.known = frozenset(dag)
        self.deps = integrated(tree)
        self.tracked = tracked
        self.original = [EYE_LIB, *self.c.original]
        # Only assembly and repairs against the actual built imports touch this
        # tree. Speculative checks read the pinned, immutable originals instead.
        self.tree_lock = threading.Lock()

    def publishable(self, owner):
        source, _, _, _ = owner.render(owner.state)
        if source != owner.source or digest(source) != owner.state['revision']:
            raise ValueError(f'draft changed: {owner.module}')
        path = filename(owner.module)
        if owner.units:
            audit = owner.audit(owner.dependencies, full=True)
            if not audit['ok']:
                repair(owner, audit['diagnostic'])
                return False
        target = self.tree/path
        if target.is_symlink() or not target.resolve().is_relative_to(self.tree):
            raise ValueError('unexpected source link')
        if sha(target) not in (owner.state['original'], owner.state.get('synced'), owner.state['revision']):
            raise ValueError(f'foreign edit to {path}')
        release._sync(target, source, self.tracked[path], self.tree/'.lake')
        owner.state['synced'] = owner.state['revision']
        owner.save()
        return True

    def prepare(self, module, dependencies):
        try:
            self.c.task(self.c.scan, module)
        except ChildError as exc:
            if exc.kind == 'panic':
                return 'Lean panic during original scan; no verified snapshot'
            if exc.kind != 'exit':
                raise
            return clean(exc.stderr) or 'original scan failed'
        owner = Owner(self.c, self.dag, module, dependencies)
        anchors(owner)
        if owner.state['phase'] == 'blocked':
            owner.state.update(phase='editing', stalled=0, handoff=0)
            owner.save()
        if owner.state['phase'] == 'done':
            if sha(self.tree/filename(module)) != owner.state['verified']:
                raise ValueError(f'changed after integration: {module}')
        return owner

    def integrate(self, owners):
        ready = {o.module: o for o in owners if self.publishable(o)}
        while ready:
            try:
                release._lake(self.tree, self.known, '--no-cache', '--no-ansi', 'build',
                              *('+' + m for m in ready))
                break
            except release.BuildFailure as exc:
                if exc.module not in ready or not ready[exc.module].units:
                    raise
                repair(ready.pop(exc.module), exc.diagnostic)
        for mod, owner in ready.items():
            result = owner.audit(self.deps, full=True) if owner.units else {'ok': True}
            if not result['ok']:
                owner.dependencies = self.deps
                repair(owner, result['diagnostic'])
                continue
            rev = owner.state['revision']
            owner.state.update(verified=rev, built=rev, phase='done', helper_count=result.get('helpers', 0))
            owner.save()
            print('integrated', mod, len(owner.units), flush=True)
        return owners

    def assemble(self, modules):
        with self.tree_lock:
            # Reload from disk, not the speculative owner's search path. A draft
            # is never synced or marked verified merely because it worked there.
            owners = [Owner(self.c, self.dag, m, self.deps) for m in modules]
            if any(o.state['phase'] != 'ready' for o in owners):
                raise ValueError('assembly expected finished drafts')
            return self.integrate(owners)

    def bootstrap(self, module, client):
        deps = self.original
        if module == FIRST[1]:
            deps = self.deps
            if prereqs := self.dag[module]:
                release._lake(self.tree, self.known, '--no-cache', '--no-ansi', 'build',
                              *('+' + m for m in prereqs))
        owner = self.prepare(module, deps)
        if isinstance(owner, str):
            raise RuntimeError(f'{module}: {owner}')
        while owner.state['phase'] in ('editing', 'ready'):
            converse([owner], client)
            if owner.state['phase'] == 'ready':
                self.integrate([owner])
        if owner.state['phase'] != 'done':
            raise RuntimeError(f'{module} blocked; bootstrap incomplete, see {W}/modules')

    def apply(self, owner, response):
        if owner.dependencies is self.deps:
            with self.tree_lock:
                owner.apply(response)
        else:
            owner.apply(response)
        return owner

    def pipeline(self, pool, workers):
        # Topological order is only a priority for authors, never a barrier.
        order = tuple(TopologicalSorter(self.dag).static_order())
        # Prioritize shared imports by distinct transitive consumers. A bit
        # per module avoids counting the same dependent via multiple paths.
        consumers = {m: 1 << i for i, m in enumerate(order)}
        for m in reversed(order):
            for dep in self.dag[m]:
                consumers[dep] |= consumers[m]
        rank = {m: consumers[m].bit_count() for m in order}
        todo = deque(sorted(order, key=lambda m: -rank[m]))
        del consumers
        assembly = Assembly(self.dag)
        prompts, replies, parked = deque(), deque(), deque()
        local, requests = {}, {}
        merging = paused = None
        prefer_local = True
        prompt_turn = parked_turn = 0
        limit = kimi.WIDTHS[-1]
        state = load(self.checkpoint)
        failures = state.setdefault('scan_failures', {})
        state['peak'] = 0
        store(self.checkpoint, state)
        saved = {path.stem: load(path)['phase']
                 for path in (self.c.directory/'modules').glob('*.json')}
        rechecks = {m for m, phase in saved.items() if phase == 'recheck'}
        # Revalidate saved work even with all editors occupied. Never scan the
        # entire untouched graph merely because a model response is slow.
        restore_queue = deque(m for m in todo if saved.get(m) in ('recheck', 'ready', 'done'))
        todo = deque(m for m in todo if saved.get(m) not in ('recheck', 'ready', 'done'))
        last_status = time.monotonic()

        def dispatch(owner):
            phase = owner.state['phase']
            if phase in ('ready', 'done'):
                assembly.stage(owner.module, integrated=phase == 'done')
            elif phase == 'editing':
                if len(prompts) + len(requests) + len(replies) + len(local) < 2 * limit:
                    prompts.append(owner)
                else:
                    # Keep the owner itself: output may contain an unconsumed
                    # response that is not represented by the saved draft.
                    parked.append(owner)

        while True:
            while not paused and (prompts or parked) and len(requests) < limit:
                # Give parked drafts regular turns even when an active editor
                # repeatedly returns to the prompt queue.
                if parked and (not prompts or prompt_turn % 8 == 3):
                    owner = parked.popleft()
                elif prompts and (not parked and prompt_turn % 4 == 3 or prompt_turn % 8 == 7):
                    owner = prompts.popleft()
                else:
                    owner = max((*prompts, *parked), key=lambda o: rank[o.module])
                    (prompts if owner in prompts else parked).remove(owner)
                prompt_turn += 1
                requests[pool.submit(owner.prompt())] = owner

            # Alternate replies with local graph work, so a busy stream cannot
            # indefinitely postpone rechecks or assembly.
            while len(local) < self.c.workers:
                capacity = len(prompts) + len(requests) + len(replies) + len(local) < 2 * limit
                # Make room for a higher-impact unscanned draft rather than
                # letting queued editors occupy every slot indefinitely.
                if (not paused and not capacity and todo and prompts and
                        rank[todo[0]] > min(rank[o.module] for o in prompts)):
                    victim = min(prompts, key=lambda o: rank[o.module])
                    prompts.remove(victim)
                    parked.append(victim)
                    capacity = True
                background = not paused and (
                    (not merging and assembly.ready) or restore_queue or (capacity and (parked or todo)))
                if replies and (prefer_local or not background):
                    owner, response = replies.popleft()
                    local[workers.submit(self.apply, owner, response)] = owner.module
                    prefer_local = False
                elif background:
                    if not merging and assembly.ready:
                        group = [assembly.ready.popleft() for _ in range(min(limit, len(assembly.ready)))]
                        merging = workers.submit(self.assemble, group)
                        local[merging] = None
                    elif restore_queue:
                        m = restore_queue.popleft()
                        local[workers.submit(self.prepare, m, self.original)] = m
                    elif parked and capacity and (not todo or parked_turn % 4 == 3 or
                                                  max(rank[o.module] for o in parked) >= rank[todo[0]]):
                        owner = (parked[0] if parked_turn % 4 == 3 else
                                 max(parked, key=lambda o: rank[o.module]))
                        parked.remove(owner)
                        parked_turn += 1
                        prompts.append(owner)
                    else:
                        m = todo.popleft()
                        parked_turn += 1
                        local[workers.submit(self.prepare, m, self.original)] = m
                    prefer_local = True
                else:
                    break

            if not local and not requests:
                if paused:
                    raise paused
                if prompts:
                    continue
                break
            done, _ = cf.wait((*local, *requests), return_when=cf.FIRST_COMPLETED)
            if pool.peak > state['peak']:
                state['peak'] = pool.peak
                store(self.checkpoint, state)
                print('Kimi peak', state['peak'], flush=True)
            for future in done:
                if future in requests:
                    owner = requests.pop(future)
                    try:
                        replies.append((owner, future.result()))
                    except kimi.Paused as exc:
                        paused = exc  # drain successful siblings before stopping
                    continue
                m = local.pop(future)
                result = future.result()
                if future is merging:
                    merging = None
                    for owner in result:
                        dispatch(owner)
                    continue
                rechecks.discard(m)
                if isinstance(result, str):
                    failures[m] = result
                    store(self.checkpoint, state)
                    continue
                if m in failures:
                    del failures[m]
                    store(self.checkpoint, state)
                dispatch(result)
            now = time.monotonic()
            if now - last_status >= 60:
                print(f'queue active={pool.active} submitted={len(requests)} '
                      f'prompts={len(prompts)} replies={len(replies)} parked={len(parked)} '
                      f'workers={len(local)}/{self.c.workers} rechecks={len(rechecks)}',
                      flush=True)
                last_status = now
        if assembly.sorter.is_active():
            raise RuntimeError(f'blocked proofs or unmerged drafts remain; see {self.c.directory}/modules')

    def run(self, client):
        state = load(self.checkpoint)
        if state['phase'] != 'graph':
            for m in FIRST:
                self.bootstrap(m, client)
            revisions = [sha(self.tree/filename(m)) for m in FIRST]
            if state.get('review') != revisions:
                state.update(phase='review', review=revisions)
                store(self.checkpoint, state)
                raise RuntimeError('Review both bootstrap diffs before resuming the full graph')
            # Bootstrap verification predates assembly of its imports.
            for m in FIRST:
                owner = Owner(self.c, self.dag, m, self.deps)
                owner.state.update(phase='ready', verified=None, built=None)
                owner.save()
            state.update(phase='graph')
            store(self.checkpoint, state)
        with cf.ThreadPoolExecutor(self.c.workers) as workers, client.rolling() as pool:
            try:
                self.pipeline(pool, workers)
            except BaseException:
                self.c.stop.set()
                self.c.box.close()
                raise

    def verify(self):
        tree = self.tree
        expected = load(W/'materialized.json')['files']
        if set(release._files(tree)) != expected.keys() | {release.MANIFEST} or (tree/release.RECORDS).exists():
            raise ValueError('unexpected release files')
        if not release._manifest_ok(load(BASE/release.MANIFEST), load(tree/release.MANIFEST)):
            raise ValueError('unexpected dependency change')
        for name, checksum in expected.items():
            if name not in self.c.protocol['sources'] and sha(tree/name) != checksum:
                raise ValueError(f'changed outside Mathlib: {name}')
        def check(m):
            owner = Owner(self.c, self.dag, m, self.deps)
            anchors(owner)
            s = owner.state
            if (s['phase'] != 'done' or s.get('verified') != s['revision'] or s.get('built') != s['revision']
                    or sha(tree/filename(m)) != digest(owner.source)):
                raise ValueError(f'unverified module: {m}')
            if owner.units:
                result = owner.audit(self.deps, full=True)
                if not result['ok']:
                    raise ValueError(f'{m}: {result["diagnostic"]}')
        self.c.parallel(self.dag, check)
        if artifacts(tree) != self.c.protocol['sources'].keys():
            raise ValueError('incomplete independent Mathlib artifacts')


def execute(action):
    if action == 'status':
        return status()
    with exclusive(), ExitStack() as stack:
        protocol, dag = initialize() if action == 'start' else restore()
        state = load(W/'state.json')
        if state['phase'] == 'initializing':
            release.materialize(ROOT, W, dag, {}, protocol)
            release._update_eye(TREE, frozenset(dag))
            state.update(phase='editing')
            store(W/'state.json', state)
        tree = FINAL if state['phase'] == 'complete' else TREE
        if tree.is_symlink() or not tree.is_dir():
            raise ValueError('missing or redirected tree')
        if not release._manifest_ok(load(BASE/release.MANIFEST), load(tree/release.MANIFEST)):
            raise ValueError('unexpected dependency change')
        if tree == TREE:
            absent(FINAL)
            if load(tree/release.OWNER) != release._owner(W, protocol):
                raise ValueError('tree ownership mismatch')
        db = stack.enter_context(closing(Ledger(W/'state.sqlite3', digest(protocol))))
        db.resume()
        box = stack.enter_context(closing(Sandbox(ROOT, W, protocol['sandbox'])))
        run = Run(Corpus(W, W, protocol, box, db), dag, tree, release._tracked(BASE))
        if action == 'verify' or tree == FINAL:
            run.verify()
            return status()
        if kimi.install(TOOLS) != protocol['codex']:
            raise ValueError('changed Codex installation')
        with kimi.Client(ROOT.parent/'.env', TOOLS, instructions=INSTRUCTIONS) as client:
            run.run(client)
        release.build(tree, dag)
        run.verify()
        changed = [tree/name for name, orig in protocol['sources'].items() if sha(tree/name) != orig]
        release._scan(ROOT, [*changed, tree/release.MANIFEST, tree/'lakefile.lean'])
        release._publish(tree, FINAL)
        state.update(phase='complete')
        store(W/'state.json', state)
        return status()


def interrupt(signum, frame):
    raise KeyboardInterrupt


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('start', 'resume', 'status', 'verify'))
    signal.signal(signal.SIGTERM, interrupt)
    try:
        print(encode(execute(parser.parse_args().action)))
    except KeyboardInterrupt:
        sys.exit(130)
    except (OSError, ValueError, RuntimeError) as error:
        sys.exit(str(error))
