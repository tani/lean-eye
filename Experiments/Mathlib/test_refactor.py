"""Offline coding-agent interaction, including the real sandboxed Lean checker."""
from concurrent.futures import Future, ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import test_kimi
from test_eye_policy import EyePolicy
from coding import Owner
from corpus import Corpus
from inputs import ROOT, EYE_LIB, command, digest, encode, filename, load, sha, store
from ledger import Ledger
from refactor import Assembly, Run, absent
from sandbox import Sandbox

setUpModule = test_kimi.setUpModule
tearDownModule = test_kimi.tearDownModule


class Speculation(test_kimi.Fixture):
    def test_saturated_editors_do_not_starve_rechecks_or_assembly(self):
        modules = [f'Editor{i:02}' for i in range(25)]
        dag = {m: [] for m in [*modules, 'Ready']}
        run = Run.__new__(Run)
        run.c = SimpleNamespace(workers=2, directory=self.root)
        run.dag, run.original, run.deps = dag, [object()], [object()]
        run.checkpoint = self.root/'state.json'
        store(run.checkpoint, {})
        for m in dag:
            store(self.root/'modules'/f'{m}.json', {'phase': 'recheck'})
        prepared, reloaded, called, assembled = [], [], [], []

        class Draft:
            def __init__(self, module, phase='editing', deps=None):
                self.module = module
                self.output = None
                self.state = {'phase': phase}
                self.dependencies = deps if deps is not None else run.original

            def prompt(self):
                called.append(self.module)
                return self.module

        class Pool:
            peak = 0

            def __init__(self):
                self.pending = []
                self.released = False

            def submit(self, prompt):
                future = Future()
                if self.released:
                    future.set_result('blocked')
                else:
                    self.pending.append(future)
                return future

            def release(self):
                self.released = True
                for future in self.pending:
                    future.set_result('blocked')

        pool = Pool()

        def prepare(module, deps):
            prepared.append(module)
            return Draft(module, 'ready' if module == 'Ready' else 'editing', deps)

        def reload_owner(corpus, graph, module, deps):
            reloaded.append(module)
            return Draft(module, deps=deps)

        def assemble(group):
            assembled.extend(group)
            pool.release()
            return [Draft(m, 'done', run.deps) for m in group]

        def apply(owner, response):
            owner.state['phase'] = 'blocked'
            return owner

        run.prepare, run.assemble, run.apply = prepare, assemble, apply
        with patch('refactor.Owner', side_effect=reload_owner), ThreadPoolExecutor(max_workers=2) as workers:
            with self.assertRaisesRegex(RuntimeError, 'blocked proofs'):
                run.pipeline(pool, workers)
        self.assertCountEqual(prepared, dag)
        self.assertEqual(assembled, ['Ready'])
        self.assertFalse(reloaded)
        self.assertCountEqual(called, modules)
        self.assertEqual(len(called), len(set(called)))

    def test_high_rank_waiting_draft_preempts_queued_editors_without_losing_output(self):
        editors = [f'Editor{i}' for i in range(5)]
        dag = {m: [] for m in [*editors, 'High']}
        dag.update({f'Child{i}': ['High'] for i in range(4)})
        run = Run.__new__(Run)
        run.c = SimpleNamespace(workers=1, directory=self.root)
        run.dag, run.original, run.deps = dag, [object()], [object()]
        run.checkpoint = self.root/'state.json'
        store(run.checkpoint, {})
        for m in editors:
            store(self.root/'modules'/f'{m}.json', {'phase': 'recheck'})
        prepared, called = [], []

        class Draft:
            def __init__(self, module):
                self.module, self.dependencies = module, run.original
                self.state = {'phase': 'editing'}
                self.output = f'pending:{module}'

            def prompt(self):
                self.assert_output = self.output
                called.append((self.module, self.output))
                return self.module

        class Pool:
            peak = 0

            def __init__(self):
                self.pending = []

            def submit(self, prompt):
                future = Future()
                if 'High' in prepared:
                    future.set_result('blocked')
                else:
                    self.pending.append(future)
                return future

        pool = Pool()

        def prepare(module, deps):
            prepared.append(module)
            if module == 'High':
                for future in pool.pending:
                    future.set_result('blocked')
            return Draft(module)

        def apply(owner, response):
            owner.state['phase'] = 'blocked'
            return owner

        run.prepare, run.apply = prepare, apply
        with patch('refactor.kimi.WIDTHS', (1,)), ThreadPoolExecutor(max_workers=1) as workers:
            with self.assertRaisesRegex(RuntimeError, 'blocked proofs'):
                run.pipeline(pool, workers)
        self.assertLess([m for m, _ in called].index('High'),
                        [m for m, _ in called].index(editors[-1]))
        self.assertCountEqual([m for m, _ in called], dag)
        self.assertTrue(all(output == f'pending:{m}' for m, output in called))

    def test_restored_child_does_not_release_grandchild_early(self):
        graph = Assembly({'A': [], 'B': ['A'], 'C': ['B', 'D'], 'D': []})
        graph.stage('B', integrated=True)
        graph.stage('C')
        graph.stage('D', integrated=True)
        self.assertFalse(graph.ready)
        graph.stage('A', integrated=True)
        self.assertEqual(list(graph.ready), ['C'])

    def test_blocked_import_does_not_block_drafting_or_allow_early_sync(self):
        base, tree = self.root/'base', self.root/'merged'
        dag = {'Small.Parent': [], 'Small.Child': ['Small.Parent']}
        for root in (base, tree):
            (root/'Small').mkdir(parents=True)
            (root/'lean-toolchain').write_bytes((ROOT/'lean-toolchain').read_bytes())
            (root/'lakefile.toml').write_text(
                'name = "Small"\n[[lean_lib]]\nname = "Small"\n' +
                (f'[[require]]\nname = "Eye"\npath = "{ROOT}"\n' if root == tree else ''))
            (root/'Small/Parent.lean').write_text(
                'module\npublic section\ntheorem evidence : True := True.intro\n')
            (root/'Small/Child.lean').write_text(
                'module\npublic import Small.Parent\npublic section\ntheorem consumer : True := evidence\n')
        command(base, 'lake', '--no-cache', 'build', '+Small.Parent')
        (tree/'.lake').mkdir(exist_ok=True)  # normally created by release.materialize
        sources = {filename(m): sha(base/filename(m)) for m in dag}
        protocol = dict(workers=2, sources=sources)
        db = Ledger(self.root/'state.sqlite3', digest(protocol))
        self.addCleanup(db.close)
        store(self.root/'state.json', dict(phase='graph'))
        tools = self.tools()

        def session():
            box = Sandbox(ROOT, self.root)
            self.addCleanup(box.close)
            corpus = Corpus(self.root, self.root, protocol, box, db)
            return Run(corpus, dag, tree, dict.fromkeys(sources, 0o644))

        def finish(owner):
            owner.edit(dict(op='edit', revision=owner.state['revision'],
                            proofs=[dict(id=next(iter(owner.units)), source='by eye')]))
            owner.check()
            self.assertTrue(owner.state['checked'], owner.state['result'])
            owner.save()
            self.upstream.script[owner.prompt()] = [test_kimi.answer('{"op":"finish"}')]

        first = session()
        parent = first.prepare('Small.Parent', first.original)
        parent.state.update(handoff=1)
        parent.save()
        self.upstream.script[parent.prompt()] = [test_kimi.answer('{"op":"blocked","reason":"stuck"}')]
        child = first.prepare('Small.Child', first.original)
        finish(child)
        with self.assertRaisesRegex(RuntimeError, 'blocked proofs'):
            first.run(self.client(tools))
        self.assertEqual(load(parent.path)['phase'], 'blocked')
        staged = load(child.path)
        self.assertEqual(staged['phase'], 'ready')
        self.assertFalse(staged.get('verified'))
        self.assertEqual(sha(tree/'Small/Child.lean'), sources['Small/Child.lean'])

        second = session()
        finish(second.prepare('Small.Parent', second.original))
        second.run(self.client(tools))
        self.assertEqual(len(self.upstream.requests), 3)  # never resend a finished child
        for m in dag:
            state = load(self.root/'modules'/f'{m}.json')
            self.assertEqual(state['built'], state['verified'])
            self.assertEqual(state['verified'], sha(tree/filename(m)))
            self.assertNotEqual(state['verified'], sources[filename(m)])
            self.assertTrue((tree/'.lake/build/lib/lean'/filename(m)).with_suffix('.olean').is_file())


class Coding(test_kimi.Fixture):
    @classmethod
    def setUpClass(cls):
        temp = TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.box = Sandbox(ROOT, Path(temp.name))
        cls.addClassCleanup(cls.box.close)

    def setUp(self):
        super().setUp()
        base = self.root/'base'
        base.mkdir()
        (base/'lakefile.toml').write_text('name = "Fixture"\n')
        (base/'lean-toolchain').write_bytes((ROOT/'lean-toolchain').read_bytes())
        src = base/'Fixture.lean'
        src.write_text('module\npublic section\nexample (P : Prop) (h : P) : P := by exact h\n'
                       'theorem other : True := True.intro\n')
        protocol = dict(workers=2, sources={'Fixture.lean': sha(src)})
        db = Ledger(self.root/'state.sqlite3', digest(protocol))
        self.addCleanup(db.close)
        self.c = Corpus(self.root, self.root, protocol, self.box, db)
        self.c.scan('Fixture')
        self.owner = self.reopen()
        self.a, self.b = self.owner.units

    def reopen(self):
        return Owner(self.c, {'Fixture': []}, 'Fixture', [EYE_LIB])

    def test_dialogue(self):
        client = self.client()
        def send(op, **fields):
            prompt = self.owner.prompt()
            self.upstream.script[prompt] = [test_kimi.answer(encode(dict(op=op, **fields)))]
            response, = client.wave([prompt])
            self.owner.apply(response)
        send('read', module='Fixture', first=1, last=3)
        self.assertIn('3: example', self.owner.prompt())
        rev = self.owner.state['revision']
        send('edit', revision=rev, proofs=[dict(id=self.a, source='by eye [noSuchLemma]')])
        self.assertIn(b'other : True := True.intro', self.owner.source)
        self.assertNotIn(b'by exact h', self.owner.source)
        send('check')
        self.assertFalse(self.owner.state['result']['ok'])
        diagnostic = self.owner.state['result']['diagnostic']
        self.assertTrue(diagnostic)
        self.owner = self.reopen()
        self.assertIn(encode(diagnostic), self.owner.prompt())
        send('read', module='Fixture', first=1, last=4)
        self.assertIn(encode(diagnostic), self.owner.prompt())
        send('edit', revision=rev, proofs=[dict(id=self.a, source='by eye')])
        self.assertIn('stale', self.owner.state['result'])
        self.assertIn(b'by eye [noSuchLemma]', self.owner.source)
        send('edit', revision=self.owner.state['revision'],
             proofs=[dict(id=self.a, source='by eye'), dict(id=self.b, source='by eye_prop')])
        send('finish')
        self.assertEqual(self.owner.state['phase'], 'editing')
        self.assertTrue(self.owner.state['result']['ok'], self.owner.state['result'])
        send('finish')
        self.assertEqual(self.owner.state['phase'], 'ready')
        self.assertEqual(self.reopen().source.count(b'import Eye'), 1)

    def test_atomic_and_confined(self):
        rev = self.owner.state['revision']
        for bad in [dict(proofs=[dict(id=self.b, source='by eye'),dict(id='outside',source='by eye')]),
                    dict(proofs=[dict(id=self.a, source='by eye')]*2),
                    dict(proofs=[dict(id=self.a, source='by eye -- hide')]),
                    dict(helpers=[dict(before='outside', source='private theorem a : True := by eye')]),
                    dict(options={self.a:['maxHeartbeats']})]:
            with self.assertRaises(ValueError):
                self.owner.edit(dict(op='edit', revision=rev, **bad))
            self.assertEqual(self.owner.source, self.owner.original)
        with self.assertRaises(ValueError):
            self.owner.inspect(dict(op='read',module='../.env',first=1,last=2))
        self.owner.edit(dict(op='edit',revision=rev, proofs=[dict(id=self.a,source='by eye')],
                             helpers=[dict(before=self.a,source='private theorem supplemental : True := by eye')],
                             options={self.a:['eye.suggestions']}))
        self.owner.check()
        self.assertTrue(self.owner.state['result']['ok'], self.owner.state['result'])
        self.owner.apply(dict(error=None,answer=dict(op='finish')))
        self.assertEqual(self.owner.state['phase'],'editing')
        self.assertIn('unfinished',self.owner.state['result'])

    def test_last_repair_before_handoff_is_checked(self):
        o = self.owner
        o.state.update(stalled=11, handoff=1)
        o.apply(dict(error=None, answer=dict(op='edit', revision=o.state['revision'],
                     proofs=[dict(id=self.a, source='by eye'), dict(id=self.b, source='by eye')])))
        self.assertEqual(o.state['checked'], o.state['revision'])
        self.assertEqual(o.state['phase'], 'editing')
        self.assertEqual(o.state['best'], 2)
        o.apply(dict(error=None, answer=dict(op='finish')))
        self.assertEqual(o.state['phase'], 'ready')

    def test_last_passing_proof_recalled_after_regression(self):
        o = self.owner
        for source in ['by eye_enum', 'by eye [noSuchName]']:
            o.edit(dict(revision=o.state['revision'], proofs=[dict(id=self.a, source=source)]))
            o.check()
        self.assertFalse(o.state['result']['ok'])
        self.assertIn('"last_passing":"by eye_enum"', o.prompt())

    def test_application_argument(self):
        src = self.root/'base'/'Nested.lean'
        src.write_text('module\npublic section\ndef wrap (h : True) : Subtype (fun _ : Nat => True) := Subtype.mk 1 h\n')
        self.c.protocol['sources']['Nested.lean'] = sha(src)
        self.c.scan('Nested')
        o = Owner(self.c, {'Nested': []}, 'Nested', [EYE_LIB])
        uid, = o.units
        o.edit(dict(revision=o.state['revision'], proofs=[dict(id=uid, source='by eye')]))
        o.check()
        self.assertTrue(o.state['result']['ok'], o.state['result'])

    def test_existing_output(self):
        with self.assertRaises(FileExistsError):
            absent(self.root)
        link = self.root/'foreign'
        link.symlink_to('absent')
        with self.assertRaises(FileExistsError):
            absent(link)
