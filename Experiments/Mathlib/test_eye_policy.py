"""Which refactored proofs the Lean audit accepts. Real sandbox; no model access."""
import os
import subprocess
from pathlib import Path
import tempfile
import unittest

from corpus import enrich
from inputs import EYE_LIB, ROOT
from release import render_refactor
from sandbox import ChildError, Sandbox
from test_whole import TERMINATION

# Each example's original proof is followed by the Eye form that must replace it.
FORMS = (
    ('example (P : Prop) (h : P) : P := by exact h', 'by eye'),
    ('example (P Q : Prop) : ((P → Q) → P) → P :=\n'
     '  fun f => (Classical.em P).elim id fun n => f fun p => absurd p n', 'by eye_prop'),
    ('example (P Q : Prop) (f : P → Q) (p : P) : Q := f p', 'by eye_enum'),
    ('example (P Q : Prop) (f : P → Q) (p : P) : Q := f p', 'by eye_enum!'),
    ('example (P Q : Prop) (f : P → Q) (p : P) : Q := f p', 'by eye_enum (fuel := 64)'),
    ('example (P Q : Prop) (f : P → Q) (p : P) : Q := f p', 'by eye (fuel := 64)'),
    ('example (P Q : Prop) (f : P → Q) (p : P) : Q := f p', 'by eye!'),
    ('example (P Q : Prop) (p : P) (q : Q) : Q ∧ P := ⟨q, p⟩', 'by eye [P ∧ Q]'),
    ('example : True → True ∧ True := fun h => ⟨h, h⟩', 'by eye [fun h => And.intro ?_ ?_]'),
)

BASE = '''module
public section
def value : Nat := 1
theorem local_id (P : Prop) (h : P) : P := by exact h
theorem both (P Q : Prop) (p : P) (q : Q) : P ∧ Q := And.intro p q
theorem later : True := True.intro
'''.encode()

HELPER = 'private theorem pair_of {P Q : Prop} (p : P) (q : Q) : P ∧ Q := by eye\n'


class EyePolicy(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.tmp = Path(tmp.name)
        cls.box = Sandbox(ROOT, cls.tmp)
        cls.addClassCleanup(cls.box.close)
        forms = 'module\npublic section\n' + ''.join(text + '\n' for text, _ in FORMS)
        cls.forms = cls.scan('forms', forms.encode())
        cls.base = cls.scan('base', BASE)
        cls.termination = cls.scan('termination', TERMINATION)

    @classmethod
    def scan(cls, name, source):
        types = cls.tmp/name
        units, summary = enrich('Fixture', source, cls.box.call('scan', 'Fixture', source, {}, [], 60, types))
        return source, units, summary, types

    def rewrite(self, fixture, proofs):
        """Render one replacement per unit; return the module and its audit items."""
        source, units, summary, _ = fixture
        self.assertEqual(len(proofs), len(units))
        choices = {u['id']: u | {'source': proof} for u, proof in zip(units, proofs)}
        rendered, placed, _, _ = render_refactor(source, summary['import_at'], choices,
                                                 private_exports=summary['private_exports'])
        items = [{key: item[key] for key in ('id', 'kind', 'start', 'end', 'goals', 'original', 'column')}
                 for item in placed.values()]
        return rendered, items

    def audit(self, fixture, source, items, helpers=()):
        _, _, summary, types = fixture
        request = dict(refactor=True, items=items, helpers=list(helpers),
                       declarations=summary['declarations'])
        return self.box.call('audit', 'Fixture', source, request, [EYE_LIB], 120, types)

    def accept(self, fixture, source, items, helpers=()):
        rows = self.audit(fixture, source, items, helpers)
        self.assertTrue(rows[-1]['complete'], rows)
        self.assertLessEqual({i['id'] for i in items}, {r['id'] for r in rows[:-1] if r['ok']}, rows)

    def reject(self, fixture, source, items, helpers=()):
        with self.assertRaises(ChildError) as caught:
            self.audit(fixture, source, items, helpers)
        # A verdict from the checker, not a stall or a crash.
        self.assertEqual(caught.exception.kind, 'exit', caught.exception)

    def base_proofs(self, local_id='by eye', both='by eye'):
        return self.rewrite(self.base, [local_id, both, 'by eye'])

    def with_helper(self, helper, both='by eye [pair_of]'):
        """Insert `helper` before `both`, shifting the items that follow it."""
        source, items = self.base_proofs(both=both)
        at = source.index(b'theorem both')
        text = helper.encode()
        for item in items:
            if item['start'] >= at:
                item['start'] += len(text)
                item['end'] += len(text)
        return source[:at] + text + source[at:], items, [{'start': at, 'end': at + len(text)}]

    def test_accepts_every_eye_form(self):
        source, items = self.rewrite(self.forms, [proof for _, proof in FORMS])
        self.accept(self.forms, source, items)

    def test_accepts_one_eye_call_per_termination_goal(self):
        source, items = self.rewrite(self.termination, ['eye', '\n  eye\n  eye!'])
        self.assertEqual([i['goals'] for i in items], [1, 2])
        self.accept(self.termination, source, items)

    def test_termination_goal_contexts_are_per_goal(self):
        source = '''module
public section
def branchCount (n : Nat) : Nat :=
  if h0 : n = 0 then 0
  else if h1 : n = 1 then branchCount (n - 1)
  else branchCount (n - 2)
termination_by n
decreasing_by all_goals omega
'''.encode()
        _, units, _, _ = self.scan('termination_contexts', source)
        unit, = [u for u in units if u['kind'] == 'decreasing_by']
        contexts = unit['goal_contexts']
        self.assertEqual(unit['goals'], 2)
        self.assertEqual(len(contexts), 2)
        self.assertEqual(unit['goal'], '\n\n'.join(c['goal'] for c in contexts))
        self.assertEqual(unit['locals'], contexts[0]['locals'])
        self.assertNotEqual(contexts[0]['locals'], contexts[1]['locals'])
        self.assertTrue(any('h1' in local for local in contexts[0]['locals']))
        self.assertTrue(any('h1' in local for local in contexts[1]['locals']))

    def test_rejects_other_termination_tactics(self):
        for proofs in (['omega', '\n  eye\n  eye'],
                       ['eye', 'all_goals eye'],
                       ['eye', '\n  eye\n  omega'],
                       ['eye', '\n  eye\n  eye\n  done']):
            with self.subTest(proofs=proofs):
                self.reject(self.termination, *self.rewrite(self.termination, proofs))

    def test_accepts_rewritten_theorems(self):
        self.accept(self.base, *self.base_proofs())

    def test_rejects_other_tactics(self):
        for proof in ('by simp [h]', 'by exact h', 'by eye; done', 'by\n  eye\n  done', 'h'):
            with self.subTest(proof=proof):
                self.reject(self.base, *self.base_proofs(local_id=proof))

    def test_rejects_smuggled_hints(self):
        for hint in ('by exact And.intro p q',
                     'And.intro p q',
                     '(And.intro p q)',
                     'show P ∧ Q from And.intro p q',
                     '(And.intro p q : P ∧ Q)',
                     'let x := And.intro p q; x',
                     'sorry',
                     'later',
                     'Eye.PropSearch.sound',
                     '?_, ?_'):
            with self.subTest(hint=hint):
                self.reject(self.base, *self.base_proofs(both=f'by eye [{hint}]'))

    def test_rejects_resupplying_original_instance(self):
        src = b'module\npublic section\nclass Witness (P : Prop) : Prop where\n  ok : P\n' \
              b'theorem projection (P : Prop) [Witness P] : P := Witness.ok\n'
        fixture = self.scan('projection', src)
        for term in ('@Witness.ok P ?_', '@Witness.ok _ ?_'):
            self.reject(fixture, *self.rewrite(fixture, [f'by eye [{term}]']))

    def test_plain_eye_reflection_and_meta_importer(self):
        src = '''module
public meta import Lean
public meta def refresh (e : Lean.Expr) : Lean.MetaM Lean.Expr := Lean.instantiateMVars e
public theorem pierce (P Q : Prop) : ((P → Q) → P) → P :=
  fun f => (Classical.em P).elim id fun n => f fun p => absurd p n
#print pierce
'''.encode()
        fixture = self.scan('reflection', src)
        source, items = self.rewrite(fixture, ['by eye'])
        self.accept(fixture, source, items)
        # Compile only this trusted fixture, never agent-supplied source.
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'Fixture.lean'
            path.write_bytes(source)
            env = dict(os.environ, LEAN_PATH=os.pathsep.join([directory, str(EYE_LIB)]))
            result = subprocess.run(['lean', '-R', directory, '-o', path.with_suffix('.olean'), path],
                                    cwd=ROOT, env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn('Eye.PropSearch.sound', result.stdout)
            result = subprocess.run(['lean', '--stdin'], cwd=ROOT, env=env, text=True,
                                    input='module\npublic import Fixture\n#check refresh\n#check pierce\n',
                                    capture_output=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_quoted_theorem_name_is_not_a_proof(self):
        src = b'''module
public import Lean
public section
def name : Lean.Name := ``True.intro
theorem real : True := True.intro
'''
        f = self.scan('quoted', src)
        self.assertEqual([u['start'] for u in f[1]], [src.rindex(b'True.intro')])
        self.accept(f, *self.rewrite(f, ['by eye']))

    def test_panic_location_is_not_the_message(self):
        src = b'''module
public section
theorem premise : True := True.intro
partial def crash (n : Nat) : Nat := if n == 0 then panic! "zero" else crash (n-1)
'''
        f = self.scan('panic', src)
        source, items = self.rewrite(f, ['by eye'])
        self.accept(f, source, items)
        self.reject(f, source.replace(b'"zero"', b'"oops"'), items)

    def test_universe_pending_in_header(self):
        src = '''module
public section
theorem pending {α : Sort _} (h : Nonempty α) (p : Nonempty α → Prop) :
    p h ↔ p h := Iff.rfl
'''.encode()
        f = self.scan('pending', src)
        self.accept(f, *self.rewrite(f, ['(by eye : Nonempty α)', '(by eye : Nonempty α)', 'by eye']))

    def test_pending_witness_in_header(self):
        src = '''module
public section
theorem pending {α : Sort _} (a : α) (p : Nonempty α → Prop) :
    p ⟨a⟩ ↔ p ⟨a⟩ := Iff.rfl
'''.encode()
        f = self.scan('witness', src)
        self.accept(f, *self.rewrite(f, ['(by eye : Nonempty α)', '(by eye : Nonempty α)', 'by eye']))
        self.reject(f, *self.rewrite(f, ['(by eye (fuel := 0) : Nonempty α)', '(by eye : Nonempty α)', 'by eye']))

    def test_failed_elaboration_keeps_sibling_audits(self):
        src = '''module
public section
theorem pending {α : Sort _} (a : α) (p : Nonempty α → Prop) :
    p ⟨a⟩ ↔ p ⟨a⟩ := Iff.rfl
theorem sibling : True := True.intro
'''.encode()
        fixture = self.scan('failed_elaboration', src)
        source, items = self.rewrite(
            fixture, ['(by eye (fuel := 0) : Nonempty α)',
                      '(by eye : Nonempty α)', 'by eye', 'by eye'])
        with self.assertRaises(ChildError) as caught:
            self.audit(fixture, source, items)
        self.assertEqual(caught.exception.kind, 'exit')
        rows = caught.exception.results
        self.assertFalse(rows[-1]['complete'], rows)
        self.assertFalse(next(r for r in rows[:-1] if r['id'] == items[0]['id'])['ok'], rows)
        self.assertTrue(next(r for r in rows[:-1] if r['id'] == items[-1]['id'])['ok'], rows)

    def test_named_instance_binder_is_not_a_proof(self):
        src = '''module
public section
theorem instance_binder {α : Type} [h : Nonempty α] (p : Nonempty α → Prop)
    (hp0 : p h) (hp : p h := hp0) : p h := hp
'''.encode()
        f = self.scan('instance_binder', src)
        originals = [u['original'] for u in f[1]]
        self.assertEqual(originals, ['h', 'h', 'hp0', 'h', 'hp'])
        self.assertNotIn(src.index(b'h : Nonempty'), [u['start'] for u in f[1]])

    def test_inferred_dependent_proof_binder(self):
        src = '''module
public section
theorem witness {α : Type} (p : α → Prop) (P : (x : α) → p x → Prop)
    (a : α) (ha : p a) (hP : P a ha) : ∃ x h, P x h := ⟨a, ha, hP⟩
'''.encode()
        f = self.scan('dependent', src)
        replacements = {'ha': '(by eye : p a)', 'h': '(by eye : p x)',
                        '⟨a, ha, hP⟩': 'by eye [Exists.intro a (Exists.intro ha ?_)]'}
        self.accept(f, *self.rewrite(f, [replacements[u['original']] for u in f[1]]))

    def test_loop_state_projection_in_partial_def(self):
        src = r'''module
public section
partial def scan (L : String.Slice) (n : Nat) : Nat :=
  if L.startsWith "--" then
    let (pos, diff) := Id.run do
      let mut diff := 0
      for ⟨pos, h⟩ in L.positions do
        if pos.get h == '\n' then
          return (pos, diff)
        diff := diff + 1
      return (L.endPos, diff)
    scan (L.sliceFrom pos) (n + diff)
  else n
'''.encode()
        f = self.scan('loop', src)
        source, items = self.rewrite(f, ['(by eye)'])
        self.assertIn(b'pos.get (by eye)', source)
        self.accept(f, source, items)
        self.reject(f, source.replace(b'diff + 1', b'diff + 2'), items)

    def test_scoped_private_export(self):
        src = b'''module
public section
set_option backward.privateInPublic true in
private theorem witness : True := True.intro
set_option backward.privateInPublic true in
def useWitness : Subtype (fun _ : Nat => True) := (Subtype.mk 1 witness)
'''
        f = self.scan('exports', src)
        self.assertEqual(f[2]['private_exports'], [src.index(b'set_option')])
        self.accept(f, *self.rewrite(f, ['by eye', '(by eye)']))
        self.reject(f, *self.rewrite(f, ['by eye [missingLemma]', '(by eye)']))

    def test_original_layout(self):
        src = b'module\npublic section\ntheorem pair (p : True) : True :=\n  let h := id p\n  h\n'
        fixture = self.scan('layout', src)
        self.accept(fixture, *self.rewrite(fixture, ['by eye [True.intro]']))

    def test_rejects_changes_outside_proofs(self):
        source, items = self.base_proofs()
        for old, new in ((b'def value : Nat := 1', b'def value : Nat := 2'),
                         (b'(h : P) : P :=', b'(h : P) : P \xe2\x88\xa8 False :=')):
            with self.subTest(change=new):
                # Same or larger text: items after the edit move by the difference.
                at, delta = source.index(old), len(new) - len(old)
                moved = [i | {'start': i['start'] + delta, 'end': i['end'] + delta} if i['start'] > at else i
                         for i in items]
                self.reject(self.base, source.replace(old, new, 1), moved)
        for extra in ('axiom extra : False\n', 'def extra : Nat := 0\n', 'example : True := by eye\n'):
            with self.subTest(extra=extra):
                self.reject(self.base, source + extra.encode(), items)

    def test_accepts_private_helper(self):
        self.accept(self.base, *self.with_helper(HELPER))

    def test_rejects_undeclared_helper(self):
        source, items, _ = self.with_helper(HELPER)
        self.reject(self.base, source, items)

    def test_rejects_invalid_helpers(self):
        statement = 'pair_of {P Q : Prop} (p : P) (q : Q) : P ∧ Q'
        for helper in (f'private theorem {statement} := ⟨p, q⟩\n',
                       f'private theorem {statement} := by exact ⟨p, q⟩\n',
                       f'private theorem {statement} := by eye [And.intro p q]\n',
                       f'theorem {statement} := by eye\n',
                       f'public theorem {statement} := by eye\n',
                       f'@[simp] {HELPER}',
                       f'private def {statement} := by eye\n',
                       f'private axiom {statement}\n',
                       HELPER + 'private def extra : Nat := 0\n'):
            with self.subTest(helper=helper):
                self.reject(self.base, *self.with_helper(helper))
        with self.subTest(helper='refers to a later theorem'):
            helper = 'private theorem early : True := by eye [later]\n'
            self.reject(self.base, *self.with_helper(helper, both='by eye'))


if __name__ == '__main__':
    unittest.main()
