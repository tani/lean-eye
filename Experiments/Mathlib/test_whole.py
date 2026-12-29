"""End-to-end acceptance boundary tests. No model or upstream network access."""
import importlib
from pathlib import Path
import tempfile
import unittest

from corpus import Corpus, IMPORT, enrich
from inputs import EYE_LIB, ROOT, digest, sha
from ledger import Ledger
from metrics import report
from trials import Trials
from release import render
from sandbox import ChildError, Sandbox
from search import candidate


SOURCE = '''module
public section
example (P : Prop) (h : P) : P := by exact h
def p : Prop := True
def h : True := True.intro
def v : {n : Nat // 0 < n} := ⟨1, by decide⟩
private theorem π₀ : True := by
  /- retain
     this -/
  trivial
protected theorem Nat.τ : True := True.intro
class Valid : Prop where
  valid : True
instance : Valid where
  valid := True.intro
structure PairProof : Type where
  α : True
  β : True
def pair : PairProof := { α := True.intro, β := by trivial }
theorem branches : ∀ n : Nat, n = n
  | 0 => rfl
  | _ + 1 => by rfl
def inferred := True.intro
theorem head?_eq_none_iff : True := True.intro
theorem later : True := True.intro
'''.encode()

TERMINATION = '''module
public section
def count (n : Nat) : Nat :=
  if h : n = 0 then 0 else count (n - 1) + 1
termination_by n
decreasing_by omega

def countPair (n : Nat) : Nat :=
  if h : n < 2 then 1 else countPair (n - 1) + countPair (n - 2)
termination_by n
decreasing_by all_goals omega
'''.encode()


def load_tests(loader, suite, pattern):
    for name in ('ledger', 'metrics', 'kimi', 'release', 'search', 'sandbox'):
        suite.addTests(loader.loadTestsFromModule(importlib.import_module('test_' + name)))
    return suite


class RealCorpus(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.types = Path(tmp.name)/'types'
        cls.box = Sandbox(ROOT, Path(tmp.name))
        cls.addClassCleanup(cls.box.close)
        cls.units, cls.summary = cls.scan(SOURCE, cls.types)

    @classmethod
    def scan(cls, source, types):
        return enrich('Fixture', source, cls.box.call('scan', 'Fixture', source, {}, [], 60, types))

    def probe(self, source, summary, items, combined=False):
        at = summary['import_at']
        request = {'fuel': 64, 'combined': combined,
                   'items': [dict(id=u['id'], start=u['start']+len(IMPORT), end=u['end']+len(IMPORT),
                                  candidates=cs) for u, cs in items]}
        return self.box.call('probe', 'Fixture', source[:at]+IMPORT+source[at:], request, [EYE_LIB], 90)

    def test_inventory(self):
        self.assertEqual([u['original'] for u in self.units], [
            'by exact h', 'True.intro', 'by decide', 'by\n  /- retain\n     this -/\n  trivial',
            'True.intro', 'where\n  valid := True.intro', 'True.intro', 'by trivial', 'rfl', 'by rfl',
            'True.intro', 'True.intro', 'True.intro'])
        self.assertIsNone(self.units[0]['decl'])
        self.assertEqual(self.units[4]['decl'], 'Nat.τ')
        self.assertEqual([u['decl'] for u in self.units if u['kind']=='equation'], ['branches']*2)
        self.assertEqual(self.units[6]['line'], self.units[7]['line'])
        self.assertTrue(all(u['tokens'] > 0 for u in self.units))
        self.assertNotIn('p', [u['decl'] for u in self.units])

    def test_rewrite_and_audit(self):
        choices = {u['id']: u | candidate(u, [[]]) for u in self.units}
        src, items = render(SOURCE, self.summary['import_at'], choices)
        self.assertIn(b': P := by eye', src)
        self.assertIn(b'def p : Prop := True', src)
        self.assertIn('⟨1, by eye⟩'.encode(), src)
        self.assertEqual(src.count(b'/- retain\n     this -/'), 1)
        for item in items.values():
            self.assertEqual(src[item['start']:item['end']], item['source'].encode())
        request = dict(items=list(items.values()), declarations=self.summary['declarations'])
        rows = self.box.call('audit', 'Fixture', src, request, [EYE_LIB], 90, self.types)
        self.assertEqual({r['id'] for r in rows[:-1]}, set(items))
        self.assertTrue(rows[-1]['complete'])
        for corrupt in (src.replace(b'def h : True', b'def h : 0=0 '), src + b'axiom extra : False\n'):
            with self.assertRaises(ChildError):
                self.box.call('audit', 'Fixture', corrupt, request, [EYE_LIB], 90, self.types)

    def test_term_boundary(self):
        source = '''module
public section
theorem head?_eq_none_iff : True := True.intro
example : True := True.intro
example : True → True ∧ True := fun h => ⟨h,h⟩
theorem later : True := True.intro
'''.encode()
        units, summary = self.scan(source, self.types.with_suffix('.guard'))
        u, v = units[1:3]
        cs = [candidate(u, [xs]) for xs in (['head?_eq_none_iff'], ['by trivial'], ['sorry'], ['admit'],
              ['?_','?_'], ['False'], ['later'], ['True.intro]; trivial --'], ['Eye.PropSearch.sound'])]
        for text in ('by eye\naxiom injected : False', 'by eye; done', 'by eye!', 'by eye (fuel := 1)'):
            cs.append(dict(source=text, hash=digest(text.encode()), hints=[[]]))
        sketch = candidate(v, [['fun h => And.intro ?_ ?_']])
        results = self.probe(source, summary, [(u,cs),(v,[sketch])])
        self.assertEqual(len(results), len(cs)+1)
        self.assertEqual({r['hash'] for r in results if r['ok']}, {cs[0]['hash'], sketch['hash']}, results)
        self.assertEqual(results[-1]['classification'], 'sketch')

    def test_persisted_proposal_recovery(self):
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            base = run/'base'
            base.mkdir()
            (base/'lakefile.toml').write_text('name = "Fixture"\n')
            (base/'lean-toolchain').write_bytes((ROOT/'lean-toolchain').read_bytes())
            path = base/'Fixture.lean'
            path.write_text('module\npublic section\nexample : True := True.intro\n')
            protocol = dict(workers=2, sources={'Fixture.lean': sha(path)})
            db = Ledger(run/'state.sqlite3', digest(protocol))
            try:
                corpus = Corpus(run, run, protocol, self.box, db)
                corpus.inventory(['Fixture'])
                unit, = corpus.records('Fixture')['units']
                trials = Trials(corpus)
                trials.fixed('Fixture')
                g = trials.start(unit, 'ramp')
                db.save(unit['id'], 'ramp', 0, g, 'proposed', dict(hints=[[]], diagnostic=''))
            finally:
                db.close()
            db = Ledger(run/'state.sqlite3', digest(protocol))
            try:
                db.resume()
                corpus = Corpus(run, run, protocol, self.box, db)
                trials = Trials(corpus)
                trials.verify('Fixture', 'ramp', 0)
                self.assertFalse(list(trials.jobs([unit], 0, stage='ramp')))
                for _ in range(2):
                    trials.select('Fixture', ramp=True)
                    choices = trials.selections('Fixture')
                    src, items = render(path.read_bytes(), unit['import_at'], choices)
                    corpus.audit('Fixture', src, items, [EYE_LIB])
                    totals = report(run, db, set(), True, {'validated':['selected']})['all']
                    self.assertEqual(totals['conditions']['selected']['kimi_adopted_units'], 1)
                    self.assertEqual(totals['conditions']['selected']['line_ratio'], 1)
                    self.assertEqual(src.count(b':= by eye'), 1)
                self.assertEqual(len(list(db.rows('selected'))), 1)
            finally:
                db.close()

    def test_termination(self):
        types = self.types.with_suffix('.termination')
        units, summary = self.scan(TERMINATION, types)
        blocks = [u for u in units if u['kind']=='decreasing_by']
        self.assertEqual([u['goals'] for u in blocks], [1,2])
        cases = [(u, [candidate(u, [[]]*u['goals'])]) for u in blocks]
        results = self.probe(TERMINATION, summary, cases, True)
        self.assertEqual([r['ok'] for r in results], [True,True], results)
        src, items = render(TERMINATION, summary['import_at'], {u['id']: u | c for u,[c] in cases})
        self.assertNotIn(b'all_goals', src)
        self.assertIn(b'decreasing_by eye', src)
        self.assertIn(b'decreasing_by \n  eye\n  eye', src)
        request = dict(items=list(items.values()), declarations=summary['declarations'])
        rows = self.box.call('audit', 'Fixture', src, request, [EYE_LIB], 90, types)
        self.assertTrue(rows[-1]['complete'])
