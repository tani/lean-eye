"""The owner's prompt after a failed check: which command failed and how to repair it."""
import json
import unittest

import test_refactor

setUpModule = test_refactor.setUpModule
tearDownModule = test_refactor.tearDownModule


class Feedback(test_refactor.Coding):
    # Reuse the fixture only.
    test_dialogue = test_atomic_and_confined = test_last_repair_before_handoff_is_checked = None
    test_last_passing_proof_recalled_after_regression = None
    test_application_argument = test_existing_output = None

    def check(self, source, diagnostic):
        o = self.owner
        o.edit(dict(revision=o.state['revision'],
                    proofs=[dict(id=self.a, source=source), dict(id=self.b, source='by eye')]))
        passed = [k for k in (self.a, self.b) if k not in diagnostic]
        o.audit = lambda dependencies, *, full: dict(
            ok=False, passed=passed, diagnostic='\n'.join(f'{k}: {v}' for k, v in diagnostic.items()))
        o.apply(dict(error=None, answer=dict(op='check')))
        o.state['narrow'] = True
        return json.loads(o.prompt())

    def test_failing_command_follows_each_check(self):
        missing = 'Fixture:4:25: error: eye needs a fully instantiated target'
        prompt = self.check('by eye', {self.b: missing})
        self.assertEqual(prompt['failing']['id'], self.b)
        self.assertEqual(prompt['failing']['errors'], missing)
        self.assertEqual(prompt['failing']['original_line'], 4)
        self.assertIn('theorem other : True := True.intro', prompt['failing']['original_command'])
        self.assertIn('(by eye : TYPE)', prompt['repair'])

        exhausted = 'Fixture:3:35: error: eye exhausted 64 rounds'
        prompt = self.check('by eye_prop', {self.a: exhausted, self.b: missing})
        self.assertEqual(prompt['failing']['id'], self.a)
        self.assertEqual(prompt['failing']['errors'], exhausted)
        self.assertIn('exhausted', prompt['failing']['errors'])
        self.assertIn('fuel', prompt['repair'])

    def test_finish_rechecks_and_handoff_preserves_diagnostic(self):
        o = self.owner
        diagnostic = {self.a: 'Fixture:3:7: error: tactic execution is stuck, goal contains metavariables\n  ?m.14'}
        prompt = self.check('by eye', diagnostic)
        self.assertIn('do not paste', prompt['repair'])
        self.assertEqual(prompt['failing']['target'], o.units[self.a]['goal'])
        o.apply(dict(error=None, answer=dict(op='blocked', reason='need a dependent type')))
        prompt = json.loads(o.prompt())
        self.assertEqual(prompt['handoff'], 'need a dependent type')
        self.assertEqual(prompt['failing']['errors'], diagnostic[self.a])
        o.apply(dict(error=None, answer=dict(op='edit', revision=o.state['revision'],
                                              proofs=[dict(id=self.a, source='by eye_prop')])))
        self.assertFalse(json.loads(o.prompt())['failing']['from_current_revision'])
        called = []
        def audit(dependencies, *, full):
            called.append((dependencies, full))
            return dict(ok=False, passed=[self.a], diagnostic=f'{self.b}: Fixture:4:2: error: unsolved goals')
        o.audit = audit
        o.apply(dict(error=None, answer=dict(op='finish')))
        prompt = json.loads(o.prompt())
        self.assertEqual(called, [(o.dependencies, False)])
        self.assertEqual(o.state['phase'], 'editing')
        self.assertEqual(prompt['failing']['id'], self.b)
        self.assertIsNone(prompt['repair'])

    def test_declaration_rejected_atomically_with_feedback(self):
        o = self.owner
        revision = o.state['revision']
        for source in ('instance : True := by eye', 'private theorem aux : True := by eye'):
            o.apply(dict(error=None, answer=dict(
                op='edit', revision=revision,
                proofs=[dict(id=self.a, source='by eye'), dict(id=self.b, source=source)])))
            self.assertEqual(o.state['revision'], revision)
            self.assertEqual(o.state['proofs'], {})
            self.assertIn('only the proof', o.state['result'])
            self.assertIn('declaration', o.state['result'])

    def test_sizeof_handoff_preserves_target_and_repair(self):
        diagnostic = {self.a: 'Fixture:3:2: error: type mismatch\n  sizeOf x'}
        self.check('by eye', diagnostic)
        self.owner.apply(dict(error=None, answer=dict(op='blocked', reason='sizeOf mismatch')))
        prompt = json.loads(self.owner.prompt())
        self.assertEqual(prompt['failing']['target'], self.owner.units[self.a]['goal'])
        self.assertIn('private helper theorem', prompt['repair'])
        self.assertIn('sizeOf', prompt['repair'])

    def test_goal_contexts_in_prompt(self):
        contexts = [dict(goal='P', locals=[dict(name='h', type='P')])]
        self.owner.units[self.a]['goal_contexts'] = contexts
        prompt = json.loads(self.owner.prompt())
        unit = next(u for u in prompt['units'] if u['id'] == self.a)
        self.assertEqual(unit['goal_contexts'], contexts)

    def test_instructions_describe_prop_holes(self):
        import coding
        self.assertIn('Prop-valued', coding.INSTRUCTIONS)
        self.assertIn('And.intro h ?_', coding.INSTRUCTIONS)
        self.assertIn('one Eye call per goal', coding.INSTRUCTIONS)

    def test_where_proof_prefix_is_added_only_when_missing(self):
        o = self.owner
        o.units[self.a]['kind'] = 'where'
        for source, expected in [('by eye', ':= by eye'), ('  by eye!', ':= by eye!'),
                                 ('by eye_prop', ':= by eye_prop'),
                                 ('by eye_enum', ':= by eye_enum'),
                                 ('by eye_enum!', ':= by eye_enum!'),
                                 (':= by eye_prop', ':= by eye_prop')]:
            o.edit(dict(revision=o.state['revision'],
                        proofs=[dict(id=self.a, source=source)]))
            self.assertEqual(o.state['proofs'][self.a], expected)
            self.assertIn(expected.encode(), o.source)

    def test_stuck_typeclass_advice_feedback(self):
        prompt = self.check('by eye [someLemma]', {self.a: (
            'Fixture:3:12: error: typeclass instance problem is stuck\n  LE ?m.4')})
        self.assertIn('fully instantiated type annotation', prompt['repair'])
        self.assertIn('Sort*', prompt['repair'])
        self.assertIn('complete proof', prompt['repair'])

    def test_named_motive_feedback(self):
        prompt = self.check('by eye', {self.a: (
            "Fixture:3:12: error: Invalid argument name `motive` for function `f`")})
        self.assertIn('recursor signature', prompt['repair'])
        self.assertIn('casesOn', prompt['repair'])

    def test_instructions_cover_dependent_advice_and_termination(self):
        import coding
        for text in ('Sort*', 'casesOn', 'motive', 'typeclass', 'fully instantiated',
                     'separate Eye call for each termination goal', 'eye [h₁]'):
            self.assertIn(text, coding.INSTRUCTIONS)

    def test_targeted_recovery_and_saved_source(self):
        cases = [
            ('by eye [Eq.rec ?_]', 'type mismatch\\n  actual\\n  expected', 'expected types'),
            ('by eye [And.intro h h]', 'eye expected an open proof hole', 'Prop-valued'),
            ('by eye [show P from h]', 'hint is already a proof of the goal', 'Prop-valued'),
            ('by eye [', 'unexpected token', 'proof fragment'),
            ('by eye', 'eye exhausted 64 rounds', 'private helper'),
        ]
        for source, error, advice in cases:
            with self.subTest(error=error):
                prompt = self.check(source, {self.a: 'Fixture:3:2: error: ' + error})
                self.assertEqual(prompt['failing']['source'], source)
                self.assertIn(advice, prompt['repair'])
        self.owner.edit(dict(revision=self.owner.state['revision'],
                             proofs=[dict(id=self.a, source='by eye_prop')]))
        prompt = json.loads(self.owner.prompt())
        self.assertEqual(prompt['failing']['source'], 'by eye')
        self.assertFalse(prompt['failing']['from_current_revision'])

    def test_global_timeout_feedback(self):
        o = self.owner
        o.edit(dict(revision=o.state['revision'], proofs=[dict(id=self.a, source='by eye')]))
        o.audit = lambda dependencies, *, full: dict(ok=False, passed=[], diagnostic='timeout: process timed out')
        o.apply(dict(error=None, answer=dict(op='check')))
        prompt = json.loads(o.prompt())
        self.assertTrue(prompt['failing']['global_error'])
        self.assertIn('fuel', prompt['repair'])
        self.assertEqual(prompt['failing']['source'], 'by eye')

    def test_earlier_error_is_not_misidentified(self):
        prompt = self.check('by eye', {self.a: (
            'Fixture:3:2: error: unknown identifier\n'
            'Fixture:3:12: error: eye needs a fully instantiated target')})
        self.assertIsNone(prompt['repair'])


if __name__ == '__main__':
    unittest.main()
