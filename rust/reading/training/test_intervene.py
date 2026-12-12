"""Structural controls on the training and transfer populations (no model needed)."""
import copy
import json
from pathlib import Path
import unittest

from intervene import intervene

HERE = Path(__file__).resolve().parent


def load(path):
    return [json.loads(line) for line in (HERE/path).read_text().splitlines()]


class OperatorInterventions(unittest.TestCase):
    def setUp(self):
        self.training = load('train.jsonl') + load('multi-train.jsonl')
        self.policies = json.loads((HERE/'interventions.json').read_bytes())

    def test_rebind_verbatim_unchanged_arguments(self):
        generated = intervene(self.training, self.policies)
        self.assertTrue(generated)
        original = {r['page']: r for r in self.training if r.get('issuer') == 'ForecastEx'}
        held = {r['text'] for src in ('development.jsonl','test.jsonl','multi-test.jsonl') for r in load(src)}
        exposed = {r['text'] for r in self.training}
        self.assertFalse(exposed & held)
        for item in generated:
            self.assertNotIn(item['text'], exposed | held)
            source = original[item['parent']['page']]
            self.assertEqual(source['packed_sha256'],item['parent']['sha256'])
            self.assertEqual(item['edges'],source['edges'])
            for i, (before, after) in enumerate(zip(source['nodes'], item['nodes'], strict=True)):
                if i == item['parent']['node']:
                    self.assertNotEqual(source['text'][before[1]:before[2]], item['text'][after[1]:after[2]])
                else:
                    self.assertEqual(before[0],after[0])
                    self.assertEqual(source['text'][before[1]:before[2]], item['text'][after[1]:after[2]])

    def test_wrong_parent_and_overlapping_edits_are_rejected(self):
        first = self.policies[0]['sites'][0]
        rows = copy.deepcopy(self.training)
        source, = [r for r in rows if r['page'] == first['page']]
        source['nodes'].append(source['nodes'][first['node']])
        with self.assertRaisesRegex(ValueError,'alter another binding'):
            intervene(rows,self.policies)
        first['sha256'] = '0'*64
        with self.assertRaises(ValueError):
            intervene(self.training,self.policies)

    def test_ordering_cohort_held_out_by_text_and_source(self):
        natural = load('ordering.jsonl')
        training_pdfs = {r['packed_sha256'] for r in self.training}
        training_texts = {r['text'] for r in self.training}
        generated = {r['text'] for r in intervene(self.training,self.policies)}
        unseen = [r for r in natural if r['truth'] and r['text'] not in training_texts]
        self.assertTrue(unseen)
        self.assertFalse(training_pdfs.intersection(r['sha256'] for r in unseen))
        self.assertFalse(generated.intersection(r['text'] for r in unseen))
        self.assertTrue(all(len(r['truth']) == 3 and not set(r['truth'])-set('01') for r in unseen))


if __name__ == '__main__':
    unittest.main()
