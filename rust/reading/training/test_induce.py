"""Grammar supervision controls on the retained SEC disclosure archive."""

import json
import os
from pathlib import Path
import unittest

from induce import Disclosure, digest, supervision


ROOT = Path(os.environ.get(
    "TRANSFER_ARCHIVE", Path(__file__).resolve().parents[3] / "data/reading/d4/transfer"
))


def declarations(folder):
    # No exercise is needed to expose a shared teaching disclosure.
    rows = {}
    for receipt in folder.glob("*.receipt"):
        path = receipt.with_suffix(".terms")
        if not path.exists():
            path = receipt.with_suffix(".layer")
        rows[digest(path)] = {"layer": str(path), "trials": []}
    return rows


@unittest.skipUnless(ROOT.is_dir(), "set TRANSFER_ARCHIVE to the retained SEC archive")
class Supervision(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.teaching = declarations(ROOT)
        cls.first = declarations(ROOT / "prospective")
        cls.clock = declarations(ROOT / "clock-holdout")
        cls.grammar = ROOT / "clock-holdout/frozen.jsonl"
        cls.extra = ROOT / "prospective/163.terms"

    def test_ungraded_filing_in_later_grammar(self):
        self.assertEqual((len(self.teaching), len(self.first), len(self.clock)), (93, 109, 62))
        report = supervision(self.teaching, self.first, self.grammar, [], 1797106679000000000)
        self.assertEqual(report["grammar_fragments"], 205)
        self.assertEqual(report["grammar_sources"], 43)
        shared, = report["evaluation_overlap"]
        self.assertEqual(shared["evaluation_digest"], digest(self.extra))
        self.assertEqual(shared["fragments"], 12)
        self.assertFalse(shared["graded"])
        self.assertFalse(report["grammar_sources_before_requests"])
        self.assertFalse(report["run_bound_before_requests"])
        earlier = ROOT / "prospective/frozen.jsonl"
        clean = supervision(self.teaching, self.first, earlier, [], report["first_request_ns"])
        self.assertEqual(clean["evaluation_overlap"], [])
        self.assertTrue(clean["grammar_sources_before_requests"])
        self.assertFalse(clean["run_bound_before_requests"])

    def test_clock_requires_every_teaching_source_and_a_strictly_earlier_binding(self):
        with self.assertRaisesRegex(ValueError, "missing grammar disclosure"):
            supervision(self.teaching, self.clock, self.grammar, [], 1797106679000000000)
        args = (self.teaching, self.clock, self.grammar, [self.extra])
        first = 1797106701752849000
        for bound in [first - 1, first, first + 1]:
            report = supervision(*args, bound)
            self.assertEqual(report["evaluation_overlap"], [])
            self.assertEqual(report["first_request_ns"], first)
            self.assertEqual(report["run_bound_before_requests"], bound < first)
            self.assertTrue(report["grammar_sources_before_requests"])

    def test_teaching_text_must_be_at_its_declared_position(self):
        source = Disclosure.read(self.extra)
        rows = [r for r in map(json.loads, self.grammar.read_bytes().splitlines())
                if r["raw"] == source.raw]
        self.assertEqual(len(rows), 12)
        source.check_spans(rows)
        for key, replacement in [("offset", rows[0]["offset"] + 1), ("layer", source.raw),
                                 ("url", "changed"), ("digest", source.terms)]:
            with self.assertRaisesRegex(ValueError, "unbound grammar supervision"):
                source.check_spans([dict(rows[0], **{key: replacement})])


if __name__ == "__main__":
    unittest.main()
