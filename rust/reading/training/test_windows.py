"""Recorded side-identity, integrity and finality controls. Run from training/:
ARCHIVE=... RECEIPTS=... python -m unittest test_windows
"""
from copy import deepcopy
import gzip
import hashlib
import json
import os
from pathlib import Path
import unittest

from windows import evidence, named_sides, receipts


def market(name, row):
    path = Path(os.environ['ARCHIVE']) / 'pmus_closed' / name
    with gzip.open(path) as src:
        return json.load(src)['markets'][row]


class PublishedSide(unittest.TestCase):
    def test_positional_inversion(self):
        record = market('d20261013_p0022.json.gz', 264)
        self.assertEqual(str(record['id']), '1406666')
        self.assertEqual(json.loads(record['outcomes']), ['No', 'Yes'])
        self.assertEqual(json.loads(record['outcomePrices']), ['1', '0'])
        long, short = named_sides(record)
        self.assertEqual((long['description'], long['price'], short['price']), ('Yes', '1', '0'))
        record['marketSides'].reverse()
        self.assertEqual(named_sides(record), (long, short))
        for key, value in [('id', short['id']), ('long', False), ('marketId', 'foreign'),
                           ('identifier', 'another market')]:
            control = deepcopy(record)
            next(item for item in control['marketSides'] if item['long'])[key] = value
            with self.assertRaises(ValueError):
                named_sides(control)

    def test_finality_and_contrary_receipt(self):
        path = Path(os.environ['ARCHIVE']) / 'pmus_closed' / 'd20261017_p0033.json.gz'
        record = market(path.name, 110)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        receipt = receipts(Path(os.environ['RECEIPTS']))[record['slug']]
        item = evidence(path, digest, 110, record, receipt)
        self.assertEqual((item['expected_resolution'], item['winner']), ('Up', 'Yes'))
        for amount in ['0', '0.50']:
            with self.assertRaises(ValueError):
                evidence(path, digest, 110, record, dict(receipt, value=amount))
        for change in [dict(closed=False), dict(status='MARKET_STATUS_OPEN')]:
            with self.assertRaises(ValueError):
                evidence(path, digest, 110, dict(record, **change), receipt)


if __name__ == '__main__':
    unittest.main()
