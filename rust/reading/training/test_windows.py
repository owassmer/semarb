"""Pinned public controls. ARCHIVE and RECEIPTS additionally verify the parent objects."""
from copy import deepcopy
import gzip
import hashlib
import json
import os
from pathlib import Path
import unittest

from windows import evidence, named_sides, receipts


FIXTURES = Path(__file__).resolve().parents[1]/'tests'/'fixtures'/'pmus'


def market(name, row):
    item, = [x for x in json.loads((FIXTURES/'sides.json').read_bytes())
             if (x['page'], x['row']) == (name, row)]
    if 'ARCHIVE' in os.environ:
        raw = (Path(os.environ['ARCHIVE'])/'pmus_closed'/name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != item['sha256']:
            raise ValueError('archived page changed')
        observed = json.loads(gzip.decompress(raw))['markets'][row]
        if item['fields'] != {k: observed[k] for k in item['fields']}:
            raise ValueError('pinned fields differ from source')
    return item['fields'], item['sha256']


class PublishedSide(unittest.TestCase):
    def test_positional_inversion(self):
        record, _ = market('d20261013_p0022.json.gz', 264)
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
        path = Path('d20261017_p0033.json.gz')
        record, digest = market(path.name, 110)
        receipt = receipts(FIXTURES)[record['slug']]
        if 'RECEIPTS' in os.environ:
            self.assertEqual(receipts(Path(os.environ['RECEIPTS']))[record['slug']], receipt)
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
