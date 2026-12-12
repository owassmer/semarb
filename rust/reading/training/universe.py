"""Freeze the source population for native archive replay. No result or observation
is passed as a training feature. Add any other paged record set by supplying the same
per-page contract (origin, channel, declaration registry, identity field and body field).
Usage: universe.py KALSHI_INVENTORY PMUS_CLOSED OUT_JSONL
"""
from collections import Counter
from pathlib import Path
import hashlib
import gzip
import json
import sys


def manifests(inventory, pmus):
    stats = json.loads((inventory / 'complete.json').read_bytes())
    receipts = Counter()
    pages = Counter()
    done = set()
    with (inventory / 'pages.jsonl').open() as src:
        for line in src:
            row = json.loads(line)
            tier = row['stream']
            if row['page'] != pages[tier] or tier in done:
                raise ValueError(f'page discontinuity in {tier}')
            pages[tier] += 1
            receipts[tier] += row['count']
            if not row['cursor']:
                done.add(tier)
            yield dict(row, origin='kalshi', channel='rest/markets', key='ticker',
                       registry='kalshi rules_primary', field='rules_primary')
    if dict(receipts) != stats['raw'] or done != set(receipts):
        raise ValueError('incomplete Kalshi inventory')
    state = json.loads((pmus / 'STATE.json').read_bytes())
    total = 0
    for page, path in enumerate(sorted(pmus.glob('*.json.gz'))):
        packed = path.read_bytes()
        rows = json.loads(gzip.decompress(packed))['markets']
        total += len(rows)
        yield dict(page=page, stream='pmus_closed', origin='polymarket-us', channel='rest/markets',
                   key='slug', registry='polymarket-us description', field='description',
                   path=str(path.resolve()), count=len(rows), packed_sha256=hashlib.sha256(packed).hexdigest())
    if state['done'] is not True or state['total'] != total:
        raise ValueError('incomplete PMUS inventory')


if __name__ == '__main__':
    inventory, pmus, destination = map(Path, sys.argv[1:])
    totals = Counter()
    with destination.open('x') as out:
        for row in manifests(inventory, pmus):
            totals[row['stream']] += row['count']
            print(json.dumps(row), file=out)
        print(json.dumps(dict(totals=totals)), file=out)
    print(totals)
