"""Reconcile repeated archived observations before splitting by event or estimating rates.
No list of contractual fields: compare the whole publisher record. Report a pure change in
open interest separately, never assume the OTHER differences are irrelevant to a contract.
Usage: revisions.py INVENTORY OUTPUT_JSONL
"""
from collections import Counter
from decimal import Decimal
import gzip
import hashlib
import json
from pathlib import Path
import sys


def ordered(pairs):
    result = dict(sorted(pairs))
    if len(pairs) != len(result):
        raise ValueError('duplicate JSON key')
    return result


def load(page):
    packed = Path(page['path']).read_bytes()
    if hashlib.sha256(packed).hexdigest() != page['packed_sha256']:
        raise ValueError('source SHA mismatch')
    markets = json.loads(gzip.decompress(packed), parse_float=Decimal, object_pairs_hook=ordered)['markets']
    if len(markets) != page['count']:
        raise ValueError('source count mismatch')
    return markets


def records(page):
    markets = load(page)
    for row, name in page['sightings']:
        record = markets[row]
        if record['ticker'] != name:
            raise ValueError('source row mismatch')
        # JSON arrays stay ordered. Decimal retains even sub-micro-unit distinctions.
        oi = [(k,record.pop(k)) for k in ('open_interest_fp',) if k in record]
        yield name, row, hashlib.sha256(repr(record).encode()).digest(), repr(oi)


def reconcile(root, target):
    expected = json.loads((root/'complete.json').read_bytes())
    if expected['extra_observations'] != expected['both_tiers']:
        raise ValueError('overlap is not a pairwise join')
    totals = Counter()
    seen = {}
    pages = {}
    with (root/'repeat-pages.jsonl').open() as src, target.open('x') as dst:
        for line in src:
            page = json.loads(line)
            pages[page['stream'], page['page']] = {k: page[k] for k in ('path', 'packed_sha256', 'count')}
            for name, row, digest, oi in records(page):
                location = (page['stream'],page['page'],row)
                if name not in seen:
                    seen[name] = (location,digest,oi)
                    continue
                prior, other, old_oi = seen.pop(name)
                if prior[0] == page['stream']:
                    raise ValueError('same-tier duplicate')
                if other != digest:
                    before, after = [load(pages[t, p])[i] for t, p, i in (prior, location)]
                    fields = sorted(k for k in before.keys() | after.keys()
                                    if k not in before or k not in after or repr(before[k]) != repr(after[k]))
                    totals['changed:' + ','.join(fields)] += 1
                    print(json.dumps(dict(code=name, locations=[prior,location], fields=fields)),file=dst)
                elif oi != old_oi:
                    totals['open_interest_only'] += 1
                else:
                    totals['identical'] += 1
        if seen or sum(totals.values()) != expected['both_tiers']:
            raise ValueError('unreconciled pair')
        print(json.dumps(dict(totals=totals)),file=dst)
    print(totals)


if __name__ == '__main__':
    reconcile(*map(Path, sys.argv[1:]))
