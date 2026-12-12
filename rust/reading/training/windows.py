"""Produce an endpoint audit from the disagreement inventory plus all two-time records
in the PMUS archive that state a value for one of its (index, UTC instant) pairs.

Usage: windows.py PMUS_CLOSED_DIR BREAKS_CSV RECEIPT_DIR OUTPUT_JSONL

The parser sees only the unannotated description. Timestamps are evidence labels for the
benchmark, checked by rendering the venue's structured times into the cited Eastern zone.
Same time and index identify *candidates*, not matching methods. The native compiler checks
those. The figures supplied here are published values, not reconstructed tick histories.
"""
import csv
from datetime import datetime, timezone
from decimal import Decimal
import gzip
import hashlib
import json
from pathlib import Path
import sys
from zoneinfo import ZoneInfo


def stamp(raw):
    at = datetime.fromisoformat(raw)
    if at.tzinfo is None:
        raise ValueError(f'no time zone: {raw}')
    return at.astimezone(timezone.utc).isoformat()


def timestamps(raw):
    local = datetime.fromisoformat(raw).astimezone(ZoneInfo('America/New_York'))
    # The issuer uses generic ET and explicit daylight/standard zones. Derive the latter
    # from the instant itself; the two folds of a local hour are different coordinates.
    for zone in ('ET', local.tzname()):
        yield local.strftime(f'%-I:%M%p {zone} on %b %-d, %Y')


def named_sides(market):
    sides = market['marketSides']
    if market['closed'] is not True or market['status'] != 'MARKET_STATUS_RESOLVED':
        raise ValueError('not closed and resolved')
    if len(sides) != 2 or len({s['id'] for s in sides}) != 2:
        raise ValueError('not two distinct side identities')
    for s in sides:
        if (not s['id'] or str(s['marketId']) != str(market['id']) or
                s['identifier'] != market['slug'] or type(s['long']) is not bool):
            raise ValueError('foreign or unbound side')
    long, = [s for s in sides if s['long']]
    short, = [s for s in sides if not s['long']]
    return long, short


def receipts(directory):
    # Only the raw response, not the comparison script's expected or observed columns,
    # supplies the endpoint value. Preserve receipt identity separately from the listing.
    result = {}
    with (directory / 'audit.csv').open() as manifest:
        for row in csv.DictReader(manifest):
            if row['group'] != 'window':
                continue
            slug = row['slug']
            if (not slug or Path(slug).name != slug or row['status'] != '200' or slug in result or
                    row['url'] != f'https://gateway.polymarket.us/v1/markets/{slug}/settlement'):
                raise ValueError(f'invalid settlement receipt: {slug}')
            raw = (directory / f'{slug}.body').read_bytes()
            response = json.loads(raw, parse_float=Decimal, parse_int=Decimal)
            if (hashlib.sha256(raw).hexdigest() != row['sha256'] or response['slug'] != slug
                    or not isinstance(response['settlement'], Decimal)):
                raise ValueError(f'settlement evidence mismatch: {slug}')
            result[slug] = dict(value=str(response['settlement']), sha256=row['sha256'],
                                received=stamp(row['received']), url=row['url'])
    return result


def evidence(path, digest, row, market, receipt):
    terms = market['assetPriceTerms']
    description = market['description']
    observations = []
    for when, key in [('windowStart', 'priceToBeat'), ('windowEnd', 'settlementPrice')]:
        labels = [label for label in timestamps(terms[when]) if description.count(label) == 1]
        if len(labels) != 1:
            raise ValueError(f'{path}:{row} ambiguous time {terms[when]}')
        label = labels[0]
        address = len(description[:description.index(label)].encode())
        price = terms.get(key)
        observations.append(dict(bytes=[address, address+len(label.encode())], at=stamp(terms[when]),
                                 value=price['value'] if price else None,
                                 currency=price['currency'] if price else None))
    item = dict(page=path.name, sha256=digest, row=row, slug=market['slug'], text=description,
                observations=observations, places=terms['priceDecimals'], index=terms['indexSymbol'], target=receipt is not None)
    if receipt is not None:
        long, short = named_sides(market)
        # Published side convention: https://docs.polymarket.us/api-reference/market/overview
        if (terms['marketType'] != 'ASSET_PRICE_MARKET_TYPE_UP_DOWN' or
                (long['description'], short['description']) != ('Yes', 'No')):
            raise ValueError(f'{path}:{row}: different outcome schema')
        value = Decimal(receipt['value'])
        if (value not in (0, 1) or Decimal(long['price']) != value or
                Decimal(short['price']) != 1 - value):
            raise ValueError(f'{path}:{row}: nonbinary or contradictory settlement')
        item.update(receipt=receipt, market_id=market['id'], long=long, short=short,
                    winner=(long if value else short)['description'],
                    expected_resolution='Up' if value else 'Down')
    return item


def challenge(root, table, directory, out):
    verified = receipts(directory)
    with table.open() as stream:
        records = list(csv.DictReader(stream))
    targets = {(r['p_page_sha'], r['pmus']) for r in records}
    if len(targets) != len(records) or not records:
        raise ValueError('empty or repeated target observations')
    if set(verified) != {slug for _, slug in targets}:
        raise ValueError('target and receipt populations differ')
    pages = {digest for digest, _ in targets}
    files = sorted(root.glob('*.json.gz'))
    seen = set()
    keys = set()
    result = []
    for path in files:
        with path.open('rb') as stream:
            digest = hashlib.file_digest(stream, 'sha256').hexdigest()
        if digest not in pages:
            continue
        with gzip.open(path) as f:
            markets = json.load(f)['markets']
        for row, m in enumerate(markets):
            key = digest, m['slug']
            if key not in targets:
                continue
            if key in seen or m['status'] != 'MARKET_STATUS_RESOLVED':
                raise ValueError(f'{key}: duplicated or not resolved')
            seen.add(key)
            item = evidence(path, digest, row, m, verified[m['slug']])
            keys.update((item['index'], o['at']) for o in item['observations'])
            result.append(item)
    if seen != targets:
        raise ValueError(f'missing records: {targets - seen}')
    for path in files:
        packed = path.read_bytes()
        digest = hashlib.sha256(packed).hexdigest()
        for row, market in enumerate(json.loads(gzip.decompress(packed))['markets']):
            terms = market.get('assetPriceTerms')
            if not terms or not terms.get('windowStart') or not terms.get('windowEnd'):
                continue
            if market['status'] != 'MARKET_STATUS_RESOLVED' or (digest, market['slug']) in targets:
                continue
            if any(terms.get(field) and (terms['indexSymbol'], stamp(terms[when])) in keys
                   for when, field in [('windowStart', 'priceToBeat'), ('windowEnd', 'settlementPrice')]):
                result.append(evidence(path, digest, row, market, None))
    with out.open('x') as sink:
        for item in result:
            print(json.dumps(item), file=sink)
    print(len(records), 'targets,', len(result)-len(records), 'other observations from', len(files), 'pages')


if __name__ == '__main__':
    challenge(*map(Path, sys.argv[1:]))
