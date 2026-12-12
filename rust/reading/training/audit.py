"""Verify graph supervision against the pinned archive before fitting or evaluating.

Usage: python audit.py ARCHIVE_ROOT [REPLAY_PAGE ...]

ARCHIVE_ROOT contains the unmodified compressed pages under kalshi_settled and pmus_closed.
The held-out identity is the venue event, not a row within its ladder. Report all overlaps
between supplied replay pages and the three annotated partitions. Never filter the replay.
"""
import gzip
import hashlib
import json
import sys
import subprocess
from collections import Counter
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent


@lru_cache(2)
def page(path):
    packed = path.read_bytes()
    return hashlib.sha256(packed).hexdigest(), json.loads(gzip.decompress(packed))['markets']


def verify_multisource(root, layers, seen_text):
    groups = {}
    stats = Counter()
    for split in ('train', 'test'):
        for line in (HERE/f'multi-{split}.jsonl').read_text().splitlines():
            row = json.loads(line)
            location = row['locator']
            fmt = location['format']
            file = (layers if fmt == 'text' else root) / row['page']
            data = file.read_bytes()
            if hashlib.sha256(data).hexdigest() != row['packed_sha256']:
                raise ValueError(f'{file}: source digest mismatch')
            group = (row['page'],)
            if fmt == 'pdf':
                layer = subprocess.check_output(['pdftotext','-layout','-','-'],input=gzip.decompress(data))
                if hashlib.sha256(layer).hexdigest() != location['layer']:
                    raise ValueError(f'{file}: PDF layer differs')
                body = layer.decode()
            elif fmt == 'json':
                body = json.loads(gzip.decompress(data))
                group += tuple(location['pointer'][:2])
                for key in location['pointer']:
                    body = body[key]
            elif fmt == 'text':
                if json.loads((layers/'cme-sources.json').read_text())[row['page']] != location['url']:
                    raise ValueError(f'{file}: URL differs')
                body = data.decode()
                group += (row['identity'],)
            else:
                raise ValueError(f'{file}: missing text layer')
            start,end = location['chars']
            text = body[start:end]
            if not text or text != row['text'] or text in seen_text or row['split'] != split:
                raise ValueError(f'{file}: repeated or changed clause')
            if groups.setdefault(group, split) != split:
                raise ValueError(f'{file}: evidence group crosses partitions')
            seen_text[text] = split
            stats[split + ':' + row['issuer']] += 1
    return stats


def audit(root, pages, layers):
    stats = {}
    seen_text = {}
    seen_event = {}
    for split in ('train', 'development', 'test'):
        rows = [json.loads(line) for line in (HERE / f'{split}.jsonl').read_text().splitlines()]
        sources = set()
        events = set()
        factors = 0
        for item in rows:
            path = root / item['page']
            digest, markets = page(path)
            if digest != item['packed_sha256']:
                raise ValueError(f'{path}: digest mismatch')
            market = markets[item['row']]
            text = market[item['field']]
            where = (item['page'], item['row'])
            if text != item['text'] or not text or text in seen_text:
                raise ValueError(f'{where}: clause missing, altered or seen twice')
            if set(item) != {'page', 'row', 'field', 'packed_sha256', 'text', 'nodes', 'edges'}:
                raise ValueError(f'{where}: unexpected annotation fields')
            seen_text[text] = split
            sources.add(path)
            if 'event_ticker' in market:
                event = market['event_ticker']
                if seen_event.setdefault(event, split) != split:
                    raise ValueError(f'{where}: {event} crosses splits')
                events.add(event)
            nodes = item['nodes']
            edges = item['edges']
            if not nodes or not edges or len(set(tuple(edge) for edge in edges)) != len(edges):
                raise ValueError(f'{where}: missing graph or duplicate arc')
            for role, start, end in nodes:
                if not role or not (0 <= start < end <= len(text)) or not text[start:end].strip():
                    raise ValueError(f'{where}: invalid operand address')
            for parent, role, tail in edges:
                if not role or not (0 <= parent < len(nodes) and 0 <= tail < len(nodes)):
                    raise ValueError(f'{where}: invalid arc')
            factors += len(edges) + len(nodes)
        stats[split] = dict(clauses=len(rows), kalshi_events=len(events), pages=len(sources), factors=factors)
    for path in pages:
        digest, markets = page(path)
        by_event = Counter(seen_event.get(m['event_ticker'], 'other') for m in markets)
        by_text = Counter(seen_text.get(m.get('rules_primary'), 'other') for m in markets)
        stats[str(path)] = dict(rows=len(markets), sha256=digest, by_event=by_event, by_text=by_text)
    stats['multi'] = verify_multisource(root, layers, seen_text)
    print(json.dumps(stats, indent=2))


if __name__ == '__main__':
    archive = Path(sys.argv[1])
    audit(archive, list(map(Path, sys.argv[2:])), archive.parents[1]/'reading'/'evidence')
