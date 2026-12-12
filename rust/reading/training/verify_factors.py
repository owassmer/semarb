"""Reconstruct every decision:v1 assignment and effect from the compact incidence
representation alone. The full decisions here are cold validation oracles.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys


def wire(row):
    return json.dumps(row, ensure_ascii=False, separators=(',', ':'), allow_nan=False).encode()


def effect(source, lo, hi):
    return hashlib.sha256(b'SemArb:effect:v1\0' + wire([source, lo, hi, 'question'])).hexdigest()


def expand(incidence):
    tag, reader, versions, graph, slots, programs, points = incidence
    if tag != 'SemArb:order-incidence:v1':
        raise ValueError(tag)
    edges = [(effect(versions[i], lo, hi), strike) for i, lo, hi, strike in slots]
    rows = []
    for graph_id, key, cells in programs:
        for point, (below, through) in points:
            if not (0 <= below <= through <= below + 1):
                raise ValueError('invalid rank')
            assignment = sorted([[graph, graph_id], [key, point]])
            guards = sorted([[k, cells[2 if s < below else 1 if s < through else 0]] for k, s in edges])
            rows.append([assignment, guards])
    return ['SemArb:decision:v1', reader, versions, sorted(rows), [], []]


def audit(file):
    times = []
    counts = Counter()
    ids = set()
    readers = set()
    with file.open() as stream:
        for line in stream:
            item = json.loads(line)
            if item['id'] in ids:
                raise ValueError('duplicate document')
            ids.add(item['id'])
            readers.add(item['reader'])
            r = item['result']
            incidence = r['incidence']
            decoded = expand(incidence)
            if decoded != r['decision'] or decoded[1] != item['reader']:
                raise ValueError('non-equivalent projection')
            full = wire(decoded)
            if hashlib.sha256(full).hexdigest() != r['decision_id']:
                raise ValueError('decision digest')
            counts['assignments'] += len(decoded[3])
            counts['activations'] += sum(len(effects) for _, effects in decoded[3])
            counts['incidence_bytes'] += len(wire(incidence))
            counts['decision_bytes'] += len(full)
            for dt, n in r['replay_updates']:
                times.append(dt)
                counts['changed'] += n
                counts['unchanged_updates'] += n == 0
    if not times or len(readers) != 1:
        raise ValueError('empty replay or mixed readers')
    times.sort()
    print(dict(reader=readers.pop(), requests=len(ids), updates=len(times),
               p50_ns=times[(len(times)-1)//2], p999_ns=times[(999*len(times)-1)//1000],
               maximum_ns=times[-1], **counts))


if __name__ == '__main__':
    audit(Path(sys.argv[1]))
