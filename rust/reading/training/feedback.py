"""Turn archive replay into replayable counterexamples WITHOUT using the settlement
as an input or inventing the converse of a guard. The support of a fired label is tested
only against an unambiguous named outcome. A conflicting observation refutes the conjunction
of the proposed bindings, graph and ordinary-resolution assumptions, not any one in isolation.

Usage: feedback.py MANIFEST_JSONL REPLAY_DIR OUT_DIR
"""
from collections import Counter, defaultdict
from datetime import datetime
import gzip
import hashlib
import json
from pathlib import Path
import sys
from zoneinfo import ZoneInfo


def clocks(raw, clause):
    # Independent check against the IANA calendar. Do not repair printed zones.
    local = datetime.fromisoformat(raw).astimezone(ZoneInfo('America/New_York'))
    labels = []
    for zone in ('EST', 'EDT', 'ET'):
        for month in ('%b', '%B'):
            date = local.strftime(month + ' %-d, %Y')
            time = local.strftime('%-I:%M %p ') + zone
            if time+' on '+date in clause or date+' at '+time in clause:
                labels.append(zone)
    return sorted(set(labels)), local.tzname()


def bundle(page):
    raw = Path(page['path']).read_bytes()
    if hashlib.sha256(raw).hexdigest() != page['packed_sha256']:
        raise ValueError('page digest mismatch')
    return json.loads(gzip.decompress(raw), parse_float=str)['markets']


def classify(market, trace):
    # Nothing about a scalar match tells us that its role was right. Only explicit
    # separating worlds are supervision here, with the entire losing assignment intact.
    if trace['result'] != market['result'] or trace['stated'] != market['expiration_value']:
        raise ValueError('decoded settlement differs from archived record')
    observed = market['result'].casefold()
    if not observed:
        raise ValueError('no named outcome')
    events = []
    for case in trace['support']:
        labels = [effect.split(':', 1)[1] for effect in case['effects'] if effect.startswith('resolution:')]
        if len(labels) != len(case['effects']) or len(labels) > 1:
            raise ValueError('not a single implication')
        consequence = 'inactive' if not labels else 'consistent' if labels[0].casefold() == observed else 'refuted'
        events.append(dict(case, consequence=consequence))
    return events


def feedback(manifest, replay, out):
    out.mkdir(parents=True, exist_ok=False)
    rows = Counter()
    histogram = defaultdict(Counter)
    calendar = Counter()
    exposure = defaultdict(Counter)
    distinct = {}
    sources = set()
    with (replay/'rows.jsonl').open() as stream, manifest.open() as inputs, (out/'separators.jsonl').open('x') as training, (out/'clock.jsonl').open('x') as faults:
        for line in stream:
            entry, source = json.loads(line), json.loads(next(inputs))
            tier = entry['stream']
            if (tier, entry['page'], entry['sha256']) != (source['stream'], source['page'], source['packed_sha256']):
                raise ValueError('wrong manifest')
            expected = source['count']
            statuses = [None]*expected
            for verdict, spans in entry['rows']:
                for start, end in spans:
                    if not (0 <= start < end <= expected) or any(statuses[start:end]):
                        raise ValueError('bad address or repeated verdict')
                    statuses[start:end] = [verdict]*(end-start)
            if None in statuses:
                raise ValueError('row missing')
            histogram[tier].update(statuses)
            rows[tier] += expected
            findings = dict(entry['findings'])
            if len(findings) != len(entry['findings']):
                raise ValueError('duplicate finding')
            affected = [i for i,v in enumerate(statuses) if v.endswith(('/interpretations_differ', '/binding_failure', '/fired_label_differs'))]
            if not affected:
                continue
            markets = bundle(source)
            if len(markets) != expected:
                raise ValueError('count mismatch')
            for row in affected:
                market, trace = markets[row], findings[row]
                name = market[source['key']]
                where = dict(page=entry['page'], stream=tier, row=row, sha256=entry['sha256'], code=name)
                if statuses[row].endswith('/binding_failure'):
                    times = [clocks(market[k],market[source['field']]) for k in ('open_time','close_time')]
                    calendar[str(times)] += 1
                    print(json.dumps(dict(where, clocks=times, reason=trace['failure'])),file=faults)
                    continue
                if not trace.get('support'):
                    print(json.dumps(dict(where, diagnostic=trace)),file=training)
                    continue
                cases = classify(market, trace)
                key = (source['origin'],name)
                fingerprint = json.dumps([market[source['field']],trace],sort_keys=True)
                if key in distinct and fingerprint != distinct[key]:
                    raise ValueError('inconsistent version of a repeated counterexample')
                if key not in distinct:
                    distinct[key] = fingerprint
                    for case in cases:
                        assignment = tuple(sorted(case['assignment'].values()))
                        exposure[str(assignment)][case['consequence']] += 1
                sources.add(market.get('event_ticker',name))
                print(json.dumps(dict(where, assignments=cases)),file=training)
        terminal, = inputs
        if json.loads(terminal)['totals'] != dict(rows):
            raise ValueError('truncated run')
    summary = json.loads((replay/'summary.json').read_bytes())
    if summary['counts'] != dict(histogram) or summary['total'] != dict(rows):
        raise ValueError('independent accounting differs')
    result = dict(index=summary['index'], rows=rows, counts=histogram, calendar=calendar,
                  separating_listings=len(distinct), events=len(sources), assignments=exposure)
    (out/'complete.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    feedback(*map(Path,sys.argv[1:]))
