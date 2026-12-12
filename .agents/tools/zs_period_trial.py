"""Independent replay of every transport and pregame registration of paired periods.
Run with Python assertions enabled: python3 zs_period_trial.py register|follow PREFIX FOLDER CENSUS DEADLINE_EPOCH
"""
from collections import Counter
from pathlib import Path
import json
import sys
import time

from zs_game_protocol import DIR, HISTORY, Store, canonical, checked, digest, pair, read, score, verify
from zs_game_scenarios import evaluate
from zs_forward_variants import differences
from zs_periods import FIELDS, SIDES, library
from zs_weighted_check import check


def audit(model, evidence, original, census, events):
    from itertools import combinations
    from zs_rotations import separate
    data = json.loads(census)
    history, blocks, unavailable = library(HISTORY, data)
    assert unavailable == evidence['injuries']
    lookup = {(game, i): (teams, rows, scores) for group in blocks.values() for game, i, teams, rows, scores in group}
    count = Counter()
    for key, fixture in original['graph'].items():
        group = model['groups'][key]
        paths = evidence['trajectories'][key]
        assert len(paths) == evidence['draws'] and group['weights'] == [1]*len(paths)
        legal = []
        for s in SIDES:
            t = history[fixture[s]][-1]
            legal.append({p for p in t['aliases'] if unavailable[t['team']].get(p) != 'Out'})
        assert legal[0].isdisjoint(legal[1])
        allowed = {}
        for period, pool in blocks.items():
            source = set()
            for gid,n,teams,_,_ in pool:
                for flip in (0,1):
                    if period==5 or any(teams[s]['city']==fixture[SIDES[s^flip]] for s in range(2)):
                        source.add((gid,n,flip))
            observed = evidence['support'][key][str(period)]
            assert source=={tuple(r[:3]) for r in observed} and len(source)==len(observed)
            for donor,i,flip,packing in observed:
                teams,boxes,_ = lookup[donor,i]
                for s in range(2):
                    pairs = set()
                    if packing[s]:
                        certificates = separate((events/donor).read_bytes(),data['rows'][donor],i+1,s,teams[s],boxes[s])
                        assert all(tuple(edge) in certificates for edge in packing[s])
                        pairs = {frozenset(edge) for edge in packing[s]}
                    assert len(pairs)==max(0,len(boxes[s])-len(legal[s ^ flip]))
                    allowed[donor,i,flip,s] = pairs
        for row, trace in enumerate(paths):
            count[len(trace)] += 1
            assert len(trace) >= 4
            replay = [dict(scores=[], players={}, race={}) for _ in SIDES]
            totals = [0, 0]
            for n, (donor, i, flip, maps) in enumerate(trace):
                assert (i == n if n < 4 else i >= 4 and totals[0] == totals[1])
                teams, boxes, shots = lookup[donor,i]
                assert flip in (0,1)
                assert n >= 4 or any(teams[s]['city'] == fixture[SIDES[s ^ flip]] for s in range(2))
                for s in range(2):
                    side = s ^ flip
                    target = replay[side]
                    target['scores'].append(teams[s]['scores'][i])
                    assert maps[s].keys() == boxes[s].keys()
                    assert set(maps[s].values()) <= legal[side]
                    shared = {frozenset((p,q)) for p,q in combinations(maps[s],2) if maps[s][p]==maps[s][q]}
                    assert shared==allowed[donor,i,flip,s]
                    for p,q in maps[s].items():
                        target['players'].setdefault(q,Counter()).update(boxes[s][p])
                for s, pts, clock in shots:
                    side = s ^ flip
                    totals[side] += pts
                    for k in (10,20,30):
                        if totals[side] >= k:
                            replay[side]['race'].setdefault(k,(n+1,clock))
                assert totals == [sum(t['scores']) for t in replay]
            assert totals[0] != totals[1]
            for t in replay:
                assert sum(p['PTS'] for p in t['players'].values()) == sum(t['scores'])
                assert all(set(p) <= set(FIELDS) for p in t['players'].values())
                assert t['race'].keys() == {10,20,30}
            for name, column in group['columns'].items():
                assert {True:'1', False:'0', None:'-'}[evaluate(original['operators'][name]['op'],replay)] == column[row]
    print('period replay', count, flush=True)


def trial(command, root, folder, census_path, start):
    store = Store(root)
    study, ev, end, prices = verify(root)
    assert start in {g['start'] for g in ev['graph'].values()}
    census = census_path.read_bytes()
    # Fix the population by schedule, not by outcomes or model scores.
    requests = {k:v for k,v in study['requests'].items() if all(
        ev['graph'][ev['operators'][leg]['group']]['start']>=start for leg,_ in v['legs'])}
    assert requests
    for row in json.loads(census)['rows'].values():
        assert max(row[k]['received'] for k in ('book','actions','calendar')) < start*10**9
    ref = Path('slate2')
    prior, prior_ref = store.read(ref/'registration.json','slate2/registration.json',start)
    learned, posted = store.read(ref/'issued.json','slate2/issued.json',start)
    assert prior['publication'] == posted and prior['parent'] == digest((DIR/'registration.json').read_bytes())
    evidence = read(folder/'evidence.json')
    model = read(folder/'study.json')
    assert evidence['prior'] == prior['inputs']['evidence.json'] == digest((ref/'evidence.json').read_bytes())
    assert evidence['program'] == digest(Path(__file__).with_name('zs_periods.py').read_bytes())
    assert digest(canonical(evidence)) == bytes(model['evidence_sha256']).hex()
    assert model['requests'] == study['requests'] and model['groups'].keys() == study['groups'].keys()
    assert all(v['columns'].keys() == study['groups'][k]['columns'].keys() for k,v in model['groups'].items())
    assert evidence['census']==digest(census)
    if command == 'register':
        assert evidence['rotations']==digest(Path(__file__).with_name('zs_rotations.py').read_bytes())
        audit(model,evidence,ev,census,census_path.parent/'nba-events')
    check(model,folder/'forecast.jsonl')
    issued = {}
    for line in (folder/'forecast.jsonl').open():
        f = json.loads(line)
        key = f['id']
        if key in requests:
            issued[key] = dict(f,independent_midpoint=prices[key]['independent_midpoint'])
    assert issued.keys()==requests.keys()
    baseline = Path('periods1')
    old, oldref = store.read(baseline/'registration.json','periods1/registration.json',start)
    reduced, oldissued = store.read(baseline/'issued.json','periods1/issued.json',start)
    assert old['publication']==oldissued and old['parent']==prior_ref
    spec = dict(parent=prior_ref, comparator=oldref, census=digest(census), queries=digest(canonical(requests)),
                protocol=digest(Path(__file__).read_bytes()), deadline=start,
                inputs={key:digest((folder/key).read_bytes()) for key in ('study.json','evidence.json','forecast.jsonl')},
                estimator=digest(Path('fast').read_bytes()), count=len(issued),
                test='Same three-class target, first completed box and distinct parent weights as slate1; separate singles. Only questions with every game starting at or after deadline. Primary paired Brier vs periods1, secondary vs slate1, slate2 and within-model independence controls. Bound missing outcomes. One slate only; not a cash grade. 2048 paired paths per game from the complete league census, latest historical rosters with pregame Out players removed, no support guarantee.')
    if command == 'register':
        spec['publication'] = store.publish(folder,'issued.json',issued,start)
        print('registered',store.publish(folder,'registration.json',spec,start),spec['publication'],flush=True)
        return
    assert command == 'follow'
    actual, ref_id = store.read(folder/'registration.json',folder.name+'/registration.json',start)
    loaded, spec['publication'] = store.read(folder/'issued.json',folder.name+'/issued.json',start)
    assert loaded == issued and actual == spec
    print('verified', ref_id, spec['publication'], flush=True)
    games = {}; receipts = {}; last = -1
    while not (folder/'STOP').exists():
        for path in sorted((DIR/'finals').glob('*.json.receipt')):
            key = path.name.split('-')[0]
            if key in games:
                continue
            data = checked(path.with_suffix(''), read(path))
            assert data['header']['id'] == key
            if data['header']['competitions'][0]['status']['type']['completed']:
                games[key] = pair(data,ev['graph'][key])
                receipts[key] = digest(path.with_suffix('').read_bytes())
        if last != len(games):
            report = score({'requests':requests},ev,issued,games)
            report['receipts'] = receipts
            for name, comparator in [('uniform',prices),('learned',learned),('periods1',reduced)]:
                report['minus_'+name] = differences(requests,ev,games,comparator,issued)
            (folder/f'grade-{time.time_ns()}.json').write_bytes(canonical(report))
            print('grade',canonical(report).decode(),flush=True)
            last = len(games)
        if last == len(ev['graph']) or time.time() > end + 48*3600+60:
            break
        time.sleep(30)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('audit checks required')
    trial(sys.argv[1],sys.argv[2],Path(sys.argv[3]),Path(sys.argv[4]),int(sys.argv[5]))
