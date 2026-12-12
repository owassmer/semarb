"""Paired period bootstrap over the complete, reconciled league census.
Only a statistical law: injuries and roster priors are not eligibility proofs.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import json
import sys

from zs_game_scenarios import canonical, checked, digest, evaluate

FIELDS = ('PTS', 'REB', 'AST', 'STL', 'BLK', '3PT')
SIDES = ('home', 'away')


def complete(scores):
    a, b = scores
    return (len(a) == len(b) >= 4 and sum(a) != sum(b)
            and all(sum(a[:i]) == sum(b[:i]) for i in range(4, len(a))))


def library(root, census):
    meta = json.loads((root/'manifest.json').read_bytes())
    assert census['history'] == digest((root/'manifest.json').read_bytes())
    for path,sha in census['programs'].items():
        assert digest(Path(__file__).with_name(path).read_bytes()) == sha
    rows = census['rows']
    expected = {g for g,r in meta['games'].items() if r['day'] < meta['target']}
    assert rows.keys() == expected and len({r['league_id'] for r in rows.values()}) == len(expected)
    by_period = defaultdict(list)
    history = defaultdict(list)
    unavailable = defaultdict(dict)
    for game, row in sorted(meta['games'].items(), key=lambda e: e[1]['start']):
        key = f'box-{game}.json'
        doc = checked(root/key, meta['receipts'][key])
        assert doc['header']['id'] == game
        comp, = doc['header']['competitions']
        if row['day'] == meta['target']:
            assert comp['status']['type']['state'] == 'pre'
            for t in doc.get('injuries', []):
                for injury in t['injuries']:
                    unavailable[t['team']['id']][injury['athlete']['id']] = injury['status']
            continue
        pair = rows[game]['teams']
        blocks = rows[game]['periods']
        assert complete([t['scores'] for t in pair]) and len(blocks)==len(pair[0]['scores'])
        for s,team in enumerate(pair):
            assert team['game']==game
            unit, = [t for t in doc['boxscore']['players'] if t['team']['id']==team['team']]
            sheet, = unit['statistics']
            team['aliases'] = {a['athlete']['id']:a['athlete']['displayName'] for a in sheet['athletes']}
            assert set(team['players']) == set(team['minutes']) == set().union(*(set(st[s]) for st,_ in blocks))
            assert team['players'].keys() <= team['aliases'].keys()
            for pid, box in team['players'].items():
                assert set(box)==set(FIELDS)
                assert all(sum(st[s].get(pid,{}).get(f,0) for st,_ in blocks)==box[f] for f in FIELDS)
            history[team['city']].append(team)
        for i,(stats,shots) in enumerate(blocks):
            scores = [(s,p,Q(q)) for s,p,q in shots]
            assert all(s in (0,1) and p in (1,2,3) and -(720 if i<4 else 300)<=q<=0 for s,p,q in scores)
            assert [x[2] for x in scores] == sorted(x[2] for x in scores)
            for s in (0,1):
                assert pair[s]['scores'][i] == sum(r['PTS'] for r in stats[s].values()) == sum(p for a,p,_ in scores if s==a)
            by_period[min(i+1,5)].append((game,i,pair,stats,scores))
    assert all({b[0] for b in by_period[i]}==expected for i in range(1,5))
    print('complete games',len(rows),'donor periods',{i:len(v) for i,v in by_period.items()},flush=True)
    return history, by_period, unavailable


def roster(history, absence, weights, rng):
    # Resample a whole participation and usage profile. Preserve identities
    # when available, reallocate vacated minutes within the latest roster.
    latest = history[-1]
    eligible = sorted(set(latest['aliases']) - {p for p,v in absence.items() if v == 'Out'})
    assert len(eligible) >= 5, (latest['city'], eligible)
    draw, = rng.choices(history, weights)
    order = sorted(draw['players'], key=lambda p: (-(draw['minutes'][p] or -1), p))
    reserve = set(eligible) - set(order)
    usage = {p:sum(w * (t['minutes'].get(p) or 0) for w,t in zip(weights,history,strict=True)) for p in reserve}
    lineup = []
    for p in order:
        if p in eligible:
            lineup.append(p)
        elif reserve:
            names = sorted(reserve)
            sub, = rng.choices(names, [1+usage[k] for k in names])
            lineup.append(sub)
            reserve.remove(sub)
    lineup.extend(sorted(reserve, key=lambda p: (-usage[p], p)))
    assert sorted(lineup) == eligible
    return lineup


def roles(team, players, lineup, pairs):
    # Only certified non-overlapping stints may share a recipient.
    merged = {}
    for a,b in pairs:
        p,q = sorted((a,b), key=lambda k:(k not in lineup,-team['minutes'][k],k))
        merged[q]=p
    order = sorted(team['players'], key=lambda p: (-(team['minutes'][p] or -1), p))
    available = set(lineup)
    result = {}
    for pid in order:
        if pid in players and pid not in merged and pid in available:
            result[pid] = pid
            available.remove(pid)
    for rank, pid in enumerate(order):
        if pid in players and pid not in merged and pid not in result:
            p = min(available, key=lambda k: (abs(lineup.index(k)-rank), lineup.index(k)))
            result[pid] = p
            available.remove(p)
    result.update({q:result[p] for q,p in merged.items()})
    assert len(set(result.values())) == len(players)-len(pairs)
    return result


def sample(rng, lineups, kernels, trace):
    out = [dict(scores=[], players={}, race={}) for _ in SIDES]
    totals = [0, 0]
    assert set(lineups[0]).isdisjoint(lineups[1])
    n = 0
    while n < 4 or totals[0] == totals[1]:
        n += 1
        options = kernels[min(n,5)]
        (game, period, teams, stats, scores), flip, packing = rng.choice(options)
        maps = []
        for s in range(2):
            target = out[s ^ flip]
            mapping = roles(teams[s], stats[s], lineups[s ^ flip], packing[s])
            maps.append(mapping)
            target['scores'].append(0)
            for player, row in stats[s].items():
                target['players'].setdefault(mapping[player], Counter()).update(row)
        trace.append([game, period, flip, maps])
        for donor, pts, time in scores:
            s = donor ^ flip
            target = out[s]
            target['scores'][-1] += pts
            for k in range(totals[s]+1, totals[s]+pts+1):
                if k <= 30:
                    target['race'][k] = (n, time)
            totals[s] += pts
    assert complete([t['scores'] for t in out])
    for s, t in enumerate(out):
        assert sum(r['PTS'] for r in t['players'].values()) == totals[s]
        assert all(r['PTS'] >= 3*r['3PT'] for r in t['players'].values())
        assert len(t['players']) >= 5
        for k in (10,20,30):
            t['race'].setdefault(k, (n+1, 0))
    return out


def compile_panel(history, prior, out, census_path, draws):
    from zs_relevance import weights
    census = census_path.read_bytes()
    from zs_rotations import packing, separate
    source = json.loads(census)
    teams, lib, injuries = library(history, source)
    events = census_path.parent/'nba-events'
    ref = json.loads((prior/'evidence.json').read_bytes())
    assert ref['history'] == digest((history/'manifest.json').read_bytes())
    model = json.loads((prior/'study.json').read_bytes())
    assert bytes(model['evidence_sha256']).hex() == digest(canonical(ref))
    program = digest(Path(__file__).read_bytes())
    manifest = dict(program=program, prior=digest(canonical(ref)), draws=draws,
                    census=digest(census), injuries=injuries, trajectories={}, support={},
                    rotations=digest(Path(__file__).with_name('zs_rotations.py').read_bytes()))
    for game, g in ref['graph'].items():
        cities = [g[s] for s in SIDES]
        history_pair = [teams[city] for city in cities]
        usage = [weights(len(h),ref['relevance']['weights']) for h in history_pair]
        assert all([t['game'] for t in h] == ref['relevance']['ordering'][city]
                   for h,city in zip(history_pair,cities,strict=True))
        pools = []
        for h in history_pair:
            absent = injuries[h[-1]['team']]
            pools.append(set(h[-1]['aliases']) - {p for p,v in absent.items() if v=='Out'})
        assert pools[0].isdisjoint(pools[1])
        kernels = {}
        manifest['support'][game] = {}
        for period, blocks in lib.items():
            # Overtime is pooled. Regulation transitions are drawn from
            # games involving either team; reverse venue when necessary.
            kernels[period] = []
            for b in blocks:
                for flip in range(2):
                    if period != 5 and not any(b[2][s]['city'] == cities[s ^ flip] for s in range(2)):
                        continue
                    allocation = [[],[]]
                    for s in range(2):
                        capacity = len(pools[s ^ flip])
                        if len(b[3][s])>capacity:
                            legal = separate((events/b[0]).read_bytes(),source['rows'][b[0]],b[1]+1,s,b[2][s],b[3][s])
                            if not legal:raise ValueError((game,b[0],b[1],flip,s,capacity))
                            allocation[s] = packing(legal,b[3][s],b[2][s]['minutes'],capacity)
                    kernels[period].append((b,flip,allocation))
            support = [(b[0],b[1],flip,alloc) for b,flip,alloc in kernels[period]]
            manifest['support'][game][period] = support
            assert support and len({v[:3] for v in support})==len(support)
        assert any(sum(p for s,p,_ in b[4] if s==0) != sum(p for s,p,_ in b[4] if s==1) for b,_,_ in kernels[5])
        traces = []; paths = []
        for index in range(draws):
            rng = Random(digest(canonical([ref['history'],game,index])))
            lineups = [roster(h, injuries[h[-1]['team']], w, rng) for h,w in zip(history_pair,usage,strict=True)]
            trace = []
            paths.append(sample(rng, lineups, kernels, trace))
            traces.append(trace)
        manifest['trajectories'][game] = traces
        group = model['groups'][game]
        group['weights'] = [1]*draws
        for key in group['columns']:
            op = ref['operators'][key]
            assert op['group'] == game
            group['columns'][key] = ''.join({True:'1',False:'0',None:'-'}[evaluate(op['op'],p)] for p in paths)
        print(game, 'periods', Counter(map(len,traces)), 'eligible', list(map(len,pools)), flush=True)
    out.mkdir()
    (out/'evidence.json').write_bytes(canonical(manifest))
    model['evidence_sha256'] = list(bytes.fromhex(digest(canonical(manifest))))
    (out/'study.json').write_bytes(canonical(model))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('audit checks required')
    compile_panel(*map(Path,sys.argv[1:5]), int(sys.argv[5]))
