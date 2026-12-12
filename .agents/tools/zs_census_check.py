"""Raw controls for the dated 12 December trial, not production constants.
python3 zs_census_check.py CENSUS.json TRIAL_DIRECTORY
"""
from collections import Counter
from pathlib import Path
import json
import sys

from zs_game_scenarios import digest
from zs_league_events import document
from zs_periods import complete, library


def read(path):
    return json.loads(path.read_bytes())


def refused(f):
    try:
        f()
    except AssertionError:
        return
    raise ValueError('accepted corrupted training panel')


def check(census_path, trial):
    raw = census_path.read_bytes()
    training = json.loads(raw)
    rows = training['rows']
    history = Path('sport-history')
    ev = read(trial/'evidence.json')
    assert digest(raw)==ev['census']
    old = read(Path('periods1/evidence.json'))['excluded']
    assert len(old)==146 and old.keys() <= rows.keys()
    stats = Counter()
    for key, r in rows.items():
        page = Path('nba-events')/key
        assert digest(page.read_bytes())==r['actions']['sha256']
        game = document(page.read_bytes())['game']
        assert game['gameId']==r['league_id']
        stats['games']+=1
        stats['periods']+=len(r['periods'])
        stats['provider_differences']+=len(r['audit']['provider_changes'])
        for s,role in enumerate(('home','away')):
            side = game[role+'Team']
            # Independent of scorer row parsing and names: NBA's full team
            # totals versus the sum of transported individual stat fields.
            totals = Counter()
            for n,(pair,shots) in enumerate(r['periods']):
                stats['scores'] += len(shots) if s==0 else 0
                points = sum(v for team,v,_ in shots if team==s)
                assert points==side['periods'][n]['score']
                for player in pair[s].values():totals.update(player)
            for field,stat in [('PTS','points'),('3PT','threePointersMade'),('AST','assists'),
                               ('BLK','blocks'),('STL','steals'),('REB','reboundsTotal')]:
                summary = side['statistics']
                if field=='REB':
                    # The league's live representation separately counts team
                    # dead-ball rebounds; the archival one reports player sums.
                    assert totals[field]==summary['reboundsOffensive']+summary['reboundsDefensive']
                    if 'reboundsPersonal' in summary:
                        assert totals[field]==summary['reboundsPersonal']
                        assert summary[stat]==totals[field]+summary['reboundsTeam']
                        continue
                assert totals[field]==summary[stat],(key,s,field,totals[field],summary[stat])
            stats['players']+=len(r['teams'][s]['players'])
    assert stats['games']==356 and stats['periods']==1440
    # Independent official source recovered the basket missing in provider PBP.
    game = rows['401910021']
    assert [0,2,'-619'] in game['periods'][0][1]
    assert sum(game['teams'][0]['scores'])==99
    assert read(history/'box-401910021.json')['plays'][-1]['homeScore']==97
    assert rows['401909928']['audit']['source']=='league_actions'
    assert rows['401909860']['audit']['period_conflict']==[5,4]
    assert rows['401910058']['audit']['substitution_witness']
    assert not complete([[22,25,20,21,2],[20,25,20,21,5]])
    assert not complete([[22,25,20,21,2,3],[22,25,20,21,5,6]])
    assert complete([[22,25,20,21,2,3],[22,25,20,21,2,6]])
    # Validate that the actual generator refuses missing games, score and
    # player-credit mutations, not just that the good path produced a file.
    key='401909088'
    one=rows.pop(key)
    refused(lambda:library(history,training))
    rows[key]=one
    shots=one['periods'][0][1]
    shots[0][1]+=1
    refused(lambda:library(history,training))
    shots[0][1]-=1
    p=next(iter(one['periods'][0][0][0].values()))
    p['REB']+=1
    refused(lambda:library(history,training))
    p['REB']-=1
    # Program and data provenance checks precede all sampling.
    library(history,training)
    used = set();eligible = set()
    for gid,paths in ev['trajectories'].items():
        for support in ev['support'][gid].values():
            for game,n,flip,packing in support:
                eligible.add((game,n))
                stats['packed_sides']+=sum(bool(pairs) for pairs in packing)
        for path in paths:
            stats['paths']+=1
            stats['overtime']+=int(len(path)>4)
            for game,n,flip,maps in path:
                used.add((game,n))
                stats['from_recovered_games']+=int(game in old)
    assert used==eligible
    print(dict(stats), 'distinct source periods used',len(used),'of',len(eligible),
          'distinct games',len({g for g,_ in used}),'recovered games used',len({g for g,_ in used}&old.keys()))
    a=read(Path('periods1/issued.json'))
    b={v['id']:v for v in map(json.loads,(trial/'forecast.jsonl').read_bytes().splitlines())}
    assert a.keys()==b.keys()
    shifts=sorted(abs(x['joint'][2]-b[k]['joint'][2]) for k,x in a.items())
    print('same questions',len(shifts),'changed success',sum(x>0 for x in shifts),
          'mean absolute',sum(shifts)/len(shifts),'p95',shifts[95*len(shifts)//100],'max',shifts[-1])


if __name__=='__main__':
    if not __debug__:raise RuntimeError('audit checks required')
    check(*map(Path,sys.argv[1:]))
