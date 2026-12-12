"""Certify disjoint donor stints before sharing a target lineup slot.
No same-clock merge, no name-only match across teams, no reuse of an
ambiguous incoming stint. Work is per distinct period, not per scenario.
"""
from collections import defaultdict
from itertools import combinations

from zs_game_scenarios import norm, digest
from zs_league_events import document
from zs_reconcile import name_key, identity, seconds, substitution


def separate(page, ref, period, side, team, players):
    assert digest(page)==ref['actions']['sha256']
    data=document(page)
    game=data['game']
    assert game['gameId']==ref['league_id']
    label=('home','away')[side]
    roster=game[label+'TeamPlayers']
    nba=game[label+'Team']
    by_id={p['personId']:p for p in roster}
    lookup={}
    names=defaultdict(set)
    for p in nba['players']:
        code=p['personId']
        if code not in by_id:continue
        if not (p['played']=='1' if 'played' in p else bool(p['statistics']['minutes'])):continue
        pid=identity([by_id[code]['name'],p['firstName']+' '+p['familyName']],team['aliases'])
        lookup[code]=pid
        # Some printed rosters put family name first (e.g. Yang Hansen,
        # nameI Y. Hansen, familyName Yang). Bind both spellings by league ID.
        short = by_id[code]['nameI']
        for name in [p['familyName'],by_id[code]['familyName'],short,short.partition('. ')[2],by_id[code]['name']]:
            names[name_key(name)].add(pid)
    assert set(lookup.values())==set(team['players'])
    subs=defaultdict(list)
    uncertain=set()
    for a in data['playByPlay']['actions']:
        if a['period']!=period or a['teamId']!=nba['teamId'] or a['actionType'].lower()!='substitution':continue
        when=-seconds(a['clock'])
        if a['actionType']=='Substitution':
            out=lookup[a['personId']]
            incoming, outgoing = substitution(a['description'])
            assert norm(outgoing)==norm(a['playerName']) or out in names[name_key(outgoing)],a['description']
            subs[out].append((when,'out'))
            candidates=names[name_key(incoming)]
            if len(candidates)!=1:
                # An ambiguous spelling cannot prove non-overlap.
                uncertain.update(candidates or players.keys())
                continue
            selected,=candidates
            subs[selected].append((when,'in'))
        else:
            assert a['subType'] in ('in','out')
            subs[lookup[a['personId']]].append((when,a['subType']))
    starts={};ends={}
    for p, changes in subs.items():
        if p in uncertain or p not in players:continue
        if any(t>u or a==b for (t,a),(u,b) in zip(changes,changes[1:])):continue
        if changes[0][1]=='in':starts[p]=changes[0][0]
        if changes[-1][1]=='out':ends[p]=changes[-1][0]
    return [(p,q) for p,t in ends.items() for q,u in starts.items() if t<u]


def packing(pairs, players, minutes, capacity):
    """Small matching on legal pairs. Minimize reassigned participation."""
    excess=len(players)-capacity
    if excess<=0:return []
    choices=(v for v in combinations(pairs,excess) if len({p for edge in v for p in edge})==2*excess)
    return list(min(choices,key=lambda v:(sum(min(minutes[p],minutes[q]) for p,q in v),v)))
