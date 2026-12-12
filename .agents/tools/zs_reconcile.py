"""Build the official paired period library. No game-level selection on agreement.
All inputs are original, hash-bound responses. The sampler consumes the resulting
census only after every game has passed; no fabricated stat allocation.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path
import json
import subprocess
import sys

from zs_game_scenarios import checked, norm, observe, canonical, digest
from zs_gamebooks import fixture
from zs_league import ORDER, read_pages, timed_increments
from zs_league_events import validate, resolve

STATS = dict(PTS='points',REB='reboundsTotal',AST='assists',STL='steals',BLK='blocks',**{'3PT':'threePointersMade'})


def seconds(value, *, accumulated=False):
    if value.startswith('PT') and value.endswith('S'):
        minutes,remaining = value[2:-1].split('M')
    else:
        minutes,remaining = value.split(':')
    assert minutes.isdecimal() and remaining.replace('.', '', 1).isdecimal()
    # The league displays rounded elapsed minutes without carrying 60
    # seconds (e.g. 32:60). A live period clock must stay normalized.
    assert Q(remaining)<60 or (accumulated and Q(remaining)==60)
    return int(minutes)*60 + Q(remaining)


def substitution(text):
    assert text.startswith('SUB: ')
    incoming,outgoing = text[5:].split(' FOR ')
    assert incoming and outgoing
    return incoming,outgoing


def name_key(name):
    return norm(name).removesuffix('jr')


def lines(game, actions):
    """Official event stream, independent of the printed period tables."""
    rows = {i: [{},{}] for i in range(1,game['period']+1)}
    plays = defaultdict(list)
    sides = {}; names = [{},{}]; jerseys = {}
    for s,role in enumerate(ORDER):
        team = game[role+'Team']
        for player in game[role+'TeamPlayers']:
            jerseys[player['personId']] = player['jerseyNum']
        for v in team['players']:
            if v['statistics']['minutes']:
                p = v['personId']
                sides[p] = s
                names[s][p] = norm(v['familyName'])
    totals = [0,0]
    for a in actions:
        n = a['period']; p = a['personId']; text = a['description']
        if p not in sides:
            continue
        s = sides[p]
        box = rows[n][s]
        kind = a['actionType']
        box.setdefault(p,Counter())
        if kind=='Substitution':
            incoming,_ = substitution(text)
            q, = [pid for pid,name in names[s].items() if name==norm(incoming)]
            box.setdefault(q,Counter())
        if kind == 'Made Shot' or (kind == 'Free Throw' and a['scoreHome']):
            value = a['shotValue'] if kind == 'Made Shot' else 1
            row = box.setdefault(p,Counter());row['PTS'] += value;row['3PT'] += int(value==3)
            totals[s] += value
            assert totals == [int(a['scoreHome']),int(a['scoreAway'])]
            plays[n].append((*totals,seconds(a['clock'])))
            if ' AST)' in text:
                credit = text.split(' AST)')[0].rsplit('(',1)[1]
                assist,number = credit.rsplit(' ',1)
                assert number.isdecimal()
                q, = [pid for pid,name in names[s].items() if name==norm(assist)]
                assert p!=q
                box.setdefault(q,Counter())['AST'] += 1
        elif kind=='Rebound':
            box.setdefault(p,Counter())['REB'] += 1
        elif ' STEAL (' in text or ' BLOCK (' in text:
            box.setdefault(p,Counter())['STL' if ' STEAL (' in text else 'BLK'] += 1
    tables = defaultdict(lambda: [{},{}]);headers = {}
    for s,role in enumerate(ORDER):
        team = game[role+'Team']
        for n in range(game['period']+1):
            headers[n,s] = team['teamCity']+' '+team['teamName']
        for v in team['players']:
            p = v['personId']
            if p not in sides:continue
            j = jerseys[p];name = v['firstName']+' '+v['familyName']
            tables[0][s][j] = (name,{k:v['statistics'][f] for k,f in STATS.items()})
            for n, pair in rows.items():
                if p in pair[s]:
                    tables[n][s][j] = (name, {k:pair[s][p][k] for k in STATS})
    return tables, plays, headers


def identity(names, aliases):
    matches = [p for p,v in aliases.items() if name_key(v) in {name_key(k) for k in names}]
    assert len(matches)==1, ('identity',names,list(aliases.values()))
    return matches[0]


def reconcile(doc, game, actions, text):
    comp, = doc['header']['competitions']
    original = {t['team']:t for t in observe(doc)}
    side = {t['homeAway']:t for t in comp['competitors']}
    pair = [original[side[x]['id']] for x in ORDER]
    scores = [t['scores'] for t in pair]
    count = len(scores[0])
    assert count==len(scores[1])==max(a['period'] for a in actions) and count>=4 and sum(scores[0])!=sum(scores[1])
    assert all(sum(scores[0][:i])==sum(scores[1][:i]) for i in range(4,count))
    empty = text.split()==['%BOX_SCORE_HTML%', '%PLAY_BY_PLAY_HTML%']
    table, raw, headers = lines(game,actions) if empty else read_pages(text)
    assert set(table)==set(range(count+1)),('tables',table.keys())
    points = list(timed_increments(raw,scores))
    report = dict(source='league_actions' if empty else 'league_tables',provider_changes=[],league_changes=[])
    if game['period'] != count:
        report['period_conflict'] = [game['period'],count]
    stats = [[{},{}] for _ in range(count)]
    for s,role in enumerate(ORDER):
        t = pair[s]; league = game[role+'Team']
        assert norm(headers[0,s])==norm(side[role]['team']['displayName']),headers[0,s]
        roster = {p['personId']:p for p in game[role+'TeamPlayers']}
        people = {}; jerseys = {}
        for v in league['players']:
            entered = v['played']=='1' if 'played' in v else bool(v['statistics']['minutes'])
            if not entered:continue
            official = roster[v['personId']]
            pid = identity([v['firstName']+' '+v['familyName'],official['name']],t['aliases'])
            assert pid not in people
            people[pid]=v
            jerseys[pid]=official['jerseyNum']
        full = {}; minutes = {}
        for j,(name,row) in table[0][s].items():
            # A short given name on a printed jersey is valid only with
            # same team, same number, unique surname and given-name prefix.
            names = name.split()
            matches = [pid for pid in people if name_key(t['aliases'][pid])==name_key(name)
                       or (jerseys[pid]==j and len(names)>1
                           and norm(people[pid]['familyName'])==norm(' '.join(names[1:]))
                           and norm(people[pid]['firstName']).startswith(norm(names[0])))]
            pid, = matches
            assert pid not in full, ('league participant',name)
            full[pid] = row
            player = people[pid]
            duration = player['statistics']['minutes']
            played = seconds(duration, accumulated=True)
            assert played.denominator==1
            minutes[pid]=int(played)
            current = {k:player['statistics'][f] for k,f in STATS.items()}
            assert row==current, ('conflicting league totals',name,row,current)
            total = Counter()
            for n in range(1,count+1):
                if j not in table[n][s]:
                    # An outgoing substitution is a participation witness
                    # even for a zero-second stint between dead balls. In
                    # the historical feed personId denotes the player out.
                    if any(a['period']==n and a['actionType']=='Substitution'
                           and a['personId']==player['personId'] for a in actions):
                        stats[n-1][s][pid] = {k:0 for k in STATS}
                        total.update(stats[n-1][s][pid])
                        report.setdefault('substitution_witness',[]).append([pid,n])
                    continue
                title,part = table[n][s][j]
                assert name_key(title)==name_key(name)
                stats[n-1][s][pid] = part
                total.update(part)
            assert total==row,('period sum',name,total,row)
        assert set(full)==set(people),('league roster',set(people)-set(full))
        for n in range(1,count+1):
            assert table[n][s].keys() <= table[0][s].keys()
            assert sum(x['PTS'] for x in stats[n-1][s].values())==scores[s][n-1]
        for pid in sorted(t['players'].keys()|full.keys()):
            if t['players'].get(pid)!=full.get(pid):
                report['provider_changes'].append([pid,t['aliases'][pid],t['players'].get(pid),full.get(pid)])
        t.update(players=full,minutes=minutes)
        for key in ('aliases','race'):del t[key]
    return dict(teams=pair, periods=[[pair_stats,[[s,v,str(q)] for s,v,q in shots]] for pair_stats,shots in zip(stats,points,strict=True)],audit=report)


def native(path):
    ref = json.loads(Path(str(path)+'.receipt').read_bytes());data=path.read_bytes()
    assert ref['sha256']==digest(data) and len(data)==ref['bytes'] and ref['sent']<=ref['received']
    return data,ref


def build(history, books, events, dest):
    meta = json.loads((history/'manifest.json').read_bytes())
    files = json.loads((books/'manifest.json').read_bytes())
    assert files.keys()=={k for k,r in meta['games'].items() if r['day']<meta['target']}
    event_manifest = json.loads((events/'manifest.json').read_bytes())
    assert event_manifest.keys()==files.keys()
    rows = {}; failed = {}; seen=set()
    for k,ref in files.items():
        try:
            pdf = (books/(k+'.pdf')).read_bytes()
            assert digest(pdf)==ref['sha256'] and len(pdf)==ref['bytes'] and ref['url']==fixture(history,meta,k)
            row = meta['games'][k]; day=row['day'];code=ref['url'].split('_')[-2]
            key=f'box-{k}.json';doc=checked(history/key,meta['receipts'][key])
            calendar,cal_ref = native(events/day)
            assert cal_ref['url']=='https://www.nba.com/games?date='+day
            page,source = native(events/k)
            assert event_manifest[k]==source['sha256'] and source['url']==resolve(code,calendar)
            game, actions = validate(page,source['url'],day,code,dict(row,competitions=doc['header']['competitions']))
            assert game['gameId'] not in seen
            seen.add(game['gameId'])
            text = subprocess.check_output(['pdftotext','-layout','-','-'],input=pdf).decode()
            item = reconcile(doc, game, actions, text)
            item.update(league_id=game['gameId'],book=ref,actions=source,calendar=cal_ref)
            rows[k]=item
        except Exception as error:
            import traceback
            failed[k]=[traceback.extract_tb(error.__traceback__)[-1].lineno,repr(error)]
            print(k,*failed[k],flush=True)
    print('reconciled',len(rows),'failed',len(failed),'counts',Counter(r['audit']['source'] for r in rows.values()),flush=True)
    if failed:raise ValueError('incomplete census')
    evidence=dict(history=digest((history/'manifest.json').read_bytes()),rows=rows,
                  programs={p:digest(Path(__file__).with_name(p).read_bytes()) for p in ('zs_reconcile.py','zs_gamebooks.py','zs_league.py','zs_league_events.py','zs_game_scenarios.py')})
    with dest.open('xb') as out:out.write(canonical(evidence))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('audit checks required')
    build(*map(Path,sys.argv[1:]))
