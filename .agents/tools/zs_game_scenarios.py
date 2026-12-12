"""Compile a dated sports measurement panel. The target is statistics,
NOT the exchange payment on protection, cancellation or other exceptions.
Forecast units are whole prior team box scores. No prop price as a feature.

python3 zs_game_scenarios.py HISTORY MENU NEW_DIRECTORY
"""
from collections import defaultdict,Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import datetime as dt
import itertools
import json
import sys
import unicodedata


def digest(data):return sha256(data).hexdigest()
def canonical(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
def stamp(t):return int(dt.datetime.fromisoformat(t).timestamp())

def norm(text):
    return ''.join(c for c in unicodedata.normalize('NFD',text.casefold()) if c.isalnum())


def checked(path,meta):
    raw=path.read_bytes()
    assert digest(raw)==meta['sha256'] and len(raw)==meta['bytes'] and meta['sent']<=meta['received']
    return json.loads(raw)


def clock(play):
    period=play['period']['number'];value=play['clock']['displayValue']
    if ':' in value:
        minute,second=value.split(':');left=60*int(minute)+Q(second)
    else:left=Q(value)
    assert 0<=left<=720
    return period, -left


def observe(box):
    h=box['header'];comp,=h['competitions'];assert comp['status']['type']['completed']
    teams={a['id']:a for a in comp['competitors']};assert len(teams)==2
    for unit in box['boxscore']['players']:
        team=unit['team'];k=team['id'];d=teams.pop(k)
        scores=[int(s['displayValue']) for s in d['linescores']]
        assert len(scores)>=4 and sum(scores)==int(d['score'])
        # First crossing of each score on this *one* trajectory. Compare
        # period and game clock, not unrelated feed or wall timestamps.
        race={};column=d['homeAway']+'Score';last=0
        for play in box['plays']:
            current=play[column]
            if current>last:
                for i in range(last+1,current+1):race[i]=clock(play)
                last=current
        assert 10 in race and 20 in race and 30 in race
        players={};aliases={};sheet,=unit['statistics']
        for p in sheet['athletes']:
            who=p['athlete'];pid=who['id'];assert pid not in aliases
            aliases[pid]=who['displayName']
            if p['didNotPlay']:
                assert not p['stats'];continue
            fields=dict(zip(sheet['names'],p['stats'],strict=True))
            row={key:int(fields[key]) for key in ('PTS','REB','AST','BLK','STL')}
            row['3PT']=int(fields['3PT'].partition('-')[0]);players[pid]=row
        assert players
        yield dict(game=h['id'],team=k,city=team['location'],scores=scores,players=players,aliases=aliases,race=race)
    assert not teams


def historical(root):
    manifest=json.loads((root/'manifest.json').read_bytes())
    team=defaultdict(list);targets={};names=defaultdict(set)
    for k,row in manifest['games'].items():
        name=f'box-{k}.json';doc=checked(root/name,manifest['receipts'][name])
        assert doc['header']['id']==k
        actual,=doc['header']['competitions'];assert stamp(actual['date'])==stamp(row['start'])
        if row['day']==manifest['target']:
            assert actual['status']['type']['state']=='pre'
            sides={d['homeAway']:d['team']['location'] for d in actual['competitors']}
            key=stamp(actual['date']),sides['home'],sides['away'];assert key not in targets
            targets[key]=k
        else:
            assert row['day']<manifest['target'] and row['state']=='post'
            for a in observe(doc):
                team[a['city']].append(a)
                for pid,s in a['aliases'].items():names[(a['city'],norm(s))].add(pid)
    for history in team.values():history.sort(key=lambda x:x['game'])
    return team,targets,names,manifest


# Measurement dictionary for this study. A player and a published measure
# name select an operator on a stat line. Protected contracts keep distinct
# claim IDs even where their ordinary statistical target is identical.
STATS={'points':['PTS'],'rebounds':['REB'],'assists':['AST'],'steals':['STL'],'blocks':['BLK'],
       'made three-pointers':['3PT'],'combined points, rebounds, and assists':['PTS','REB','AST'],
       'combined steals and blocks':['STL','BLK']}
PERIODS={'1st quarter':1,'1st half':2,'full game':0}


def predicate(m,home,away,targets,names):
    text=m['rules_primary']; title=m['title']; custom=m.get('custom_strike') or {}
    assert home+' vs '+away+' Pro Basketball game' not in text or home==away, text
    event=away+' vs '+home+' Pro Basketball game originally scheduled for '
    assert event in text and text.endswith(', then the market resolves to Yes.'),text
    statement=text.split(event)[0];assert statement.startswith('If ')
    t=custom.get('basketball_team');athlete=custom.get('basketball_player');strike=m.get('floor_strike')
    if statement=='If neither team wins the 1st half of the ':
        assert title=='Tie in the 1st half' and m['strike_type']=='structured'
        return dict(kind='tie',period=2)
    side=None
    if t:
        tm=targets[t][0];assert tm['type']=='basketball_team'
        city=tm['details']['market'];side=[home,away].index(city)
    if athlete:
        pl=targets[athlete][0]
        assert pl['type']=='basketball_player' and pl['details']['team_id']==t
        who=pl['name']; assert title.split(': ')[0]==who and statement.startswith('If '+who+' records ')
        pid,=names[city,norm(who)];assert m['strike_type']=='greater'
        desc=statement[len('If '+who+' records '):];desc,tail=desc.split(' in the ');assert not tail
        if desc in ('a double double','a triple double'):
            return dict(kind='double',side=side,player=pid,n=2 if desc=='a double double' else 3)
        count,key=desc.split('+ ');assert int(count)-.5==strike
        return dict(kind='sum',side=side,player=pid,fields=STATS[key],n=int(count))
    if 'Points' in custom:
        n=int(custom['Points']);assert statement==f'If {city} is the first to score {n} points in the '
        return dict(kind='race',side=side,n=n)
    if m['strike_type']=='structured':
        p={'If '+city+' wins the ':0,'If '+city+' wins the 1st half of the ':2,'If '+city+' wins the 1st quarter of the ':1}[statement]
        return dict(kind='margin',side=side,period=p,n=0)
    assert m['strike_type']=='greater'
    if side is None:op=f'If over {strike} total points are scored in the ';kind='total'
    elif statement.startswith('If '+city+' scores '):op=f'If {city} scores more than {strike} points in the ';kind='team'
    else:op=f'If {city} wins by more than {strike} points in the ';kind='margin'
    assert statement.startswith(op),(title,statement,op)
    period={'':0,'1st half of the ':2,'1st quarter of the ':1}[statement[len(op):]]
    return dict(kind=kind,side=side,period=period,n=strike)


def evaluate(op,pair):
    kind=op['kind']
    if kind=='tie':return sum(pair[0]['scores'][:op['period']])==sum(pair[1]['scores'][:op['period']])
    if kind=='total':return sum(sum(s['scores'][:op['period'] or None]) for s in pair)>op['n']
    x=pair[op['side']];other=pair[1-op['side']]
    if kind in ('sum','double'):
        y=x['players'].get(op['player'])
        if y is None:return None
        if kind=='sum':return sum(y[k] for k in op['fields'])>=op['n']
        return sum(y[k]>=10 for k in ('PTS','REB','AST','STL','BLK'))>=op['n']
    if kind=='race':
        a,b=x['race'][op['n']],other['race'][op['n']]
        if a==b:return None
        return a<b
    p=op['period'] or None
    if kind=='margin':return sum(x['scores'][:p])-sum(other['scores'][:p])>op['n']
    if kind=='team':return sum(x['scores'][:p])>op['n']
    raise ValueError(kind)


def compile_study(history,root,out):
    teams,schedule,names,h=historical(history)
    games,targets,parents,children=[json.loads((root/(n+'.json')).read_bytes()) for n in ('games','targets','parents','children')]
    graph={};event={};pairs={};columns=defaultdict(dict);operators={};refs={};clocks=[];bindings={}
    for key,(m,digest_now,prior) in games.items():
        home,away=[targets[m['details'][s+'_team_id']][0]['details']['market'] for s in ('home','away')]
        start=stamp(m['start_date']);id_=schedule[start,home,away];assert id_ not in graph
        graph[id_]=dict(issuer=key,home=home,away=away,start=start,current=digest_now,prior=prior)
        for k in set(m['primary_event_tickers']+m['related_event_tickers']):
            assert k not in event;event[k]=id_
        # Empirical product of team histories conditional on the same game
        # length and a decisive final. A team row carries the entire box,
        # including which players took the court and every period's score.
        pairs[id_]=[(a,b) for a,b in itertools.product(teams[home],teams[away])
                    if len(a['scores'])==len(b['scores']) and sum(a['scores'])!=sum(b['scores'])]
        assert pairs[id_]
    assert set(graph)==set(schedule.values())
    for path in sorted((root/'declarations').glob('labels-*.json')):
        r=json.loads(Path(str(path)+'.receipt').read_bytes());refs[path.name]=r['sha256'];clocks.append(r['received']);doc=checked(path,r)
        for m in doc['markets']:
            key=m['ticker'];assert key not in bindings and m['status']=='active' and not m['result']
            group=event[m['event_ticker']];g=graph[group];op=predicate(m,g['home'],g['away'],targets,names)
            bindings[key]=[group,m['event_ticker']];operators[key]=dict(op=op,group=group,terms=digest(canonical([m['rules_primary'],m['rules_secondary']])))
            columns[group][key]=''.join({True:'1',False:'0',None:'-'}[evaluate(op,p)] for p in pairs[group])
    assert sorted(bindings)==children
    assert max(clocks+[r['received'] for r in h['receipts'].values()])<min(g['start'] for g in graph.values())*10**9
    requests={};deterministic={};unavailable=Counter()
    for name,basket in parents.items():
        legs,misses=basket['definition']; selected=[]
        for ev,ticker,side,value in legs:
            assert value is None and type(side) is bool and bindings[ticker][1]==ev
            selected.append([ticker,side])
        assert len({l[0] for l in selected})==len(legs) and 0<=misses<len(legs)
        requests[name]=dict(legs=selected,misses=misses)
    for name in children:
        assert name not in requests;requests[name]=dict(legs=[[name,True]],misses=0)
    evidence=dict(history=digest((history/'manifest.json').read_bytes()),graph=graph,operators=operators,
                  assignments={k:[[a['game'],b['game']] for a,b in pairs[k]] for k in pairs},
                  declarations=refs,inputs={f.stem:digest(f.read_bytes()) for f in sorted(root.glob('*.json'))},
                  compiler=digest(Path(__file__).read_bytes()))
    plan=dict(groups={k:dict(weights=[1]*len(pairs[k]),columns=v) for k,v in columns.items()},
              evidence_sha256=list(sha256(canonical(evidence)).digest()),requests=requests)
    print('games',len(graph),'operators',len(operators),'parents',len(parents),'requests',sum(r['requests'] for r in parents.values()),'panels',{k:len(v) for k,v in pairs.items()})
    print('classes',Counter(d['op']['kind'] for d in operators.values()))
    out.mkdir();(out/'evidence.json').write_bytes(canonical(evidence));(out/'study.json').write_bytes(canonical(plan))
    print('study',digest((out/'study.json').read_bytes()),'evidence',digest(canonical(evidence)))


if __name__=='__main__':compile_study(*map(Path,sys.argv[1:]))
