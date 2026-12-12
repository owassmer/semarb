"""Freeze the sports measurement experiment before any scheduled event.
A physical-event forecast, never a market, fill, or wager instruction.
Only public market and game identities and model outputs are published.

Run from the public study workspace:
  python3 ../zs_game_protocol.py register PREFIX
  python3 ../zs_game_protocol.py follow PREFIX
  python3 ../zs_game_protocol.py check PREFIX
"""
from collections import Counter,defaultdict
import datetime as dt
import json
import math
from pathlib import Path
import statistics
import subprocess
import sys
import time

from zs_game_check import audit
from zs_game_history import BASE
from zs_game_scenarios import canonical,checked,digest,evaluate,observe
from zs_intervention_sources import get
from zs_incremental_value import Store

DIR=Path('slate1')
MENU=Path('current-games')
HISTORY=Path('sport-history')


def read(path):return json.loads(path.read_bytes())


def inputs():
    study=read(DIR/'study.json');ev=read(DIR/'evidence.json')
    assert bytes(study['evidence_sha256']).hex()==digest(canonical(ev))
    assert ev['history']==digest((HISTORY/'manifest.json').read_bytes())
    assert ev['compiler']==digest(Path(__file__).with_name('zs_game_scenarios.py').read_bytes())
    start=min(g['start'] for g in ev['graph'].values());end=max(g['start'] for g in ev['graph'].values())
    return study,ev,start,end


def proof(ev):
    parents=read(MENU/'parents.json');assert digest(canonical(parents))==ev['inputs']['parents']
    idx=read(HISTORY/'manifest.json'); latest=max(x['received'] for x in idx['receipts'].values())
    for key,record in idx['receipts'].items():checked(HISTORY/key,record)
    shots={}; seen=set()
    for key,sha in ev['declarations'].items():
        path=MENU/'declarations'/key
        rec=read(Path(str(path)+'.receipt')); assert sha==rec['sha256'];latest=max(latest,rec['received'])
        doc=checked(path,rec);assert not doc.get('cursor')
        for m in doc['markets']:
            name=m['ticker'];assert name not in seen and m['status']=='active' and not m.get('result');seen.add(name)
            bid,ask=map(float,[m['yes_bid_dollars'],m['yes_ask_dollars']])
            if 0<bid<ask<1:shots[name]=(bid+ask)/2
    assert seen==ev['operators'].keys()
    return latest,parents,shots


def nominal_product(legs,misses,quotes):
    if not all(k in quotes for k,_ in legs):return None
    poly=[1.]+[0.]*misses
    for k,yes in legs:
        p=quotes[k] if yes else 1-quotes[k]
        poly=[p*a+(1-p)*b for a,b in zip(poly,[0.]+poly[:-1])]
    return sum(poly)


def register(prefix):
    study,ev,start,end=inputs();latest,parents,quotes=proof(ev)
    assert latest<time.time_ns()<start*10**9
    audit(DIR)
    lines=(DIR/'forecast.jsonl').read_bytes();rows=[json.loads(x) for x in lines.splitlines()]
    assert {r['id'] for r in rows}==set(parents)|ev['operators'].keys() and len(rows)==len(study['requests'])
    public={}
    for r in rows:
        k=r['id'];q=study['requests'][k]
        public[k]=dict(r,independent_midpoint=nominal_product(q['legs'],q['misses'],quotes))
    # Keep the exact historical box-score bytes on the research worker;
    # record hashes and assignment commitments, not third-party archives.
    manifest=dict(schema=1,deadline=start,last_start=end,latest_input_ns=latest,
        game_ids=ev['graph'],parents=len(parents),claims=len(ev['operators']),
        estimator=digest(Path('panel-issuer').read_bytes()),protocol=digest(Path(__file__).read_bytes()),
        inputs={p.name:digest(p.read_bytes()) for p in [DIR/'evidence.json',DIR/'study.json',DIR/'forecast.jsonl',MENU/'parents.json',HISTORY/'manifest.json']},
        target='First provider-completed box score of each registered game obtained after the prospective issue. Statistical outcome on each distinct parent: 0 not every selected player has a participation line or a first-to-score clock is tied, 1 all measured and more misses than permitted, 2 all measured and within the permitted misses. A game not final is censored, never zero. Indicator hits are the primary statistical conditions, not contractual determinations on nonparticipation, protection, correction, fair value, review or cancellation.',
        comparison='Three-category Brier (sum of squared errors) per distinct parent versus independent full-marginal and independent conditional-marginal controls. Report paired worst and best changes over all unfinished outcomes. Report binary score vs independent child quote midpoints separately on fully measured rows with strictly interior two-sided quotes and positive complete model mass. Quotes are asynchronous controls, not offered combination prices. Single claims separately. This slate is one block; no independence or earnings claim.',
        model='Product of whole same-team regular-season game trajectories across opponents, conditional on equal period counts and a non-tied full game. No independent sampling of player statistics within a team. Separate fixtures factored. Uniform conditional on retained pairs. First scheduled observation 90 minutes after each start and every 15 minutes thereafter until complete or 48h after the last scheduled start.')
    store=Store(prefix)
    ref=store.publish(DIR,'issued.json',public,start);manifest['publication']=ref
    print('issued',ref,flush=True)
    print('registered',store.publish(DIR,'registration.json',manifest,start),flush=True)


def verify(prefix):
    study,ev,start,end=inputs();store=Store(prefix)
    root,reg=store.read(DIR/'registration.json','slate1/registration.json',start)
    prices,pr=store.read(DIR/'issued.json','slate1/issued.json',start)
    assert root['publication']==pr and root['protocol']==digest(Path(__file__).read_bytes())
    assert root['game_ids']==ev['graph'] and root['deadline']==start and root['last_start']==end
    for path in [DIR/'evidence.json',DIR/'study.json',DIR/'forecast.jsonl',MENU/'parents.json',HISTORY/'manifest.json']:
        assert digest(path.read_bytes())==root['inputs'][path.name]
    assert prices.keys()==study['requests'].keys()
    print('verified',reg,pr,flush=True)
    return study,ev,end,prices


def score(study,ev,prices,observed):
    marks={}
    for key,b in ev['operators'].items():
        if b['group'] in observed:marks[key]=evaluate(b['op'],observed[b['group']])
    counts=defaultdict(Counter);loss=defaultdict(list);contrast=defaultdict(list);market=defaultdict(list)
    for name,r in study['requests'].items():
        group='single' if name in ev['operators'] else 'parent'
        row=prices[name]; actual=None
        if all(k in marks for k,_ in r['legs']):
            actual=0 if any(marks[k] is None for k,_ in r['legs']) else 1+int(sum(marks[k]!=yes for k,yes in r['legs'])<=r['misses'])
        counts[group][str(actual) if actual is not None else 'pending']+=1
        models=('joint','independent','conditional_product')
        cases=[0,1,2] if actual is None else [actual]
        by_label=[[sum((p-(j==y))**2 for j,p in enumerate(row[m])) for m in models] for y in cases]
        if actual is not None:loss[group].append(by_label[0])
        for i in (1,2):
            delta=[v[0]-v[i] for v in by_label];contrast[group+'/'+models[i]].append((min(delta),max(delta)))
        if actual in (1,2) and row['independent_midpoint'] is not None:
            _,no,yes=row['joint'];mass=no+yes
            if mass>0:market[group].append([(p-(actual==2))**2 for p in [yes/mass,row['independent_midpoint']]])
    means=lambda r:[statistics.mean(col) for col in zip(*r)]
    return dict(counts=dict(counts),observed_brier_joint_independent_conditional={k:means(v) for k,v in loss.items()},
        excess_over_all_completions={k:means(v) for k,v in contrast.items()},
        ordinary_joint_vs_independent_midpoints={k:[len(v),means(v)] for k,v in market.items()})


def follow(prefix):
    study,ev,end,prices=verify(prefix);graph=ev['graph'];folder=DIR/'finals';folder.mkdir(exist_ok=True)
    starts={k:g['start']+5400 for k,g in graph.items()};stop=end+48*3600
    actual={};refs={};prior=None
    for p in sorted(folder.glob('*.json')):
        key=p.stem.split('-')[0];doc=checked(p,read(Path(str(p)+'.receipt')))
        if doc['header']['competitions'][0]['status']['type']['completed'] and key not in actual:
            actual[key]=pair(doc,graph[key]);refs[key]=digest(p.read_bytes())
    while not (DIR/'STOP').exists():
        now=int(time.time());done=now>=stop or len(actual)==len(graph)
        for key,at in starts.items():
            if key in actual or at>now or done:continue
            try:
                path=folder/f'{key}-{now}.json';raw=get(folder,path.name,BASE+'summary?event='+key)
                doc=json.loads(raw); assert doc['header']['id']==key
                if doc['header']['competitions'][0]['status']['type']['completed']:
                    actual[key]=pair(doc,graph[key]);refs[key]=digest(raw)
            except (OSError,ValueError,subprocess.SubprocessError) as err:print('error',key,str(err),flush=True)
            starts[key]=now+900
        if prior!=len(actual) or done:
            result=score(study,ev,prices,actual);result['final_digests']=refs.copy()
            result['as_of']=int(time.time());print('grade',json.dumps(result,sort_keys=True),flush=True)
            (folder.parent/f'grading-{time.time_ns()}.json').write_bytes(canonical(result));prior=len(actual)
        if done:break
        time.sleep(10)


def pair(doc,g):
    by_city={a['city']:a for a in observe(doc)}
    assert set(by_city)=={g['home'],g['away']}
    return by_city[g['home']],by_city[g['away']]


if __name__=='__main__':
    {'register':register,'check':verify,'follow':follow}[sys.argv[1]](sys.argv[2])
