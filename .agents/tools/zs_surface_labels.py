"""Two-phase public outcome control. First freeze one prediction per parent
before consulting the grading catalog. Only the deduplicated public market
names file is transferable from an account-bearing host. Read tariffs, times,
actual identities and grades from public issuer receipts, not from the names.

prepare RUN NEW_DIRECTORY [FROZEN_INTERVAL_MODEL]
fetch NAMES_FILE PUBLIC_DIRECTORY
score NEW_DIRECTORY PUBLIC_DIRECTORY [FROZEN_INTERVAL_MODEL]
"""
from bisect import bisect_left
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import datetime as dt
import json
import math
import statistics
import sys
import time
from urllib.parse import urlencode


def freeze(path):
    raw=path.read_bytes()
    if sha256(raw).hexdigest()!='007e035ed24d63d42232ecd210bced93706c92f8cdc830ac44334d495d7131a1':
        raise ValueError('wrong December 12 commitment')
    d=json.loads(raw);excluded={k:set(v) for k,v in d['excluded'].items()}
    grids={}
    for name,h in d['models'].items():
        grid=[(F(x),F(y)) for a,b,y in h['knots'] for x in sorted({a,b},key=F)]
        assert all(x<u and y<=v for (x,y),(u,v) in zip(grid,grid[1:]))
        grids[name]=grid
    return grids,excluded


def transform(p,grid):
    k=bisect_left(grid,(p,))
    if k==0:return grid[0][1]
    if k==len(grid):return grid[-1][1]
    a,y=grid[k-1];b,z=grid[k]
    return y+(p-a)*(z-y)/(b-a)


def prepare(root,dest,*model):
    report=json.loads((root/'report.json').read_bytes());dest.mkdir()
    if model:
        grids,ex=freeze(model[0]);file='observations.jsonl'
    else:file='source.jsonl'
    first={};seen=set();common={};counts=Counter();recovered=set()
    for line in (root/file).open():
        x=json.loads(line)
        if 'request' not in x:continue
        counts['records']+=1
        registry,code=map(bytes,x['parent']);assert registry==b'kalshi market'
        key=code.decode('ascii');assert key and all(('A'<=c<='Z' or '0'<=c<='9' or c=='-') for c in key)
        if not model:
            if not x['fixings']:counts['all_fixed']+=1;continue
            assert all(i<x['request'] for i in x['sources']) and x['sources']
            if 'refused' in x['book']:counts[x['book']['refused']]+=1
            else:
                counts['both']+=1
                common.setdefault(key,[x['probability'],x['uncoupled'],x['book']['midpoints'],x['book']['joint']])
        if key in seen:continue
        seen.add(key)
        assert all(leg[1] is not None for leg in x['legs'])
        if model:
            # 18:22 restart, not just the default CLI's whole-second display.
            assert x['wall_ns']>1797096521342000000
            if key in ex['parents']:counts['prior_parent']+=1;continue
            if any(leg[0] in ex['legs'] for leg in x['legs']):counts['prior_leg']+=1;continue
            models={k:x[k] for k in grids}
            for k,g in grids.items():models[k+'_adjusted']=float(transform(F(x[k]),g))
        else:
            models=dict(shared=x['probability'],uncoupled=x['uncoupled'])
            if 'refused' in x['book']:recovered.add(key)
        assert all(math.isfinite(p) and 0<=p<=1 for p in models.values())
        first[key]=dict(seq=x['request'],at=x['wall_ns'],legs=sorted([[leg[0],'yes' if leg[1] else 'no'] for leg in x['legs']]),misses=x['misses'],models=models)
    if not model:
        assert report['source_priced']==counts['records']
        counts['first_without_book']=len(recovered);counts['never_paired']=len(recovered-common.keys())
    else:assert counts['records']==report['priced']-report['parent_already_exposed']
    data=dict(frozen=bool(model),first=first,common=common)
    assert first
    out=dest/'predictions.json'
    with out.open('x') as f:json.dump(data,f,sort_keys=True,separators=(',',':'))
    with (dest/'names.json').open('x') as f:json.dump(sorted(first),f,separators=(',',':'))
    print('recorded',counts,'distinct',len(seen),'retained',len(first),'matched',len(common),'sha256',sha256(out.read_bytes()).hexdigest())


def fetch(names,root):
    from zs_intervention_sources import get
    ids=json.loads(names.read_bytes());assert ids==sorted(set(ids))
    assert all(x and all(('A'<=c<='Z' or '0'<=c<='9' or c=='-') for c in x) for x in ids)
    root.mkdir(exist_ok=True)
    # Limit the encoded request length, never the population. Stay out of
    # live grading and issuance intervals on this research host.
    for i in range(0,len(ids),50):
        while time.time()%900<80 or 645<=time.time()%900<=800:time.sleep(2)
        group=ids[i:i+50];query=urlencode(dict(tickers=','.join(group),limit=len(group)))
        body=get(root,f'labels-{i}.json','https://external-api.kalshi.com/trade-api/v2/markets?'+query)
        d=json.loads(body);assert not d.get('cursor') and sorted(x['ticker'] for x in d['markets'])==group
        time.sleep(.5)


def score(dest,root,*model):
    d=json.loads((dest/'predictions.json').read_bytes());assert d['frozen']==bool(model)
    if model:_,ex=freeze(model[0])
    ids=sorted(d['first']);groups=Counter();interval=defaultdict(list);scores=defaultdict(list);matched=[];margins=Counter();losses=[]
    for i in range(0,len(ids),50):
        f=root/f'labels-{i}.json';r=json.loads(Path(str(f)+'.receipt').read_bytes());payload=f.read_bytes();assert sha256(payload).hexdigest()==r['sha256']
        page=json.loads(payload);assert not page.get('cursor') and sorted(x['ticker'] for x in page['markets'])==ids[i:i+50]
        for m in page['markets']:
            key=m['ticker'];t=d['first'][key];legs=m['mve_selected_legs'];assert t['legs']==sorted([[s['market_ticker'],s['side']] for s in legs]);assert m['allowed_leg_misses']==t['misses']
            if model and any(s['event_ticker'] in ex['events'] for s in legs):groups['shared_event']+=1;continue
            if not m.get('settlement_ts'):
                assert m['status'] in ('active','closed','inactive','determined','initialized');grades=[0.,1.];groups['pending']+=1
            else:
                assert m['status'] in ('finalized','settled')
                if int(dt.datetime.fromisoformat(m['settlement_ts']).timestamp()*10**9)<=t['at']:
                    groups['already_settled']+=1;continue
                y=float(m['settlement_value_dollars']); assert 0<=y<=1;grades=[y];groups['final']+=1
                if key in d['common']:matched.append([(p-y)**2 for p in d['common'][key]])
                for tag,p in t['models'].items():scores[tag].append((p-y)**2)
                if not model:
                    margins[len(legs)]+=1
                    losses.append((abs(t['models']['shared']-y),len(legs)))
            pairs=[(k,k+'_adjusted') for k in ('midpoints','joint')] if model else [('uncoupled','shared')]
            for a,b in pairs:
                p=t['models'][a];q=t['models'][b];diff=[(q-y)**2-(p-y)**2 for y in grades];interval[b].append([min(diff),max(diff)])
    assert sum(groups.values())==len(ids)
    print('all parents',len(ids),'partitions',dict(groups),'arity',dict(margins))
    print('final only', {k:statistics.mean(v) for k,v in scores.items()})
    print('paired Brier change including pending', {k:[statistics.mean(u) for u in zip(*v)] for k,v in interval.items()})
    if matched:print('first simultaneous (different cohort and cut)',len(matched),'source joint/uncoupled book midpoints/joint',[statistics.mean(z) for z in zip(*matched)])


if __name__=='__main__':
    {'prepare':prepare,'fetch':fetch,'score':score}[sys.argv[1]](*map(Path,sys.argv[2:]))
