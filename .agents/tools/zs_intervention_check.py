"""Independent check of historical labels, ordering, source projections and
posted-cash attribution. Not an order simulator or evidence of policy value.
Run from checkout: python3 .agents/tools/zs_intervention_check.py PANEL RESULT
"""
import bisect
import collections
from fractions import Fraction as Q
import gzip
import json
import math
from pathlib import Path
import statistics
import sys


def read(k):
    return json.load(gzip.open(f'tests/fixtures/exchange_truth/kalshi_{k}.json.gz'))


def check_projection(x, series, claim, cutoff):
    # Different derivation: the covariance of future levels is proportional
    # to min(s,t) from the last observation. Sum it over all ordered pairs.
    grid=series['levels']
    last=bisect.bisect_left(grid,[cutoff])-1
    assert last>0 and grid[last][0]==x['last']<cutoff
    first=bisect.bisect_left(grid,[x['last']-series['window']]); assert first<last and grid[first][0]==x['first']
    vol=math.fsum((grid[i][1]-grid[i-1][1])**2 for i in range(first+1,last+1))/(x['last']-x['first'])
    schedule=claim['samples']; times=[max(0,t-x['last']) for t in schedule]
    var=vol*sum(min(a,b) for a in times for b in times)/len(times)**2
    levels=[grid[min(last,bisect.bisect_left(grid,[t+1])-1)][1] for t in schedule]
    loc=statistics.mean(levels)
    def cdf(t):return .5*math.erfc((loc-t)/math.sqrt(2*var))
    left,right=claim['interval']; p=(1 if right is None else cdf(right))-(0 if left is None else cdf(left))
    assert math.isclose(var,x['variance'],rel_tol=1e-10) and abs(p-x['yes'])<1e-9
    assert times.count(0)==x['observed']


def audit(panel, report):
    j=json.load(open(panel));d=json.load(open(report));hist=j['history'];claims=j['claims']
    orders=sorted(read('orders'),key=lambda o:hist['intervals'][o['order_id']][0]);fills=read('fills');settlements=read('settlements')
    assert len(set(o['order_id'] for o in orders))==len(orders)==len(d['rows'])
    seen=set(); groups=collections.defaultdict(list);total=Q(0);counts=collections.Counter();by_claim=collections.defaultdict(Q)
    market={m['ticker']:m for page in j['markets'] for m in page['body']['markets']}
    for f in fills:
        assert f['fill_id'] not in seen;seen.add(f['fill_id']);groups[f['order_id']].append(f)
        k=f['ticker'];n=Q(f['count_fp']);side=f['outcome_side'];counts[k,side]+=n
        total-=Q(f['fee_cost'])+n*Q(f[side+'_price_dollars'])
    for s in settlements:
        k=s['ticker']; assert market[k]['result']==s['market_result']
        assert all(counts[k,side]==Q(s[side+'_count_fp']) for side in ('yes','no'))
        credit=Q(s['revenue_dollars'])+min(counts[k,'yes'],counts[k,'no'])
        assert credit==counts[k,s['market_result']]
        total+=credit
    assert len(fills)==d['fills'] and len(settlements)==d['keeper_settlements'] and total==Q(d['cash'])
    assert sum(Q(f['fee_cost']) for f in fills)==-Q(d['fee_postings'])
    rows=sorted(d['rows'],key=lambda x:x['id']);freq=collections.Counter();cells=collections.defaultdict(list)
    for i,(o,r) in enumerate(zip(orders,rows,strict=True)):
        a=o['order_id'];k=o['ticker'];data=r['result'];y=data['yes'];claim=claims[k];q=Q(data['volume']);ff=groups.pop(a,[])
        assert r['id']==i and r['ticker']==k and [r['start'],data['end']]==hist['intervals'][a] and r['last_label']<r['start']
        assert y==int(market[k]['result']=='yes') and q==Q(o['fill_count_fp']) and data['at']==max(data['end'],claim['published'])
        assert (o['outcome_side']=='yes')==r['buy_yes'] and Q(r['limit'])==Q(o[o['outcome_side']+'_price_dollars'])
        assert len(ff)==len(data['fills']) and q==sum(Q(f['count_fp']) for f in ff)
        linked=[]
        for f,(at,n,price,fee,net) in zip(ff,data['fills'],strict=True):
            assert f['outcome_side']==o['outcome_side'] and f['ticker']==k and hist['fill_times'][f['fill_id']]==at
            assert (Q(n),Q(price),Q(fee))==(Q(f['count_fp']),Q(f[o['outcome_side']+'_price_dollars']),Q(f['fee_cost']))
            assert Q(net)==Q(n)*((f['outcome_side']==market[k]['result'])-Q(price))-Q(fee)
            linked.append(Q(net))
        assert sum(linked)==Q(data['cash']);by_claim[k]+=Q(data['cash'])
        for label,x in r['priors'].items():check_projection(x,j['series'][label],claim,r['start']-j['embargo_ns'])
        prob=r['priors'][r['source']]['yes'];kind=0 if q==0 else 2 if q==Q(r['qty']) else 1
        freq[kind]+=1
        for key in ('joint','independent'):
            p=r[key];assert all(abs(sum(row)-m)<1e-12 for row,m in zip(p,[1-prob,prob],strict=True))
            assert all(x>=0 for row in p for x in row)
            cells[key].append(sum((x-int((u,v)==(y,kind)))**2 for u,row in enumerate(p) for v,x in enumerate(row)))
        r['roles']=tuple(sorted({f['is_taker'] for f in ff}));r['group']=(claim['source'],tuple(claim['samples']))
        # Sign of a pre-cost model disagreement, NOT a post-selection policy replay.
        r['above']=(prob if r['buy_yes'] else 1-prob)>float(Q(r['limit']))
    assert sum(map(len,groups.values()))==d['orphan_fills'] and sum(by_claim.values())+Q(d['orphan_cash'])==total
    print('cash',float(total),'fee postings',float(Q(d['fee_postings'])),'orphan',d['orphan_fills'],float(Q(d['orphan_cash'])))
    print('orders',freq,'claims',len(by_claim),'fixings',len({r['group'] for r in rows}),'joint categorical Brier',{k:statistics.mean(s) for k,s in cells.items()})
    for tag in ['','/minute','/fx']:
        sample=[r for r in rows if r['source']+'/fx' in r['priors']]
        print('marginal',tag,len(sample),statistics.mean((r['priors'][r['source']+tag]['yes']-r['result']['yes'])**2 for r in sample))
    for scope in ('all','ticker','group'):
        distinct={}
        for r in rows:distinct.setdefault(r['id'] if scope=='all' else r[scope],r)
        for flag in (False,True):
            subset=[r for r in distinct.values() if r['above']==flag];g=collections.defaultdict(Q);roles=collections.defaultdict(Q)
            for r in subset:
                if r['roles']:
                    g[r['group']]+=Q(r['result']['cash']);roles[r['roles']]+=Q(r['result']['cash'])
            print('scope',scope,'above',flag,'orders',len(subset),'filled',sum(bool(r['roles']) for r in subset),'groups',len(g),'net',float(sum(g.values())),'largest',float(max(g.values())),'role sums',{k:float(v) for k,v in roles.items()})


if __name__=='__main__':audit(*sys.argv[1:])
