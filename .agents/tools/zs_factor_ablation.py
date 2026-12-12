"""Matched archived public-print ablations, not an executable strategy.
Each candidate gets an identical online logit-price correction on the same
risk set. This secondary control uses only information in the forecast log;
it is deliberately simpler than the Rust model (no hidden spread feature).
"""
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path
import statistics
import sys

class Price:
    def __init__(self):
        self.weights=[0.]*8
        self.ss=[0.]*8

    def read(self,x,p):
        if p==0 or p==1:return p
        z=math.log(p/(1.-p))+sum(w*u for w,u in zip(self.weights,x,strict=True))
        return 1./(1.+math.exp(-z))

    def issue(self,d,p):
        n=len(d['legs'])
        fixed=sum(x[2] is not None for x in d['legs'])
        cost=d['target_cost']
        x=[1.,2*p-1,p*(1-p),math.log1p(n)/4,d['misses']/n,fixed/n,float(cost is not None),
           math.tanh(math.log1p(float(Fraction(cost)))/4) if cost is not None else 0.]
        return x,p,self.read(x,p)

    def observe(self,trial,y):
        x,p,issued=trial
        g=self.read(x,p)-y
        for i,u in enumerate(x):
            self.ss[i]+=(g*u)**2
            self.weights[i]-=.08*g*u/math.sqrt(1.+self.ss[i])
        return issued

path=Path(sys.argv[1]); after=int(sys.argv[2]); names=['midpoints','independent','joint']
models=[Price() for _ in names]; keys=names+['fit_'+k for k in names]+['actual_print_head']
active={};results=[]; groups=Counter(); counts=Counter();trades=set()
# Analyze dependence only after matching. The transitive closure is by exact
# shared listing or parent, not guessed ticker prefixes. Distinct components
# can still be exposed to the same event or underlying observation.
root={}; cluster=[]
def find(x):
    root.setdefault(x,x)
    while x!=root[x]:
        root[x]=root[root[x]]
        x=root[x]
    return x

last=0
# Keep only the latest trial per parent. All issues use contemporaneous weights.
with (path/'observations.jsonl').open() as stream:
    for d in map(json.loads,stream):
        seq=d.get('request',d.get('print'));assert seq>=last;last=seq
        key=(d['origin'],bytes(d['parent'][0]),bytes(d['parent'][1]))
        if 'request' in d:
            counts['issues']+=1;counts['max_arity']=max(counts['max_arity'],len(d['legs']))
            assert len(d['legs'])==len({leg[0] for leg in d['legs']})
            if key in active: assert d['mono_ns']>active[key][0]['mono_ns']
            active[key]=(d,[m.issue(d,d[k]) for m,k in zip(models,names)])
        else:
            assert d['trade_id'] not in trades;trades.add(d['trade_id'])
            f,forecasts=active.pop(key);assert f['request']==d['trial']<seq
            y=float(Fraction(d['price']))
            scores=[f[k] for k in names]+[m.observe(trial,y) for m,trial in zip(models,forecasts)]+[f['print_mean']]
            groups[key]+=1
            cluster.append(key)
            for leg,side,grade in f['legs']:
                root[find((key[0],key[1],leg.encode()))]=find(key)
            results.append((bool(f['factors']),bool(f['sources']),d['trial']>=after,[(x-y)**2 for x in scores]))
print('count',counts,'matched parents',len(groups),'largest repeat',max(groups.values()))
print('rmse in cents',keys)
for name,rows in [('all',results),('with_shared',[r for r in results if r[0]]),('no_shared',[r for r in results if not r[0]]),('drivers',[r for r in results if r[1]]),('after_pilot',[r for r in results if r[2]])]:
    if rows:print(name,len(rows),[round(math.sqrt(statistics.mean(xs))*100,6) for xs in zip(*(r[-1] for r in rows))])
sizes=Counter(find(k) for k in cluster)
major,n=sizes.most_common(1)[0]
print('connected by parent or leg',len(sizes),'largest',n,'singleton',sum(n==1 for n in sizes.values()))
for inside in [True,False]:
    group=[r[-1] for k,r in zip(cluster,results) if (find(k)==major)==inside]
    if group:print('in largest',inside,len(group),'paired SSE reduction vs corrected mids',sum(x[3]-x[-1] for x in group),'rmse cents',[round(math.sqrt(statistics.mean(xs))*100,6) for xs in zip(*group)])
r=json.load((path/'report.json').open());assert len(results)==r['matched'] and counts['issues']==r['priced']-r['parent_already_exposed']
assert math.isclose(math.fsum(t[-1][-1] for t in results),r['conditional_combo_print']['sse'])
