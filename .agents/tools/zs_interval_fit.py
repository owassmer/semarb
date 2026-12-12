"""Freeze a calibration control before subsequent fixing blocks.
Minimize worst-case excess squared loss over a monotone map of the issued
score. Intervals represent genuinely unsettled grades, not missing requests.
No midpoint label, censoring assumption, claim of out-of-sample coverage,
or permission to use this research control in a financial decision.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import groupby
from pathlib import Path
import gzip
import hashlib
import json
import sys


def fit(rows):
    points=[]; sizes=[0]; low=[Q(0)]; high=[Q(0)]
    for p, group in groupby(sorted(rows),lambda row:row[0]):
        assert 0<=p<=1
        points.append(p); n=a=b=0
        for _,l,u in group:
            assert 0<=l<=u<=1
            n+=1;a+=l;b+=u
        sizes.append(sizes[-1]+n);low.append(low[-1]+a);high.append(high[-1]+b)

    # For q<p, y=u maximizes (q-y)^2-(p-y)^2. For q>p, y=l
    # does. The block optimum is the zero crossing of this monotone
    # subgradient. Pool adjacent violators, never split ties.
    def optimum(i,j):
        n=sizes[j]-sizes[i]
        def root(k):return (low[k]-low[i]+high[j]-high[k])/n
        a,b=i,j
        while a<b:
            k=(a+b)//2
            if points[k]>=root(k+1):b=k
            else:a=k+1
        return min(points[a],root(a)) if a<j else root(j)

    blocks=[]
    for k in range(len(points)):
        i=k;v=optimum(i,k+1)
        while blocks and blocks[-1][2]>v:
            i=blocks.pop()[0];v=optimum(i,k+1)
        blocks.append((i,k+1,v))

    # Independent KKT check: attainable cumulative subgradients are <=0
    # on each prefix and can return to zero at each strict boundary.
    values={}
    for i,j,q in blocks:
        lower=upper=0
        for k in range(i,j):
            p=points[k];n=sizes[k+1]-sizes[k];l=low[k+1]-low[k];u=high[k+1]-high[k]
            lower+=n*q-(u if q<=p else l)
            upper=min(0,upper+n*q-(l if q>=p else u))
            assert lower<=upper
            values[p]=q
        assert lower<=0<=upper
    assert list(values.values())==sorted(values.values())
    worst=shift=0
    for p,l,u in rows:
        q=values[p]; worst+=max((q-y)**2-(p-y)**2 for y in [l,u]);shift+=(q-p)**2
    assert worst<=-shift
    return dict(knots=[[str(points[i]),str(points[j-1]),str(v)] for i,j,v in blocks],
                worst_excess=str(worst/len(rows)),step_norm=str(shift/len(rows)))


def freeze(root,output):
    catalog=root/'all-issues'/'markets'
    summary=json.loads((root/'selection1'/'report.json').read_bytes())
    pages=defaultdict(list);seen=set();source=hashlib.sha256();data=defaultdict(list)
    for line in (root/'selection1'/'firsts.jsonl').open('rb'):
        source.update(line);row=json.loads(line,parse_float=Q)
        assert row['parent'] not in seen;seen.add(row['parent']);pages[row['source'][0]].append(row)
    assert source.hexdigest()==summary['firsts_sha'] and len(seen)==summary['all']['n']
    legs=set();events=set();cut=0
    for name,cohort in pages.items():
        receipt=json.loads((catalog/(name+'.receipt')).read_bytes())
        b=gzip.decompress((catalog/(name+'.json.gz')).read_bytes());sha=hashlib.sha256(b).hexdigest()
        assert sha==receipt['sha256'] and len(b)==receipt['bytes'];cut=max(cut,receipt['received'])
        doc=json.loads(b);assert not doc.get('cursor')
        for r in cohort:
            _,i,h,t=r['source'];item=doc['markets'][i];assert h==sha and t==receipt['received'] and r['issue']<t
            assert r['parent']==item['ticker'] and item['status']==r['label_status']
            assert item['allowed_leg_misses']==r['misses']
            assert sorted(r['selection'])==sorted([[x['market_ticker'],x['side']] for x in item['mve_selected_legs']])
            legs.update(r['legs']);events.update(x['event_ticker'] for x in item['mve_selected_legs'])
            if item['status']=='finalized':
                l=u=Q(item['settlement_value_dollars']);assert l==r['grade']
            else:
                assert item['status']=='active' and r['grade'] is None;l,u=Q(0),Q(1)
            for field in ('midpoints','joint'):
                data[field].append((r[field],l,u))
    report=dict(schema=1,cohort=source.hexdigest(),through_ns=cut,n=len(seen),
                held_out='first subsequent distinct parent, no shared leg or issuer event, all receipts and forecast after publication; paired worst-case Brier on all including unresolved; no independent-sample claim',
                extension='linear between block endpoints; flat outside training support',
                excluded=dict(parents=sorted(seen),legs=sorted(legs),events=sorted(events)),models={})
    print('inputs',cut,len(seen),len(legs),len(events),flush=True)
    for name,sample in data.items():
        model=fit(sample);report['models'][name]=model
        print(name,len(model['knots']),'guaranteed training gain',float(-Q(model['worst_excess'])),flush=True)
    with output.open('xb') as stream:stream.write(json.dumps(report,separators=(',',':'),sort_keys=True).encode())
    print(output,hashlib.sha256(output.read_bytes()).hexdigest())

if __name__=='__main__':
    freeze(Path(sys.argv[1]),Path(sys.argv[2]))
