"""Independent raw SBE audit of every CF RFQ measurement exposure, including
those with no book. Usage: python3 zs_source_verify.py clocks.tsv RUN
clocks.tsv comes from zs_source_clocks.rs. No acceptance or execution labels.
"""
import bisect
from collections import Counter,defaultdict
from fractions import Fraction as F
import json
import math
from pathlib import Path
import struct
import sys


def raw_clocks(path,requests):
    streams={};issued={};templates=Counter();late=Counter()
    for line in path.open():
        a=line.split();seq,tag,t,mono,sent,at=map(int,a[:6]);templates[tag]+=1
        if tag==4:continue
        if tag in (16,21):
            if seq in requests:
                assert seq not in issued
                issued[seq]=(t,mono,sent,at)
            continue
        assert tag in (32,33)
        received,name,kind,price=a[6:]
        if kind=='0':x=int(price)/10**8
        elif kind=='1':x=0.
        else:
            assert kind=='2'
            x,=struct.unpack('<d',int(price).to_bytes(8,'little',signed=True))
        assert math.isfinite(x)
        streams[seq]=(t,mono,sent,at,int(received),name,x,tag)
        if at>t:late[tag]+=1
    assert len(issued)==len(requests)
    print('raw',templates,'source clock later than receipt',late,flush=True)
    return streams,issued


def probability(path,f,wall):
    levels=[x[6] for x in path]; times=[x[0] for x in path]
    assert times==sorted(set(times)) and times[-1]<wall
    schedule=f['samples_ns'];due=[max(0,t-times[-1]) for t in schedule]
    assert schedule[-1]>wall and wall>f['available_ns'] and all(v>0 for v in levels)
    # Scalar thresholds in this control are on different CF references.
    assert f['upper'] is None and isinstance(f['lower'],(int,float))
    loc=statistics_mean([levels[bisect.bisect_right(times,t)-1] for t in schedule])
    variation=math.fsum((u-v)**2 for u,v in zip(levels,levels[1:]))
    # Row sums of min(t_i,t_j) in the observation covariance matrix.
    vclock=math.fsum((2*(len(due)-i)-1)*x for i,x in enumerate(due))
    var=variation/(times[-1]-times[0])*vclock/(len(due)**2)
    return .5*math.erfc((f['lower']-loc)/math.sqrt(2*var))


def statistics_mean(xs):return math.fsum(xs)/len(xs)


def run(path,root):
    p=json.loads((root/'plan.json').read_bytes());summary=json.loads((root/'report.json').read_bytes())
    targets={d['listing'][1]:d for d in p['drivers'] if 'fixing' in d}
    name=root/'source.jsonl';requests=set()
    with name.open() as stream:
        for line in stream:requests.add(json.loads(line)['request'])
    quotes,issued=raw_clocks(path,requests)
    counts=Counter(); errors=[];leads=[];tags=Counter();buckets=set();bad=[]
    for line in name.open():
        x=json.loads(line);s=x['request'];raw_wall,mono,sent,request=issued[s];wall=x['wall_ns'];assert wall>=raw_wall
        paths=defaultdict(list)
        for i in x['sources']:
            t=quotes[i]; assert i<s and t[0]<wall
            paths[t[5]].append(t);tags[t[-1]]+=1
        assert len(paths)==x['fixings']
        if not paths:counts['fixed']+=1;continue
        assert request>0 and sent+10**6>=request
        if min(t[3] for a in paths.values() for t in a)<=0:counts['no_native_time']+=1
        if not all(t[3]<=t[0] and t[2]<=t[0]+10**6 for a in paths.values() for t in a):counts['source_skew']+=1
        if not all(t[3]<request and t[2]<=sent for a in paths.values() for t in a):counts['after_native_request']+=1
        if any(a[-1][0]>request for a in paths.values()):counts['arrived_after_request']+=1
        if any(a[-1][0]>raw_wall or a[-1][1]>mono for a in paths.values()):counts['arrived_after_rfq_clock']+=1
        leads.append(min(raw_wall-a[-1][0] for a in paths.values()))
        risks=[];used=set()
        for k,yes,fixed in x['legs']:
            if fixed is not None:z=float(F(fixed))
            else:
                d=targets[k];key=d['stream'];f=d['fixing'];buckets.add(f['samples_ns'][-1]);assert key not in used
                used.add(key);a=paths[key]
                assert a[-1][1]-a[0][1]<=p['lookback_ns'] and wall-a[-1][0]<=p['max_age_ns']
                z=probability(a,f,wall)
            risks.append(z if yes else 1-z)
        assert used==paths.keys()
        pmf=[1.]
        for z in risks:
            pmf=[z*pmf[0]]+[z*b+(1-z)*a for a,b in zip(pmf,pmf[1:])]+[(1-z)*pmf[-1]]
        mass=math.fsum(pmf[:x['misses']+1]);e=abs(mass-x['uncoupled']);errors.append(e)
        if e>1e-8:bad.append([s,e,x['uncoupled'],mass])
        counts['priced']+=1
    assert sum(counts[k] for k in ('fixed','priced'))==summary['source_priced']
    print('requests',len(requests),'quote uses',tags,'fixing blocks',len(buckets),'counts',counts,'minimum receipt separation ns',min(leads),'max abs error',max(errors),'discrepancies',len(bad),bad[:4]);assert not bad


if __name__=='__main__':run(*map(Path,sys.argv[1:]))
