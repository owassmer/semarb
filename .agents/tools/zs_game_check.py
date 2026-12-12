"""Independent integer/bitset oracle for uniform source panels.
Reconstruct every probability and both controls without the Rust integrator.
Never interprets a missing player as an ordinary successful negative leg.
"""
from collections import Counter,defaultdict
from hashlib import sha256
import json
from pathlib import Path
import statistics
import sys


def digest(p):return sha256(p.read_bytes()).hexdigest()


def convolve(p,q,limit):
    r=[0]*(limit+1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            if i+j<=limit:r[i+j]+=x*y
    return r


def categorical(eligible,success,total):
    assert 0<=success<=eligible<=total and total>0
    return [(total-eligible)/total,(eligible-success)/total,success/total]


def exact(groups,request):
    by=defaultdict(list);m=request['misses'];population=1;ordinary=1
    split=complete=1;factor=1
    hits=[1];ind=[1];conditioned=[1]
    for key,yes in request['legs']:
        name,n,present,positive=groups[key]
        hit=positive if yes else present^positive
        by[name].append((n,present,hit))
        split*=n;complete*=present.bit_count()
        ind=convolve(ind,[hit.bit_count(),(present^hit).bit_count()],m)
    for rows in by.values():
        n=rows[0][0];all_rows=(1<<n)-1;eligible=all_rows
        for _,present,_ in rows:eligible&=present
        population*=n;ordinary*=eligible.bit_count()
        masks=[eligible]+[0]*m
        for _,_,hit in rows:
            success=(eligible&hit).bit_count();missed=eligible.bit_count()-success
            conditioned=convolve(conditioned,[success,missed],m);factor*=eligible.bit_count()
            masks=[(a&hit)|(b&~hit) for a,b in zip(masks,[0]+masks[:-1])]
        hits=convolve(hits,[z.bit_count() for z in masks],m)
    return dict(joint=categorical(ordinary,sum(hits),population),
                independent=categorical(complete,sum(ind),split),
                conditional_product=categorical(ordinary*factor,ordinary*sum(conditioned),population*factor) if ordinary else [1.,0.,0.])


def audit(root):
    data=json.loads((root/'study.json').read_bytes());evidence=json.loads((root/'evidence.json').read_bytes())
    assert digest(root/'evidence.json')==bytes(data['evidence_sha256']).hex()
    columns={}
    for group,block in data['groups'].items():
        weights=block['weights']; assert weights==[1]*len(evidence['assignments'][group])
        for key,series in block['columns'].items():
            assert key not in columns and len(series)==len(weights) and set(series)<=set('10-')
            present=int(series.replace('0','1').replace('-','0'),2);hit=int(series.replace('-','0'),2)
            columns[key]=(group,len(series),present,hit)
    assert set(columns)==evidence['operators'].keys()
    seen=set();errors=[];counts=Counter();gap=[];conditional=[];mass=[]
    for line in (root/'forecast.jsonl').open():
        r=json.loads(line);key=r['id'];assert key not in seen;seen.add(key)
        request=data['requests'][key];d=exact(columns,request)
        for method,values in d.items():
            assert min(r[method])>=0 and abs(sum(r[method])-1)<1e-11
            errors.append(max(abs(a-b) for a,b in zip(r[method],values,strict=True)))
        if key in columns:continue
        counts['parents']+=1
        if r['groups']<len(request['legs']):counts['shared']+=1
        if request['misses']>0:counts['flex']+=1
        if d['joint'][0]==1:counts['no_complete_world_in_empirical_panel']+=1
        if d['joint'][2]==0:counts['zero_joint_success']+=1
        gap.append(abs(d['joint'][2]-d['independent'][2]));mass.append(d['joint'][0])
        conditional.append(abs(d['joint'][2]-d['conditional_product'][2]))
    assert seen==data['requests'].keys() and max(errors)<1e-10
    print('checks',len(seen),len(errors),'max error',max(errors),'counts',counts)
    print('unavailable mean',statistics.mean(mass),'mean absolute difference vs independent',statistics.mean(gap),'vs complete-case',statistics.mean(conditional),'max',max(gap))


if __name__=='__main__':audit(Path(sys.argv[1]))
