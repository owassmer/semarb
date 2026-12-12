"""Independent integer arithmetic for the weighted categorical panel.
Row masses are represented as exact integers at a common power-of-two scale.
One row in the original game archive contributes once, not once per leg.
"""
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import json
import math
import sys
from zs_game_check import categorical,convolve


def measure(weights):
    nums=[float(w).as_integer_ratio() for w in weights]
    denom=max(b for a,b in nums);mass=[a*(denom//b) for a,b in nums]
    assert all(b>=0 for b in mass) and sum(mass)>0
    @lru_cache(None)
    def integral(mask):
        result=0
        while mask:
            pos=mask & -mask;mask-=pos
            # int(binary_string, 2) puts row zero at the most significant
            # position. Index from the end even with leading zero bits.
            result+=mass[-pos.bit_length()]
        return result
    return integral


class Pricing:
    def __init__(self,study):
        self.groups={};self.index={}
        for name,g in study['groups'].items():
            weights=g['weights'];n=len(weights)
            self.groups[name]=((1<<n)-1,measure(weights))
            for key,x in g['columns'].items():
                assert key not in self.index and len(x)==n and set(x)<=set('01-')
                live=int(x.replace('0','1').replace('-','0'),2)
                yes=int(x.replace('-','0'),2)
                self.index[key]=(name,live,yes)

    def evaluate(self,legs,m):
        groups=defaultdict(list);assert 0<=m<len(legs) and len(legs)==len({key for key,_ in legs})
        for key,side in legs:
            tag,present,yes=self.index[key];assert type(side) is bool
            groups[tag].append((present,yes if side else present^yes))
        primary=[1];independent=[1];conditional=[1];a=b=c=d=e=1
        for name,columns in groups.items():
            full,q=self.groups[name];active=full
            for alive,win in columns:active&=alive
            a*=q(full);b*=q(active);masks=[active]+[0]*m
            for alive,win in columns:
                independent=convolve(independent,[q(win),q(alive^win)],m)
                c*=q(full);d*=q(alive);e*=q(active)
                conditional=convolve(conditional,[q(active&win),q(active&~win)],m)
                masks=[(x&win)|(y&~win) for x,y in zip(masks,[0]+masks[:-1])]
            primary=convolve(primary,list(map(q,masks)),m)
        return {'joint':categorical(b,sum(primary),a), 'independent':categorical(d,sum(independent),c),
                'conditional_product':categorical(b*e,b*sum(conditional),a*e) if b else [1.,0.,0.]}


def check(study,stream,registered=None):
    validator=Pricing(study);seen=set();worst=0.;repeated=0
    for line in stream.open():
        row=json.loads(line);k=row['id'] if registered is None else row['parent']
        assert k not in seen;seen.add(k)
        if registered is None:
            r=study['requests'][k]
        else:
            r=row
            assert row['registered']==(k in registered)
            if row['registered']:
                repeated+=1
                assert r['legs']==study['requests'][k]['legs'] and r['misses']==study['requests'][k]['misses']
                assert all(row[t]==registered[k][t] for t in ('joint','independent','conditional_product'))
        expected=validator.evaluate(r['legs'],r['misses'])
        for t,x in expected.items():
            values=row[t];assert len(values)==3 and all(math.isfinite(v) and 0<=v<=1 for v in values)
            worst=max(worst,max(abs(a-b) for a,b in zip(x,values,strict=True)))
    assert seen and worst<1e-10
    if registered is None:assert seen==study['requests'].keys()
    print('integer mass control',len(seen),'queries',3*len(seen),'distributions; previously registered',repeated,'max abs error',worst,flush=True)


if __name__=='__main__':
    root=Path(sys.argv[1]);study=json.loads((root/'study.json').read_bytes())
    if len(sys.argv)==2:check(study,root/'forecast.jsonl')
    else:check(study,Path(sys.argv[2]),json.loads((root/'issued.json').read_bytes()))
