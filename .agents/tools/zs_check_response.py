"""Independent scalar execution controls, run on the retained keeper rows.
Usage: python3 zs_check_response.py ./zstar order_history.json
"""
from decimal import Decimal
from pathlib import Path
from collections import Counter,defaultdict
import json,subprocess,tempfile,math,sys

class Logistic:
    def __init__(self):
        self.w=[0.]*12
        self.acc=[0.]*12
        self.mass=self.n=self.error=self.base=0.
        self.count=0

    def read(self,x):
        m=(self.mass+.5)/(self.n+1)
        return (x,m,self.predict(x,m))

    def predict(self,x,m):
        v=math.log(m/(1.-m))+sum(u*b for u,b in zip(x,self.w,strict=True))
        return 1./(1.+math.exp(-v))

    def learn(self,old,y):
        x,m,p=old
        self.base+=(m-y)**2
        self.error+=(p-y)**2
        g=self.predict(x,m)-y
        for j,u in enumerate(x):
            self.acc[j]+=(g*u)**2
            self.w[j]-=.08*g*u/math.sqrt(1.+self.acc[j])
        self.mass=.95*self.mass+y
        self.n=.95*self.n+1.
        self.count+=1

def control(a):
    # The explicit projection here is confined to this archive's two observed
    # intent tuples. Refuse a different schema instead of assigning a side.
    orders={o['order_id']:o for o in a['orders']['body']['orders']}
    schedule=[]
    for k,(start,end) in a['intervals'].items():
        schedule.extend([(start,0,k),(end,1,k)])
    totals=defaultdict(Decimal)
    for f in a['fills']['body']['fills']:
        totals[f['order_id']]+=Decimal(f['count_fp'])
    any_fill,complete=Logistic(),Logistic()
    issued={}
    groups=Counter()
    for time,phase,k in sorted(schedule):
        o=orders[k]
        size=Decimal(o['initial_count_fp'])
        if not phase:
            buy={('buy','yes','yes'):1.,('sell','yes','no'):-1.}[(o['action'],o['side'],o['outcome_side'])]
            limit=float(o[o['outcome_side']+'_price_dollars'])
            signed=buy*(2*limit-1)
            q=math.tanh(math.log1p(float(size))/4.)
            x=[1.,signed,abs(signed),-1.,buy,q,signed*q,0.,0.,0.,-signed,buy*q]
            issued[k]=any_fill.read(x),complete.read(x)
        else:
            count=Decimal(o['fill_count_fp']);assert totals[k]==count
            one,all_filled=issued.pop(k)
            any_fill.learn(one,int(count>0))
            if count:complete.learn(all_filled,int(count==size))
            groups['zero' if not count else 'full' if count==size else 'partial']+=1
    assert not issued
    return any_fill,complete,groups

if __name__=='__main__':
    binary,archive=sys.argv[1:]; a=json.loads(Path(archive).read_text())
    first=subprocess.check_output([binary,'executions',archive]); result=json.loads(first)
    any_fill,complete,groups=control(a)
    for k,state in [('any_fill',any_fill),('complete_given_fill',complete)]:
        assert state.count==result[k]['n']
        assert math.isclose(result[k]['sse'],state.error,abs_tol=1e-10)
        assert math.isclose(result[k]['baseline_sse'],state.base,abs_tol=1e-10)
        print(k,state.count,state.error/state.count,state.base/state.count)
    print('orders',groups,'unmatched fills',result['fills_without_order_in_scope'])
    with tempfile.TemporaryDirectory() as d:
        path=Path(d)/'mutated.json'
        for group in ('orders','fills'):a[group]['body'][group].reverse()
        path.write_text(json.dumps(a));assert subprocess.check_output([binary,'executions',path])==first
        match=next(f for f in a['fills']['body']['fills'] if f['order_id'] in a['intervals'])
        a['fills']['body']['fills'].remove(match);del a['fill_times'][match['fill_id']]
        path.write_text(json.dumps(a)); bad=subprocess.run([binary,'executions',path],capture_output=True)
        assert bad.returncode and b'terminal quantity differs from fills' in bad.stderr
    print('reordering exact; missing execution rejected')
