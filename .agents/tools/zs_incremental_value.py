"""Prospective conditional incremental information test. Read two already
published forecasts, never query a market or touch its tape. One statistical
stake per calendar block, not per coin, strike, RFQ or market message.

Run from the public experiment workspace:
  python3 zs_incremental_value.py PARENT_PREFIX FIRST_CLOSE_SECONDS
The test concerns comparative forecast risk. It grants no capital authority.
"""
import datetime as dt
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time


class Store:
    def __init__(self,root):
        self.root=root.rstrip('/')
        self.cache={}

    def read(self,path,remote,before):
        def get(*args):return subprocess.check_output(['gcloud','storage',*args],timeout=20)
        key=self.root+'/'+remote
        if key not in self.cache:
            meta=json.loads(get('objects','describe',key,'--raw','--format=json'))
            generation=str(meta['generation'])
            created=dt.datetime.fromisoformat(meta['timeCreated']).timestamp()
            body=get('cat',key+'#'+generation)
            self.cache[key]=(body,created,generation)
        body,created,generation=self.cache[key]
        if created>=before or body!=path.read_bytes():raise ValueError(f'late or changed {remote}')
        return json.loads(body),[remote,generation,sha256(body).hexdigest()]

    def publish(self,folder,name,obj,before):
        path=folder/name
        with path.open('x') as out:json.dump(obj,out,sort_keys=True,separators=(',',':'))
        dest=folder.name+'/'+name
        subprocess.run(['gcloud','storage','cp','--if-generation-match=0',str(path),self.root+'/'+dest],check=True,timeout=30)
        return self.read(path,dest,before)[1]


def design(store,close,roles):
    name=f'issue-{close}.json';source=f'forecast-{close}.json'
    a,aref=store.read(Path('p1815')/name,name,close-60)
    b,bref=store.read(Path('surface')/source,'surface-v1/'+source,close-225)
    assert close==a['close']==b['close'] and sorted(a['roles'])==sorted(b['forecasts'])==sorted(roles)
    data={};omitted={}
    for role in roles:
        m=a['roles'][role];s=b['forecasts'][role]
        if 'error' in m or 'error' in s:
            omitted[role]=[m.get('error'),s.get('error')];continue
        assert b['tape']==m['tape'] and b['cut']<=m['manifest']['cut']<=m['seq'] and m['wall_ns']<10**9*(close-60)
        assert [x['window'] for x in s['prices']]==[300,60]
        market=Q(m['manifest']['calibration']['hypotheses'][0]['vertices'][0][1])
        # Fixed soft source read. No optimizing over the upcoming disagreement.
        source_mean=sum(Q(v['p']) for v in s['prices'])/2
        assert 0<market<1 and 0<=source_mean<=1
        data[role]=[m['digest'],str(market),str(source_mean)]
    return dict(close=close,inputs=[aref,bref],roles=data,omitted=omitted)


def targets(store,packet,deadline):
    name=f"grades-{packet['close']}.json";p=Path('p1815')/name
    if not p.exists():return {},None
    grades,ref=store.read(p,name,deadline)
    y={}
    for g in grades['grades']:
        assert g['seq']<g['first'] and len(g['finals'])==1 and g['digest'] not in y
        at,amount=g['finals'][0];q=Q(amount)
        assert g['first']<=at<grades['cut'] and 0<=q<=1
        y[g['digest']]=q
    return y,ref


def update(packet,grades):
    # Entire-block worst-case *excess* Brier over every compatible grade,
    # not worst-case score of each strategy on two different completions.
    # Loss difference for blend weight a is a^2 C - 2 a H, a >= 0.
    h=c=Q(0);n=len(packet['roles']);missing=0
    for key,m,s in packet['roles'].values():
        m=Q(m);d=Q(s)-m
        yy=[grades[key]] if key in grades else [Q(0),Q(1)]
        missing+=int(key not in grades)
        h+=min(d*(y-m) for y in yy)/n
        c+=d*d/n
    return h,c,missing


def grade(packet,grades):
    # The worst permissible disadvantage is known at commitment. A conditional
    # null E[paired improvement | commitment] <= 0 bounds expected return by 1.
    # Unresolved grades reduce the factor pointwise; never wait on likely wins.
    h,c,missing=update(packet,grades);a=Q(packet['weight']);bad,_,_=update(packet,{})
    delta=2*a*h-a*a*c;loss=a*a*c-2*a*bad
    assert delta>=-loss and loss>=0
    factor=1+delta/(2*loss) if loss else Q(1)
    return h,c,dict(worst_improvement=str(delta),missing=missing,downside=str(loss),factor=str(factor))


def sleep_until(at):
    while time.time()<at:
        if Path('incremental-v1/STOP').exists():sys.exit()
        time.sleep(max(0,min(3,at-time.time())))


def run(prefix,first):
    store=Store(prefix);folder=Path('incremental-v1');folder.mkdir()
    start=first-960
    parent,pr=store.read(Path('p1815/plan.json'),'plan.json',start)
    query,qr=store.read(Path('surface/query.json'),'surface-v1/query.json',start)
    roles=sorted(x['id'] for x in parent['roles'])
    assert query['period_s']==parent['period_s']==900 and (first-query['first_close_s'])%900==0
    plan=dict(first=first,inputs=[pr,qr],program=sha256(Path(__file__).read_bytes()).hexdigest(),roles=roles,
        target='One equal-role mean Brier difference per calendar block on all simultaneously issued roles. Source mean of registered 300s and 60s before books, benchmark later midpoint, compare blend at same commitment. No execution claim.',
        update='Minimize worst paired extra squared loss to date + (a-1/2)^2/16 on [0,1]. Include all earlier common forecasts for initial fit. Evidence starts at first only. Score at close+360s with worst paired completion for unavailable grades. Half available stake on improvement divided by known maximum disadvantage, no multiplication across roles.',
        null='Conditional expected block improvement given all information at the new commitment is nonpositive. One test sequence, first crossing 20 at level 0.05. No independence or market-as-truth premise. No stake on missed blocks; report failures.')
    print('registered',store.publish(folder,'registration.json',plan,start),flush=True)
    h=Q(1,32);c=Q(1,16);wealth=Q(1);crossing=None;prior=None;end=query['first_close_s']
    while not (folder/'STOP').exists():
        store.cache.clear()
        trial=end>=first
        deadline=end-60 if trial else first-245
        sleep_until(end-155)
        try:
            packet=design(store,end,roles)
            a=max(Q(0),min(Q(1),h/c));packet['weight']=str(a)
            packet['blend']={r:str(Q(m)+a*(Q(s)-Q(m))) for r,(_,m,s) in packet['roles'].items()}
            packet['prior']=prior
            if trial:
                ref=store.publish(folder,f'issue-{end}.json',packet,deadline)
                print('issued',end,len(packet['roles']),float(a),ref,flush=True)
        except (ValueError,FileNotFoundError,subprocess.SubprocessError) as err:
            if not trial:raise
            print('MISSED',end,str(err),flush=True)
            prior=store.publish(folder,f'missing-{end}.json',dict(close=end,prior=prior,stake='0'),end+900-245)
            end+=900;continue
        sleep_until(end+360)
        # Only archived finals published by the registered score time qualify.
        try:y,labels=targets(store,packet,end+360)
        except (ValueError,FileNotFoundError,subprocess.SubprocessError) as err:
            print('unavailable grades',end,str(err),flush=True);y,labels={},None
        dh,dc,result=grade(packet,y);h+=dh;c+=dc
        if trial:
            wealth*=Q(result['factor'])
            if crossing is None and wealth>=20:crossing=end
        # Persist individual exact factors, not a quadratic series of copies
        # of an ever-longer rational product. The display is log wealth only.
        history=dict(close=end,prior=prior,issued=packet['inputs'],labels=labels,score=result,weight=str(a),trial=trial,crossing=crossing,h=str(h),c=str(c))
        import math
        print('scored',end,'missing',result['missing'],'delta',float(Q(result['worst_improvement'])),'log e',math.log(wealth.numerator)-math.log(wealth.denominator),flush=True)
        prior=store.publish(folder,f'history-{end}.json',history,end+900-245 if trial else first-245)
        end+=900


if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
