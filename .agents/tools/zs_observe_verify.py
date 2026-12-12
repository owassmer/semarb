"""Independent audit for the public arithmetic-average experiment.
Run inside the study directory: python3 ../zs_observe_verify.py CLOUD_PREFIX
Re-read immutable generations, the original quote bodies and source paths.
This is a research control; never a source of trading permissions.
"""
import datetime as dt
from fractions import Fraction as Q
from hashlib import sha256
import json
import math
from pathlib import Path
import statistics
import subprocess
import sys
from urllib.parse import urlsplit,parse_qs

NS=10**9
cloud=sys.argv[1].rstrip('/')

def digest(b):return sha256(b).hexdigest()
def publish(name,before):
    obj=cloud+'/'+name
    read=lambda *args:subprocess.check_output(['gcloud','storage',*args])
    meta=json.loads(read('objects','describe',obj,'--format=json'))
    gen=meta['generation']
    raw=read('cat',obj+'#'+gen)
    assert raw==Path(name).read_bytes()
    assert int(dt.datetime.fromisoformat(meta['creation_time']).timestamp())+1<=before
    print('generation',name,gen,meta['creation_time'],digest(raw),flush=True)
    return json.loads(raw)

def blob(key):
    body=(Path('tape/blobs')/key[:2]/key).read_bytes();assert digest(body)==key
    return body

def terminal(ticker):
    return [(k,v['market']) for k,v in raw.items() if v.get('market',{}).get('ticker')==ticker and v['market']['status'] in ('determined','settled','finalized')]

def main():
    global raw
    data=Path('plan.json').read_bytes();plan=json.loads(data);h=digest(data)
    publish('plan.json',plan['start_s'])
    assert blob(h)==data
    roles={r['id']:r for r in plan['roles']}
    receipts={};raw={}
    for line in open('gets.jsonl'):
        if not line.endswith('\n'):raise ValueError('partial transport receipt')
        r=json.loads(line);body=Path(r['path']).read_bytes();k=r['seq']
        assert k not in receipts and digest(body)==r['sha256'] and r['sent']<=r['received']<=r['recorded']
        receipts[k]=r;raw[k]=json.loads(body)
    previous={};wealth={};tape=None
    for index,path in enumerate(sorted(Path('.').glob('issue-*.json'))):
        close=plan['start_s']+(index+1)*plan['period_s'];assert path.name==f'issue-{close}.json'
        doc=publish(path.name,close-plan['average_s']); assert doc['close']==close and doc['roles'].keys()==roles.keys()
        cohort=[]; used=set()
        for name,role in roles.items():
            row=doc['roles'][name]
            if 'error' in row:
                print('MISSED',name,close,row['error']); continue
            if tape is None:tape=row['tape']
            assert row['tape']==tape
            m=json.loads(blob(row['digest']));assert m==row['manifest']
            assert m['observation']==dict(plan_sha256=list(bytes.fromhex(h)),plan_bytes=len(data),role=name,before_ns=(close-plan['lead_s']+plan['issue_grace_s'])*NS)
            assert m['close_wall_ns']==close*NS
            seq=row['seq']; t=row['wall_ns']; cut=m['cut'];assert m['model_training_cut']<=cut<=seq and seq not in receipts
            assert (close-plan['lead_s'])*NS<=t<m['observation']['before_ns']
            assert all(k<cut for k in m['evidence_seqs']) and len(blob(bytes(m['model_sha256']).hex()))==m['model_bytes']
            factor,=m['domain']['factors'];claim,=factor['claims'];ticker=bytes(claim[1]).decode()
            assert bytes(claim[0]).decode()==role['registry'] and ticker not in used;used.add(ticker)
            assert m['domain']['rows']==[[0],[1]] and factor['outcomes']==[['0'],['1']] and factor['authority']
            candidates=[(k,x) for k,v in raw.items() if k<cut for x in v.get('markets',[]) if x['ticker']==ticker]
            k,market=candidates[-1]
            assert parse_qs(urlsplit(receipts[k]['url']).query)['series_ticker']==[role['series']]
            assert market['status']=='active' and not market['result'] and dt.datetime.fromisoformat(market['close_time']).timestamp()==close
            assert k in m['evidence_seqs'] and any(bytes(a['sha256']).hex()==digest(market['rules_primary'].encode()) and a['seq']==k for a in factor['authority'])
            book=max(n for n,r in receipts.items() if n<cut and r['url'].endswith('/'+ticker+'/orderbook'))
            assert book in m['evidence_seqs']
            bid,no=[max(Q(x) for x,q in raw[book]['orderbook_fp'][side] if Q(q)>0) for side in ['yes_dollars','no_dollars']];midpoint=(bid+1-no)/2
            pair=role['source'][1]
            ticks=[(s,N,(float(v['result'][pair]['a'][0])+float(v['result'][pair]['b'][0]))/2) for N,v in raw.items() if N<cut and pair in v.get('result',{}) for s in [receipts[N]['recorded']]]
            latest,ns,x=ticks[-1];ticks=[q for q in ticks if latest-q[0]<=plan['lookback_s']*NS]
            assert all(i in m['evidence_seqs'] for _,i,_ in ticks)
            assert (latest-ticks[0][0])>=plan['min_span_s']*NS
            last=raw[ns]['result'][pair];width=float(last['a'][0])-float(last['b'][0]);assert width>0
            variation=math.fsum((b[2]-a[2])**2 for a,b in zip(ticks,ticks[1:]))+width**2
            rate=variation*NS/(latest-ticks[0][0]);n=plan['samples'];length=plan['average_s']
            # Independent sum of per-interval variances, not the closed form.
            horizon=(close-length)-latest/NS+sum((j/n)**2*length/n for j in range(1,n))
            normal=.5*math.erfc((float(market['floor_strike'])-x)/math.sqrt(2*rate*horizon))
            expected=(normal*1_000_000+.5)/1_000_001
            fam=m['calibration'];assert fam['previous']==previous.get(name)
            assert bytes(fam['protocol'])==sha256(b'semarb:observation:1\0'+bytes.fromhex(h)+name.encode()).digest()
            previous[name]=list(bytes.fromhex(row['digest']))
            laws=[list(map(Q,a['vertices'][0])) for a in fam['hypotheses']]
            assert len(laws)==3 and all(sum(p)==1 and min(p)>0 for p in laws)
            assert laws[0][1]==midpoint and abs(float(laws[1][1])-expected)<1e-7
            assert laws[2]==[(x+y)/2 for x,y in zip(*laws[:2])]==list(map(Q,m['probabilities']))
            for j,a in enumerate(fam['hypotheses']):
                assert Q(a['floor'])==Q(plan['floor']) and a['id']==[j+1]*32 and fam['risk']==plan['risk']
                alternative=(laws[plan['opponents'][j]] if 'opponents' in plan else
                             [(x+y)/2 for x,y in zip(laws[(j+1)%3],laws[(j+2)%3])])
                assert all(Q(f)*laws[j][i]==alternative[i] for i,f in enumerate(a['e']))
            fixes=terminal(ticker);assert all(s>seq and receipts[s]['recorded']>t for s,_ in fixes)
            result=[(s,m) for s,m in fixes if m['status'] in ('settled','finalized')]
            y=None
            if result:
                s,v=result[0];y=int(v['result']=='yes');assert v['result'] in ('yes','no') and Q(v['settlement_value_dollars'])==y
                cohort.append([-math.log(float(p[y])) for p in laws]);
                for j,a in enumerate(fam['hypotheses']):
                    prev=wealth.get((name,j),Q(1));alpha=Q(a['floor'])
                    if prev*Q(fam['risk'])<1:wealth[name,j]=prev*(alpha+(1-alpha)*Q(a['e'][y]))
            print(close,name,seq,'lead',round(close-t/NS,4),'source n',len(ticks),'yes',*[round(float(p[1]),6) for p in laws], 'settled',y)
        if cohort:print('block',close,len(cohort),list(map(statistics.mean,zip(*cohort))))
    print('test wealth',{str(k):float(v) for k,v in wealth.items()})

if __name__=='__main__':main()
