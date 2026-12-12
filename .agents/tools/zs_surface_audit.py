"""Independently reproduce the source-only experiment without a tape reader.
Use raw public receipt clocks, closed generations and quadratic covariance.
Run in the workspace containing p1815/ and surface/: python3 zs_surface_audit.py PREFIX
"""
import datetime as dt
import hashlib
import json
import math
from pathlib import Path
import statistics
import subprocess
import sys
from urllib.parse import parse_qs,urlsplit

NS=10**9


def publish(prefix,path):
    key=prefix+'/'+path.name
    def read(*args):return subprocess.check_output(['gcloud','storage',*args])
    meta=json.loads(read('objects','describe',key,'--raw','--format=json'))
    raw=read('cat',key+'#'+str(meta['generation']))
    assert raw==path.read_bytes()
    return dt.datetime.fromisoformat(meta['timeCreated']).timestamp()


def run(prefix):
    directory=Path('surface'); parent=Path('p1815')
    plan=directory/'query.json';record=directory/'registration.json'
    q=json.loads(plan.read_bytes());protocol=json.loads(record.read_bytes())
    digest=lambda b:hashlib.sha256(b).hexdigest()
    assert digest(plan.read_bytes())==protocol['query'] and digest((parent/'plan.json').read_bytes())==protocol['parent']
    first=q['first_close_s'];window=q['period_s'];offs=q['fixing_offsets_s']
    assert max(publish(prefix,plan),publish(prefix,record))<first-window-max(offs)
    regimes={r['id']:r['series'] for r in json.loads((parent/'plan.json').read_bytes())['roles']}
    reads=[]
    for line in (parent/'gets.jsonl').open():
        r=json.loads(line);raw=(parent/r['path']).read_bytes();assert digest(raw)==r['sha256']
        r['body']=json.loads(raw);reads.append(r)
    for i,path in enumerate(sorted(directory.glob('forecast-*.json'))):
        f=json.loads(path.read_bytes());close=f['close'];posted=publish(prefix,path)
        assert f['plan']==protocol['query'] and first+i*window==close and close-protocol['deadline_lead']>posted
        cut=(close-q['lead_s'])*NS;assert f['before_ns']==cut
        assert {r['id'] for r in q['roles']}==f['forecasts'].keys()
        block=[]
        for role in q['roles']:
            key=role['id'];row=f['forecasts'][key]
            if 'error' in row:
                print(close,key,'miss',row['error']);continue
            symbol=role['source'][1];prices=[];market=[];opening=(close-window)*NS
            for read in reads:
                at=read['recorded'];d=read['body']
                if symbol in d.get('result',{}) and opening-max(offs)*NS<=at<cut:
                    b=d['result'][symbol];assert read['seq']<f['cut'] and read['received']<=at
                    prices.append((at,(float(b['a'][0])+float(b['b'][0]))/2,read['seq']))
                if parse_qs(urlsplit(read['url']).query).get('series_ticker')==[regimes[key]]:
                    for m in d.get('markets',[]):
                        if dt.datetime.fromisoformat(m['close_time']).timestamp()==close:
                            assert read['sent']/NS>posted and read['seq']>=f['cut'];market.append(m['ticker'])
            assert [x[2] for x in prices]==row['records']
            prev=[p for t,p,_ in prices if t<opening];ref=statistics.mean(prev)
            assert row['n']==len(prev) and abs(row['reference']-ref)<1e-8
            estimates=[]
            for estimate in row['prices']:
                last,x,_=prices[-1];look=estimate['window']*NS;sample=[v for v in prices if v[0]>=last-look]
                assert estimate['first_ns']==sample[0][0] and estimate['last_ns']==last
                rate=math.fsum((b[1]-a[1])**2 for a,b in zip(sample,sample[1:]))/(last-sample[0][0])
                V=math.fsum((close-max(j,k))*NS-last for j in offs for k in offs)*rate/len(offs)**2
                p=.5*math.erfc((ref-x)/math.sqrt(2*V))
                assert abs(estimate['p']-p)<1e-8 and math.isclose(estimate['variance'],V,rel_tol=1e-10)
                estimates.append(p)
            assert len(market)<=1
            finals=[r['body']['market'] for r in reads if r['body'].get('market',{}).get('ticker') in market and r['body']['market']['status'] in ('settled','finalized')]
            if not finals:print(close,key,'no final receipt');continue
            assert len({m['result'] for m in finals})==1 and finals[0]['result'] in ('yes','no')
            y=int(finals[0]['result']=='yes');assert float(finals[0]['settlement_value_dollars'])==y
            block.append([(v-y)**2 for v in estimates]);print(close,key,y,estimates)
        print('block',close,len(block),[statistics.mean(v) for v in zip(*block)])


if __name__=='__main__':run(sys.argv[1])
