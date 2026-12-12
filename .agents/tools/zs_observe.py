"""Public-only transport for zstar observe. No keys or order authority.

Run from an empty experiment directory with a precommitted plan.json and
receiver. The issuer consumes only the canonical tape. Calls without a timely
receipt count as failures, never predictions. STOP requests a clean seal.
"""
from concurrent.futures import ThreadPoolExecutor
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from urllib.parse import urlencode,quote
from urllib.request import urlopen

BASE='https://external-api.kalshi.com/trade-api/v2/markets'
SPOT='https://api.kraken.com/0/public/Ticker'
NS=10**9
plan=json.load(open('plan.json'))
roles=plan['roles']
step=plan['period_s']
bucket=sys.argv[1].rstrip('/')
start=plan['start_s']
assert time.time()<start
raw=Path('receipts');raw.mkdir()

def save(path,obj):
    with path.open('x') as out:
        json.dump(obj,out,separators=(',',':'));out.flush();os.fsync(out.fileno())

def upload(path):
    subprocess.run(['gcloud','storage','cp','--no-clobber',str(path),bucket+'/'+path.name],check=True,timeout=45)
    print('published',path.name,time.time_ns(),flush=True)

upload(Path('plan.json'))
assert time.time()<start
receiver=subprocess.Popen(['./receiver','tape'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
assert receiver.stdout.readline().strip()=='ready'
ledger=open('gets.jsonl','x')
# The issuing lane never computes historical exact logarithms or waits for
# grading/upload. Each reader owns its cursor; only the receiver writes tape.
workers={}
grading=ThreadPoolExecutor(max_workers=1)
backlog=[]

def get(url,origin,channel):
    sent=time.time_ns()
    try:
        with urlopen(url,timeout=6) as response:body=response.read()
    except OSError as e:
        print('transport',sent,url,str(e),flush=True);return None
    received=time.time_ns()
    doc=json.loads(body)
    if doc.get('error'):
        print('venue error',sent,doc['error'],flush=True);return None
    p=raw/f'{sent}.json';p.write_bytes(body)
    print(origin,channel,p,sep='\t',file=receiver.stdin,flush=True)
    seq,recorded=map(int,receiver.stdout.readline().split())
    data=dict(path=str(p),seq=seq,sent=sent,received=received,recorded=recorded,url=url,sha256=hashlib.sha256(body).hexdigest())
    print(json.dumps(data),file=ledger,flush=True)
    return doc

def request(cmd):
    lane='grade' if cmd['kind']=='advance' else 'issue'
    worker=workers.get(lane)
    if worker is None:
        worker=subprocess.Popen(['./observation-issuer','observe','tape','plan.json'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        workers[lane]=worker
    elif worker.poll() is not None:
        raise RuntimeError('cursor exited: '+lane)
    print(json.dumps(cmd),file=worker.stdin,flush=True)
    line=worker.stdout.readline()
    if not line:raise RuntimeError('observer exited')
    return json.loads(line)

def source():
    symbols=','.join(r['source'][1] for r in roles)
    return get(SPOT+'?'+urlencode(dict(pair=symbols)),'kraken','rest/ticker')

def collect(role,close):
    ticker=role['series'];cursor='';seen=set();found=[]
    while True:
        if cursor in seen:raise ValueError('market cursor loop')
        seen.add(cursor)
        params=dict(series_ticker=ticker,status='open')
        if cursor:params['cursor']=cursor
        page=get(BASE+'?'+urlencode(params),'kalshi','rest/markets')
        if page is None:return None
        for item in page['markets']:
            if int(dt.datetime.fromisoformat(item['close_time'].replace('Z','+00:00')).timestamp())==close:found.append(item)
        cursor=page['cursor']
        if not cursor:break
    if len(found)!=1 or found[0]['status']!='active' or found[0].get('result'):return None
    return found[0]['ticker']

def batch(close):
    result=dict(close=close,scheduled=close-plan['lead_s'],roles={})
    symbols={}
    for r in roles:
        symbols[r['id']]=collect(r,close)
    # Trigger cold catchup before reading any book, not on the issuance path.
    if Path('observation-issuer').is_file():
        ready=request({'kind':'sync'})
        if 'error' in ready:raise ValueError(ready['error'])
        print('preflight',ready,flush=True)
    while time.time()<close-plan['lead_s']:
        if close-plan['lead_s']-time.time()>4:source()
        time.sleep(max(0,min(5,close-plan['lead_s']-time.time())))
    for r in roles:
        ticker=symbols[r['id']]
        if ticker is None:continue
        doc=get(BASE+'/'+quote(ticker,safe='')+'/orderbook','kalshi','rest/orderbook:'+ticker)
        if doc is None:symbols[r['id']]=None
    source()
    for role,ticker in symbols.items():
        if ticker is None:entry={'error':'missing unique declaration or book'}
        elif time.time()>=close-plan['lead_s']+plan['issue_grace_s']:entry={'error':'issuance window expired'}
        elif not Path('observation-issuer').is_file():entry={'error':'no issuer'}
        else:
            try:entry=request(dict(kind='issue',role=role,ticker=ticker,close_ns=close*NS))
            except (OSError,RuntimeError,ValueError) as e:entry=dict(error=str(e))
        result['roles'][role]=entry
        print('receipt',close,role,entry.get('seq'),entry.get('error'),time.time_ns(),flush=True)
    path=Path(f'issue-{close}.json');save(path,result)
    backlog.append(publishing.submit(upload,path))
    return {x for x in symbols.values() if x is not None}

def grade(pending):
    for ticker in sorted(pending):
        m=get(BASE+'/'+quote(ticker,safe=''),'kalshi','rest/markets')
        if m and m['market']['status'] in ('finalized','settled'):
            pending.remove(ticker)

def publish_grades(close):
    scores=request(dict(kind='advance'))
    if 'error' in scores:raise RuntimeError(scores['error'])
    print('graded',close,scores['cut'],len(scores['grades']),flush=True)
    path=Path(f'grades-{close}.json');save(path,scores);upload(path)

publishing=ThreadPoolExecutor(max_workers=1)
close=start+step
next_settlement=close+2
pending=set()
last_grade=0
sample=0
try:
    while not Path('STOP').exists():
        if shutil.disk_usage('.').free<16*1024**3:raise RuntimeError('disk reserve')
        for result in backlog[:]:
            if result.done():
                result.result();backlog.remove(result)
        now=time.time()
        if now>=close-plan['lead_s']-45:
            pending.update(batch(close));next_settlement=close+2;close+=step;continue
        if now>=next_settlement and pending and now>=last_grade+5:
            grade(pending);last_grade=time.time()
            if not pending and 'issue' in workers:
                backlog.append(grading.submit(publish_grades,close-step))
            continue
        if now>=sample:
            source();sample=time.time()+5
        time.sleep(.2)
finally:
    publishing.shutdown(wait=True);grading.shutdown(wait=True)
    for worker in workers.values():
        if worker.poll() is None:worker.stdin.close();worker.wait(timeout=30)
    ledger.close();receiver.stdin.close();receiver.wait(timeout=30)
    for result in backlog:result.result()
