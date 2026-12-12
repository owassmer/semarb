"""Commit an independent same-source forecast BEFORE even collecting the
subject markets. Compare forecasts on equal outcomes, report different leads
and all missing roles. Does not change the tape, issuer, plan or its grades.
Run from the action workspace: python3 zs_forward_surface.py BUCKET FIRST_CLOSE
"""
import json
from pathlib import Path
import subprocess
import sys
import time
from zs_forward_basis import sha,submit


def launch(prefix, first):
    tape=Path('p1815'); directory=Path('surface'); binary=Path('surface-issuer')
    parent=tape/'plan.json'; p=json.loads(parent.read_bytes()); step=p['period_s']
    before=first-step-p['average_s']
    if (first-p['start_s'])%step or time.time()>=before:raise ValueError('not pre-reference')
    query=dict(first_close_s=first,period_s=step,lead_s=245,
               fixing_offsets_s=list(range(p['average_s'],0,-1)),min_span_s=40,max_gap_s=20,
               lookbacks_s=[300,60],roles=[dict(id=r['id'],publisher=r['publisher'],
               source=r['source'],channel='rest/ticker') for r in p['roles']])
    directory.mkdir(); plan=directory/'query.json';plan.write_text(json.dumps(query,sort_keys=True))
    register=dict(query=sha(plan),parent=sha(parent),binary=sha(binary),transport=sha(Path(__file__)),
                  target='Equal-role binary Brier per named calendar block. Compare 300s vs 60s innovation rate under identical 245s lead, Kraken same-source opening reference versus final minute. All scheduled roles irrespective of book. Report market (later ~180s lead) separately where both sides exist. No attribution of absence to zero or imputed midpoint. The proxy is not the benchmark.',
                  deadline_lead=p['lead_s']+45)
    protocol=directory/'registration.json';protocol.write_text(json.dumps(register,sort_keys=True))
    for path in (plan,protocol):print('register',path,submit(prefix,path,before),flush=True)
    end=first
    while not (directory/'STOP').exists():
        begin=end-query['lead_s'];deadline=end-register['deadline_lead']
        if time.time()<begin:
            time.sleep(min(2,begin-time.time()) if begin-time.time()>0.01 else .01);continue
        try:
            if time.time()>=deadline:raise ValueError('missed deadline')
            if sha(binary)!=register['binary'] or sha(plan)!=register['query'] or sha(parent)!=register['parent']:
                raise ValueError('changed experiment')
            while True:
                job=subprocess.run(['./'+str(binary),'source',str(tape/'tape'),str(plan),str(end)],
                                   capture_output=True,timeout=max(.1,deadline-time.time()))
                if not job.returncode:break
                if job.stderr.strip()!=b'zstar: source watermark not reached' or time.time()>=deadline:
                    raise ValueError(job.stderr.decode())
                time.sleep(.5)
            path=directory/f'forecast-{end}.json'
            with path.open('xb') as f:f.write(job.stdout)
            print('forecast',end,submit(prefix,path,deadline),flush=True)
        except (OSError,ValueError,subprocess.SubprocessError) as e:
            print('FAIL',end,str(e),time.time_ns(),flush=True)
        end+=step


if __name__=='__main__':launch(sys.argv[1],int(sys.argv[2]))
