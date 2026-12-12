"""Publish a separate pre-outcome basis challenger, never edit prior issues.
The read-only child stops on the original issue receipts, not the current tail.
Only complete pre-window, byte-verified cloud generations qualify for scoring.
"""
from pathlib import Path
import datetime as dt
import hashlib
import subprocess
import json
import sys
import time


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def submit(root,path,deadline):
    key=root+'/'+path.name
    subprocess.run(['gcloud','storage','cp','--no-clobber',str(path),key],check=True,timeout=30)
    meta=json.loads(subprocess.check_output(['gcloud','storage','objects','describe',key,'--format=json'],timeout=30))
    raw=subprocess.check_output(['gcloud','storage','cat',key+'#'+meta['generation']],timeout=30)
    if raw!=path.read_bytes():raise ValueError('changed generation')
    t=dt.datetime.fromisoformat(meta['creation_time']).timestamp()
    if int(t)+1>deadline:raise ValueError('late publication')
    return [meta['generation'],meta['creation_time'],sha(path)]

def run(prefix,first):
    source=Path('o1645')
    program=source/'plan.json'; p=json.loads(program.read_bytes()); d=Path('basis')
    command=Path('challenger'); config=d/'registration.json'
    step=p['period_s'];prior=first-step
    if (first-p['start_s'])%step or time.time()>=prior-p['average_s']:raise ValueError('not pre-window registration')
    d.mkdir();
    plan=dict(plan=sha(program),binary=sha(command),transport=sha(Path(__file__)),first_close_s=first,period_s=step,pairs=2048,seed=901,
        target='Equal-role marginal binary log loss and Brier, original three forecasts vs Kraken opening-window basis-corrected diffusion. Joint target: one ranked probability score per simultaneous number of No results, shared vs independent with the same basis-corrected marginals. All cumulative thresholds 0 through N−1, mean squared CDF error. Observation clock: original immutable issue prefixes; publication before start of terminal fixing window. Missing, late, graded and unsynchronized cases reported separately, never imputed.',
        operator='Use the mean Kraken touch midpoint in the opening reference window as the effective threshold. Keep the original diffusion variance and observation weights. Shared standard normals load the contemporaneous return increments divided by the final spot spread; independent unit noise per series. No cross-venue settlement identity asserted.')
    config.write_text(json.dumps(plan,sort_keys=True));print('PLAN',submit(prefix,config,prior-p['average_s']),flush=True)
    end=first
    while not (d/'STOP').exists():
        path=source/f'issue-{end}.json';deadline=end-p['average_s']
        if not path.is_file() and time.time()<deadline:
            time.sleep(min(2,max(0,deadline-time.time())));continue
        try:
            if time.time()>=deadline:raise ValueError('issue absent by deadline')
            if sha(command)!=plan['binary'] or sha(program)!=plan['plan']:raise ValueError('changed program')
            data=subprocess.check_output(['./challenger','basis',str(source/'tape'),str(program),str(end),str(plan['pairs']),str(plan['seed'])],timeout=max(1,deadline-time.time()))
            issue=json.loads(path.read_bytes());forecasts=json.loads(data)
            for row in forecasts['forecasts']:
                if issue['roles'][row['role']]['digest']!=row['issue']:raise ValueError('different issue')
            dest=d/f'forecast-{end}.json'
            with dest.open('xb') as f:f.write(data)
            print('ISSUED',end,submit(prefix,dest,deadline),flush=True)
        except (OSError,ValueError,KeyError,subprocess.SubprocessError) as err:
            print('FAIL',end,str(err),time.time_ns(),flush=True)
        end+=step

if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
