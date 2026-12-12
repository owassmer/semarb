"""Independent audit of the adaptive competitor. Verify specific GCS object
versions and reconstruct the fit and the worst compatible grade directly from
paired score differences, not from the producer's gradient update.

Run inside the public trial workspace, with both scripts in the same path:
python3 ../zs_incremental_check.py PARENT_PREFIX
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
import datetime as dt
import json
import subprocess
import sys


def sha(b):return sha256(b).hexdigest()


def score(pairs,a,completion):
    if not pairs:return Q(0)
    delta=Q(0)
    for (key,m,s) in pairs:
        q=m+a*(s-m)
        cases=[completion[key]] if key in completion else [Q(0),Q(1)]
        delta+=min((m-y)**2-(q-y)**2 for y in cases)
    return delta/len(pairs)


def check(root):
    folder=Path('incremental-v1')
    def verify(path,deadline,local=None):
        url=root+'/'+str(path)
        def read(*args):return subprocess.check_output(['gcloud','storage',*args],timeout=30)
        meta=json.loads(read('objects','describe',url,'--raw','--format=json'))
        gen=str(meta['generation']);b=read('cat',url+'#'+gen)
        assert b==(local or path).read_bytes()
        created=dt.datetime.fromisoformat(meta['timeCreated']).timestamp();assert created<deadline
        return json.loads(b),[str(path),gen,sha(b)],created
    registration=folder/'registration.json'
    first=json.loads(registration.read_bytes())['first']
    plan,_,registered=verify(registration,first-960)
    assert plan['program']==sha(Path(__file__).with_name('zs_incremental_value.py').read_bytes())
    _,a,_=verify(Path('plan.json'),registered,Path('p1815/plan.json'))
    query,b,_=verify(Path('surface-v1/query.json'),registered,Path('surface/query.json'))
    assert [a,b]==plan['inputs']
    # Recover the two polynomial coefficients by direct evaluation. No
    # choosing the completion separately for the reference and the candidate.
    gains={Q(1):Q(0),Q(1,2):Q(1,64)}
    prior=None;wealth=Q(1);crossing=None;end=query['first_close_s'];prior_time=registered
    while True:
        history=folder/f'history-{end}.json';commit=folder/f'issue-{end}.json';trial=end>=first
        if not history.exists() and not commit.exists():break
        deadline=end-60 if trial else first-245
        market,mref,mt=verify(Path(commit.name),end-60,Path('p1815')/commit.name)
        source,sref,st=verify(Path(f'surface-v1/forecast-{end}.json'),end-225,Path(f'surface/forecast-{end}.json'))
        assert source['close']==market['close']==end and st<mt
        pairs=[]
        for name in plan['roles']:
            m=market['roles'][name];s=source['forecasts'][name]
            if 'error' in m or 'error' in s:continue
            assert m['tape']==source['tape'] and m['seq']>=source['cut']
            p=Q(m['manifest']['calibration']['hypotheses'][0]['vertices'][0][1]);u,v=s['prices']
            pairs.append((m['digest'],p,(Q(u['p'])+Q(v['p']))/2))
        curvature=4*gains[Q(1,2)]-2*gains[Q(1)]
        assert curvature>0
        weight=max(Q(0),min(Q(1),(gains[Q(1)]+curvature)/(2*curvature)))
        if trial:
            packet,_,posted=verify(commit,deadline)
            assert packet['prior']==prior and packet['inputs']==[mref,sref] and max(prior_time,mt)<posted
            assert Q(packet['weight'])==weight and len(packet['blend'])==len(pairs)
            actual={row[0]:Q(packet['blend'][role]) for role,row in packet['roles'].items()}
            assert actual=={k:m+weight*(s-m) for k,m,s in pairs}
            print('commit',end,len(pairs),float(weight),posted,flush=True)
        if not history.exists():break
        result,newref,when=verify(history,end+655 if trial else first-245)
        assert result['prior']==prior and result['issued']==[mref,sref] and result['trial']==trial
        prior=newref;prior_time=when
        grades={}
        if result['labels'] is not None:
            name=Path(f'grades-{end}.json');doc,ref,_=verify(name,end+360,Path('p1815')/name)
            assert ref==result['labels']
            for g in doc['grades']:
                [[seq,q]]=g['finals'];assert g['seq']<g['first']<=seq<doc['cut']
                grades[g['digest']]=Q(q)
        for a in gains:gains[a]+=score(pairs,a,grades)
        delta=score(pairs,weight,grades);bad=score(pairs,weight,{})
        factor=1-delta/(2*bad) if bad else Q(1)
        raw=result['score'];assert Q(raw['worst_improvement'])==delta and Q(raw['downside'])==-bad and Q(raw['factor'])==factor
        assert raw['missing']==sum(key not in grades for key,_,_ in pairs)
        if trial:
            wealth*=factor
            if crossing is None and wealth>=20:crossing=end
        assert result['crossing']==crossing
        # Exhaust all joint completions on this seven-role real-data control.
        if len(pairs)==7:
            assert min(score(pairs,weight,dict(zip((k for k,_,_ in pairs),y))) for y in product([0,1],repeat=len(pairs)))==bad
        print('score',end,'live' if trial else 'train',float(delta),float(factor),float(wealth),flush=True)
        end+=900


if __name__=='__main__':check(sys.argv[1].rstrip('/'))
