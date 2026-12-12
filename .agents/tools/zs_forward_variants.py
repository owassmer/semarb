"""Additional pregame controls on the unmodified first declaration census.
No requests to an execution venue. Reuses original provider receipts for
identical grading clocks. No claims of predictions before RFQ arrival.

python3 zs_forward_variants.py register|follow PREFIX slate2|transfer1
"""
from collections import defaultdict
from pathlib import Path
import json
import statistics
import sys
import time
from zs_game_protocol import DIR,Store,read,digest,canonical,verify,score,checked,pair
from zs_weighted_check import check


def build(name,study,ev,prices):
    folder=Path(name)
    output={};held={};original=digest((DIR/'study.json').read_bytes());inputs={}
    if name=='slate2':
        evidence=read(folder/'evidence.json');model=read(folder/'study.json')
        assert bytes(model['evidence_sha256']).hex()==digest((folder/'evidence.json').read_bytes())
        assert all(evidence[k]==v for k,v in ev.items())
        relevance=evidence['relevance'];assert relevance['parent']==original
        assert relevance['program']==digest(Path(__file__).with_name('zs_relevance.py').read_bytes())
        assert model['requests']==study['requests'] and model['groups'].keys()==study['groups'].keys()
        for k,g in model['groups'].items():assert g['columns']==study['groups'][k]['columns']
        inputs={k:digest((folder/k).read_bytes()) for k in ('study.json','evidence.json','forecast.jsonl')}
        check(model,folder/'forecast.jsonl')
        for line in (folder/'forecast.jsonl').open():
            r=json.loads(line);key=r['id']
            assert key not in output
            output[key]=dict(r,independent_midpoint=prices[key]['independent_midpoint'])
        assert output.keys()==prices.keys()
        for k in output:held[k]=study['requests'][k]
    elif name=='transfer1':
        path=folder/'observations.jsonl';audit=read(folder/'audit.json');assert audit['study']==original
        check(study,path,prices)
        inputs={k:digest((folder/k).read_bytes()) for k in ('observations.jsonl','audit.json','receipt')}
        for line in path.open():
            r=json.loads(line);key=r['parent']
            if r['registered']:continue
            assert key not in prices and key not in output
            held[key]=dict(legs=r['legs'],misses=r['misses'])
            output[key]=dict(id=key,independent_midpoint=None,**{k:r[k] for k in ('joint','independent','conditional_product')})
        assert output
    else:raise ValueError(name)
    return output,held,inputs


def register(root,name):
    study,ev,_,prices=verify(root);folder=Path(name)
    deadline=min(g['start'] for g in ev['graph'].values());store=Store(root)
    out,requests,inputs=build(name,study,ev,prices)
    assert time.time_ns()<deadline*10**9
    spec=dict(target='Same physical three-class target and final box scores as slate1. Equal distinct parents, separate singles, one common slate. No exchange settlement or execution inference.',
              test=('Compare learned team history relevance with the original uniform forecast on exactly the same parent and single population. Paired three-category Brier and bounds over every unfinished target. Calendar-day kernel scores are training evidence only.' if name=='slate2' else
                    'Transfer the original frozen measurements, using only first exposures to new parent IDs with all legs on the original public panel in the postpublication 20:38–20:43 UTC slice. Compare joint and both independence controls. No claim of acquisition at the original request time.'),
              deadline=deadline,protocol=digest(Path(__file__).read_bytes()),
              parent=digest((DIR/'registration.json').read_bytes()),count=len(out),inputs=inputs,
              queries=digest(canonical(requests)))
    spec['publication']=store.publish(folder,'issued.json',out,deadline)
    print(name,'registered',store.publish(folder,'registration.json',spec,deadline),spec['count'],flush=True)


def differences(requests,ev,actual,base,candidate):
    marks={}
    from zs_game_scenarios import evaluate
    for key,r in ev['operators'].items():
        if r['group'] in actual:marks[key]=evaluate(r['op'],actual[r['group']])
    changes=defaultdict(list)
    for key,req in requests.items():
        seen=[k in marks for k,_ in req['legs']];y=None
        if all(seen):
            y=0 if any(marks[k] is None for k,_ in req['legs']) else 1+int(sum(marks[k]!=s for k,s in req['legs'])<=req['misses'])
        a=base[key]['joint'];b=candidate[key]['joint']
        d=[sum((v-u)*(v+u-2*(i==j)) for i,(u,v) in enumerate(zip(a,b,strict=True))) for j in ([0,1,2] if y is None else [y])]
        changes['single' if key in ev['operators'] else 'parent'].append((min(d),max(d)))
    return {k:[statistics.mean(col) for col in zip(*rows)] for k,rows in changes.items()}


def follow(root,name):
    study,ev,end,prices=verify(root);folder=Path(name);store=Store(root)
    deadline=min(g['start'] for g in ev['graph'].values())
    manifest,reg=store.read(folder/'registration.json',name+'/registration.json',deadline)
    posted,ref=store.read(folder/'issued.json',name+'/issued.json',deadline)
    out,requests,inputs=build(name,study,ev,prices)
    assert manifest['inputs']==inputs and posted==out and manifest['publication']==ref
    assert manifest['protocol']==digest(Path(__file__).read_bytes()) and manifest['parent']==digest((DIR/'registration.json').read_bytes())
    assert digest(canonical(requests))==manifest['queries']
    print(name,'verified',reg,ref,len(posted),flush=True)
    actual={};prior=-1;refs={}
    while not (folder/'STOP').exists():
        for path in sorted((DIR/'finals').glob('*.json.receipt')):
            key=path.name.split('-')[0]
            if key in actual:continue
            data=checked(path.with_suffix(''),read(path));assert data['header']['id']==key
            if data['header']['competitions'][0]['status']['type']['completed']:
                actual[key]=pair(data,ev['graph'][key]);refs[key]=digest(path.with_suffix('').read_bytes())
        if prior!=len(actual):
            report=score({'requests':requests},ev,posted,actual);report['receipts']=refs.copy()
            if name=='slate2':report['paired_minus_uniform']=differences(requests,ev,actual,prices,posted)
            print(name,'score',canonical(report).decode(),flush=True)
            (folder/f'grade-{time.time_ns()}.json').write_bytes(canonical(report));prior=len(actual)
        if prior==len(ev['graph']) or time.time()>end+48*3600+60:break
        time.sleep(30)


if __name__=='__main__':{'register':register,'follow':follow}[sys.argv[1]](*sys.argv[2:])
