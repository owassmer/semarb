"""Audit the labeled subset without relying on the training engine's joins.
Usage: python3 zs_verify_factor_clocks.py ./clock-audit TAPE RUN_DIR
"""
import json
import math
import statistics
import subprocess
import sys
import uuid
from fractions import Fraction as Q
from pathlib import Path

binary,tape,run=sys.argv[1:]
run=Path(run)
issues={}
matches=[]
seqs=set()
for obs in map(json.loads,(run/'observations.jsonl').open()):
    key=(obs.get('request',obs.get('trial')),tuple(obs['parent'][1]))
    if 'request' in obs:
        assert key not in issues
        issues[key]=obs
    else:
        issue=issues.pop(key)
        assert issue['parent']==obs['parent']
        matches.append((issue,obs))
        seqs.update([issue['request'],obs['print'],*issue['books']])
raw=subprocess.check_output([binary,tape],input=''.join(f'{s}\n' for s in sorted(seqs)),text=True)
clocks={int(row[0]):row[1:] for row in map(str.split,raw.splitlines())}
assert set(clocks)==seqs
rows=[]
plan=json.load((run/'plan.json').open())
labels=['midpoints','independent','joint','print_mean']
for r,t in matches:
    create,wall,mono,send,native=map(int,clocks[r['request']]);assert create in (16,21)
    tr=clocks[t['print']];tag,end_wall,end_mono,end_send,event=int(tr[0]),*map(int,tr[1:5]);assert tag==4
    assert bytes(t['parent'][1]).decode()==tr[8] and Q(t['price'])*10000==int(tr[5]) and Q(t['qty'])*100==int(tr[6]) and uuid.UUID(t['trade_id']).hex==tr[7]
    book_times=[]
    for s in r['books']:
        kind,bw,bm,bs,_=map(int,clocks[s]);assert kind in (1,2,3) and s<r['request']
        book_times.append((bw,bm,bs))
    assert native<=send+1_000_000 and event<=end_send+1_000_000
    assert mono<=r['mono_ns'] and wall<=r['wall_ns'] and end_mono-r['mono_ns']==t['lag_ns']
    assert plan['observation_delay_ns']<t['lag_ns']<plan['follow_seconds']*10**9
    assert all(w<=r['wall_ns'] and m<=r['mono_ns'] for w,m,s in book_times)
    rows.append(dict(seq=r['request'],event_after_receipt_ms=(event-r['wall_ns'])/1e6,event_after_request_ms=(event-native)/1e6,
                     sequence_lag_ns=t['lag_ns'],clock_lag_ns=end_mono-mono,late_book=any(m>mono for w,m,s in book_times),
                     in_order=all(m<=mono and w<=wall and s<=send for w,m,s in book_times),driver=bool(r['sources']),
                     shared=r['factors']>0,errors=[(float(Q(t['price']))-r[k])**2 for k in labels]))
print('matched',len(rows),'not after request',sum(r['event_after_request_ms']<=0 for r in rows),'not after receipt',sum(r['event_after_receipt_ms']<=0 for r in rows),'book after receipt',sum(r['late_book'] for r in rows),'clock differences',sum(r['clock_lag_ns']!=r['sequence_lag_ns']for r in rows))
print('models',labels)
for name,group in [('all',rows),('event later than receipt', [r for r in rows if r['event_after_receipt_ms']>0]),('all clocks ordered',[r for r in rows if r['in_order'] and r['event_after_receipt_ms']>0]),('shared',[r for r in rows if r['shared']]),('driver',[r for r in rows if r['driver']]),('after pilot',[r for r in rows if r['seq']>=2177857])]:
    if group:print(name,len(group),'shared',sum(r['shared']for r in group),'min_delta_ms',min(r['event_after_receipt_ms'] for r in group),'rmse_cents',[100*math.sqrt(statistics.mean(x)) for x in zip(*(r['errors'] for r in group))])
report=json.load((run/'report.json').open())
assert len(rows)==report['matched']==report['conditional_combo_print']['n']
assert math.isclose(sum(r['errors'][3] for r in rows),report['conditional_combo_print']['sse'])
assert math.isclose(sum(r['errors'][2] for r in rows),report['conditional_combo_print']['baseline_sse'])
assert all(r['event_after_receipt_ms']>0 for r in rows), 'trade not strictly after decision time'
