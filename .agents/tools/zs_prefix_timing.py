"""What had happened by the earliest possible receipt of a complete prefix?
For an exported subsequence this is only a lower bound even on the original
prefix, never a measured decision time. No reordering or clock substitution.
Usage: python3 zs_prefix_timing.py observed.tsv prefix.bin RUN
"""
from collections import Counter,defaultdict
from fractions import Fraction as F
import json
import mmap
from pathlib import Path
import struct
import sys


def run(events,clocks,root):
    report=json.loads((root/'report.json').read_bytes());plan=json.loads((root/'plan.json').read_bytes())
    with clocks.open('rb') as f: stamps=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
    assert len(stamps)%32==0
    def at(i):return struct.unpack_from('<4Q',stamps,32*i)
    total=len(stamps)//32; first=at(plan['start_cut'])[1]
    stop=first+plan['exposure_seconds']*10**9
    end=stop+plan['follow_seconds']*10**9
    delay=plan['observation_delay_ns']
    all_counts=Counter();trades={};sources={};bad=[];distributions=defaultdict(list)
    def record(name,seq):
        wall,mono,w,m=at(seq);distributions[name].append(m-mono)
        if abs((w-wall)-(m-mono))>10**6:all_counts['discordant_by_over_ms']+=1
        if m>=stop:all_counts[name+'_past_exposure']+=1
    with events.open() as stream:
        for line in stream:
            seq,tag,wall,mono,sent,t=map(int,line.split()[:6]);sw,sm,hw,hm=at(seq)
            assert (sw,sm)==(wall,mono) and hw>=sw and hm>=sm
            if tag==4:trades[seq]=t
            elif tag in (32,33):sources[seq]=line.split()[7]
            elif tag in (16,21):
                if mono<stop:record('request_frames',seq)
                if mono<stop and seq>=report['exclusive_cut']:all_counts['early_break']+=1
    assert report['exclusive_cut']<=total
    by_parent={};eligible=[];impossible=[];referenced=set()
    with (root/'observations.jsonl').open() as stream:
        for row in map(json.loads,stream):
            parent=bytes(row['parent'][1])
            if 'request' in row:
                seq=row['request'];stamp=at(seq);record('priced_trials',seq)
                # View::advance_clock takes prefix maxima of the projection.
                # Compare them with both raw clocks and the *larger* all-frame prefix.
                a,b=row['wall_ns'],row['mono_ns']
                assert stamp[0]<=a<=stamp[2] and stamp[1]<=b<=stamp[3]
                distributions['book_projection_to_all'].append(stamp[3]-b)
                by_parent[parent]=(seq,(a,b,stamp[2],stamp[3]),row['print_mean'],row['midpoints'])
                if any(at(j)[0]>a or at(j)[1]>b for j in row['books']):all_counts['earlier_book_with_later_clock']+=1
                if row['oldest_ns']+(stamp[3]-b)>plan['max_age_ns']:all_counts['stale_at_prefix']+=1
                continue
            seq,(w,m,wall,mono),pred,ref=by_parent.pop(parent)
            t=row['print'];t_wall,t_mono,_,_=at(t);native=trades[t]
            assert t>seq==row['trial'] and native>w+delay and t_mono>m+delay
            record('matched',seq)
            if native<=wall:all_counts['native_trade_already_occurred']+=1
            if t_mono<=mono or t_wall<=wall:all_counts['trade_receipt_already_occurred']+=1
            if native<=wall+delay or t_mono<=mono+delay or t_wall<=wall+delay:target=impossible
            else:target=eligible
            price=float(F(row['price']));target.append([(pred-price)**2,(ref-price)**2]);referenced.add(t)
    targets={x['listing'][1]:x['fixing'] for x in plan['drivers'] if 'fixing' in x}
    with (root/'source.jsonl').open() as stream:
        for x in map(json.loads,stream):
            if not x['fixings']:continue
            seq=x['request'];record('source',seq);wall,mono,hw,hm=at(seq)
            assert wall<=x['wall_ns']<=hw
            distributions['source_projection_to_all_wall'].append(hw-x['wall_ns'])
            latest={sources[j]:j for j in x['sources']}
            assert len(latest)==x['fixings']
            if any(hw-at(j)[0]>plan['max_age_ns'] for j in latest.values()):all_counts['source_stale_at_prefix']+=1
            for market,yes,grade in x['legs']:
                if grade is None:
                    samples=targets[market]['samples_ns']
                    if hw>=samples[-1]:bad.append(seq);break
    assert len(eligible)+len(impossible)==len(referenced)==report['matched']
    print('all',total,'first',first,'end',end,'report cut',report['exclusive_cut'],'at cut',at(report['exclusive_cut']))
    print('earliest availability',dict(all_counts),'past last sample at prefix',len(bad))
    for name,deltas in distributions.items():
        deltas.sort();print(name,len(deltas),'nonzero',sum(x>0 for x in deltas),'10ms',sum(x>=10**7 for x in deltas),'1s',sum(x>=10**9 for x in deltas),'p50/99/99.9/max ms',[deltas[(len(deltas)*q+999)//1000-1]/1e6 for q in (500,990,999,1000)])
    for name,sample in [('not ruled out by prefix+delay',eligible),('ruled out',impossible)]:
        print(name,len(sample),'RMSE cents learned, raw',[(sum(col)/len(col))**.5*100 for col in zip(*sample)])


if __name__=='__main__':run(*map(Path,sys.argv[1:]))
