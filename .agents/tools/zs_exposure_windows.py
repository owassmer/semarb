"""What had disappeared from view before the next dual-priced request?
Join original RFQ IDs by physical cut. A batch with multiple children and no
child ordinal in the forecast trace is not a set of independently matched
quotes. Preserve such exposures as ambiguity, never as an invented fill.

python3 zs_exposure_windows.py RUN prefix.bin lifetime.csv firsts.csv
Use zstar rfq and zstar openings at the same origin and follow-up horizon.
"""
from collections import Counter,defaultdict
import csv
import json
import mmap
from pathlib import Path
import statistics
import struct
import sys


def measure(root,clock_path,lifetime,openings):
    with clock_path.open('rb') as f: clock=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
    def stamp(s):return struct.unpack_from('<4Q',clock,32*s)
    plans=json.loads((root/'plan.json').read_bytes()); delay=plans['observation_delay_ns']
    first={}; common={}; exposure={};jobs=[];components={};missing=set()
    for line in (root/'source.jsonl').open():
        x=json.loads(line)
        if x['fixings']==0:continue
        parent=bytes(x['parent'][1]);s=x['request']
        if parent not in first:
            first[parent]=s
            components[parent]={leg[0] for leg in x['legs'] if leg[2] is None}
            if 'refused' in x['book']:missing.add(parent)
        if 'refused' not in x['book']:common.setdefault(parent,s)
        exposure[s]=None
    for line in (root/'observations.jsonl').open():
        x=json.loads(line)
        if 'request' in x:jobs.append((x['request'],x['rfq']))
    selected={s for s,_ in jobs}.union(exposure)
    ids=defaultdict(set);counts=Counter();seen=Counter();gone={};bucket=Counter()
    with lifetime.open() as f:
        for r in csv.DictReader(f):
            key=r['id'];seq=int(r['cut']);kind=r['action'];counts[kind]+=1
            if kind=='create':
                if seq in selected:
                    ids[seq].add(key);seen[key]+=1
                    assert stamp(seq)[1]==int(r['mono_ns'])
            else:
                assert kind=='delete'
                if key in seen:
                    assert stamp(seq)[1]==int(r['mono_ns'])
                    gone.setdefault(key,seq)
    assert set(ids)==selected
    def classify(jobs):
        label=Counter();dur=[]
        for s,rfq in jobs:
            assert rfq in ids[s]
            if seen[rfq]!=1:label['multiple creations']+=1;continue
            if rfq not in gone:label['no later deletion observed']+=1;continue
            end=gone[rfq];assert end>s
            diff=stamp(end)[1]-stamp(s)[3]
            label['later deletion observed']+=1;dur.append(diff)
            if diff<=0:label['by earliest prefix']+=1
            if diff<=delay:label['by prefix + test delay']+=1
        dur.sort()
        print(len(jobs),dict(label),'delete receipt minus creation prefix p10/median/p90 ms',
              [dur[(len(dur)*p+99)//100-1]/1e6 for p in (10,50,90)] if dur else [])
    print('all RFQ observations',dict(counts));print('priced book trials:');classify(jobs)
    unique=[(s,next(iter(ids[s]))) for s in first.values() if len(ids[s])==1]
    print('source first parents single ID:',len(unique),'batch ambiguous',len(first)-len(unique));classify(unique)
    elapsed=[]
    for parent,s in first.items():
        if parent not in common:bucket['no dual-priced request']+=1;continue
        t=common[parent];assert t>=s
        if t==s:bucket['dual at first price']+=1;continue
        elapsed.append((stamp(t)[3]-stamp(s)[3])/1e6)
        if len(ids[s])!=1:bucket['multiple batch IDs']+=1;continue
        k,=ids[s]
        if seen[k]!=1:bucket['multiple creations']+=1;continue
        if k not in gone:bucket['censored']+=1;continue
        if gone[k]<t:bucket['first deletion sequenced before dual']+=1
        else:bucket['first deletion not yet sequenced at dual']+=1
    assert sum(bucket.values())==len(first)
    print('request sequence',dict(bucket),'later dual-priced',len(elapsed),'median gap ms',statistics.median(elapsed) if elapsed else None)
    # First snapshot is necessary, not sufficient, for a usable executable
    # book. No assumptions about spread, depth, price alignment or freshness.
    first_book={};universe=set().union(*components.values())
    with openings.open() as f:
        for row in csv.DictReader(f):
            if row['registry']=='kalshi market' and row['code'] in universe and row['snapshot_cut']:
                assert row['code'] not in first_book
                b=int(row['snapshot_cut']);assert stamp(b)[1]==int(row['snapshot_mono_ns'])
                first_book[row['code']]=b
    print('first snapshots',len(first_book),'of',len(universe))
    race=Counter();gaps=[];delays=[];receipt_order=Counter()
    for parent,s in first.items():
        if parent not in missing:
            assert all(first_book[k]<=s for k in components[parent]);continue
        if len(ids[s])!=1:race['ambiguous batch']+=1;continue
        k,=ids[s]
        if seen[k]!=1:race['multiple creations']+=1;continue
        if k not in gone:race['no later deletion observed']+=1;continue
        if components[parent]-first_book.keys():race['deleted, snapshot absent through horizon']+=1;continue
        b=max(first_book[t] for t in components[parent]);end=gone[k]
        if b<s:race['first snapshots before issue but unusable']+=1;continue
        gaps.append((stamp(b)[3]-stamp(s)[3])/1e6)
        if end<b:
            race['deleted before last first snapshot']+=1
            receipt_order['deletion stamped earlier' if stamp(end)[1]<stamp(b)[1] else 'sequence only']+=1
            delays.append((stamp(b)[3]-stamp(end)[3])/1e6)
        else:race['last first snapshot before deletion']+=1
    assert sum(race.values())==len(missing)
    print('snapshot race',dict(race),dict(receipt_order),'median prefix gap from issue / deletion ms',
          statistics.median(gaps) if gaps else None,statistics.median(delays) if delays else None)
    print('Receipt ordering only. A deletion is neither an acceptance nor a rejection. A snapshot does not establish a tradable hedge.')


if __name__=='__main__':measure(*map(Path,sys.argv[1:]))
