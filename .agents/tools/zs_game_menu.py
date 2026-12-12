"""Bind the observed request universe to the issuer's dated game graph.
Only public leg names matched by exact event membership go to the venue.
No inference from initials in tickers, invented event links or traded subsets.

python3 zs_game_menu.py SPORT_HISTORY PUBLIC_MENU.jsonl DIRECTORY ISSUER_ARCHIVE
"""
from collections import Counter, defaultdict
import datetime as dt
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time
from zs_intervention_sources import get
from zs_surface_labels import fetch


def archived(root,kind):
    pages=[]
    for index in sorted((root/kind).glob('*.idx.jsonl')):
        pages+=list(map(json.loads,index.open()))
        with open(str(index).replace('.idx.jsonl','.gz'),'rb') as f:
            for entry in map(json.loads,index.open()):
                assert f.tell()==entry['offset'] and entry['status']==200
                raw=gzip.decompress(f.read(entry['length']))
                assert hashlib.sha256(raw).hexdigest()==entry['sha256']
                doc=json.loads(raw)
                assert (doc.get('cursor') or '')==(entry.get('next') or '')
                for row in doc[kind]:yield row,entry
    assert [v['page'] for v in pages]==list(range(1,len(pages)+1)) and not pages[-1].get('next')


def targets(root,kind):
    for row,meta in archived(root,kind):
        if row['details'].get('league')=='NBA':yield row,meta['sha256']


def bind(history,tape,root,issuer):
    root.mkdir(exist_ok=True)
    manifest=json.loads((history/'manifest.json').read_bytes())
    starts={dt.datetime.fromisoformat(e['start']) for e in manifest['games'].values() if e['day']==manifest['target']}
    links=defaultdict(set);games={};people={}
    for row,digest in targets(issuer,'milestones'):
        if dt.datetime.fromisoformat(row['start_date']) not in starts:continue
        k=row['id'];assert k not in games
        # Membership changes as new markets are declared. Bind the current
        # version and keep its archived predecessor. Never grade from either.
        while time.time()%900<80 or 645<=time.time()%900<=800:time.sleep(2)
        body=get(root,'milestone-'+k+'.json','https://external-api.kalshi.com/trade-api/v2/milestones/'+k)
        current=json.loads(body)['milestone']
        assert current['id']==k and current['start_date']==row['start_date']
        assert current['details']['league']==row['details']['league']
        games[k]=[current,hashlib.sha256(body).hexdigest(),digest]
        for ev in set(current['primary_event_tickers']+current['related_event_tickers']):links[ev].add(k)
    for row,digest in targets(issuer,'structured_targets'):
        assert row['id'] not in people
        people[row['id']]=[row,digest]
    print('schedule',len(games),'games',len(links),'event links',len(people),'targets',flush=True)
    assert games and people and links
    assert all(len(v)==1 for v in links.values())
    names=set();parents={};totals=Counter();cut=None
    for line in tape.open():
        x=json.loads(line);totals['rows']+=1
        assert x['registry']=='kalshi market'
        if cut is not None:assert cut<(x['seq'],x['ordinal'])
        cut=x['seq'],x['ordinal']
        if not x.get('legs') or x.get('misses') is None:
            totals['absent specification']+=1;continue
        eligible=[event in links for event,_,_,_ in x['legs']]
        if not all(eligible):
            totals['mixed' if any(eligible) else 'outside slate']+=1;continue
        totals['all slate']+=1
        legs=sorted(x['legs']);key=x['parent'];definition=[legs,x['misses']]
        if key in parents:
            if parents[key]['definition']!=definition:raise ValueError(('changed selection',key))
            parents[key]['requests']+=1
        else:parents[key]=dict(definition=definition,first=cut,requests=1)
        names.update(k for _,k,_,_ in legs)
    print('census',totals,'parents',len(parents),'distinct children',len(names),flush=True)
    assert sum(v for k,v in totals.items() if k!='rows')==totals['rows']
    assert names
    for name,content in [('targets',people),('games',games),('parents',parents),('children',sorted(names)),('census',dict(totals))]:
        path=root/(name+'.json');payload=json.dumps(content,separators=(',',':'),sort_keys=True).encode()
        if path.exists():assert path.read_bytes()==payload
        else:
            with path.open('xb') as stream:stream.write(payload)
        print(name,hashlib.sha256(payload).hexdigest(),flush=True)
    fetch(root/'children.json',root/'declarations')


if __name__=='__main__':bind(*map(Path,sys.argv[1:]))
