"""Pin an issuer-independent historical panel, identified by official game IDs.
No betting lines or player props are read into features. Store original public
scoreboards and box scores separately from the contract evidence. ESPN's
publication is a measurement, not an official settlement determination.

python3 zs_game_history.py DIRECTORY 2026-12-12
"""
import datetime as dt
from hashlib import sha256
import json
from pathlib import Path
import sys
from zs_intervention_sources import get

BASE='https://site.api.espn.com/apis/site/v2/sports/basketball/nba/'


def collect(root, day):
    root.mkdir(exist_ok=True)
    def schedule(d):
        date=d.strftime('%Y%m%d')
        url=BASE+'scoreboard?dates='+date+'&limit=1000'
        page=json.loads(get(root,'board-'+date+'.json',url))
        if len(page['events'])==1000 or page.get('next') or page.get('cursor'):raise ValueError('incomplete schedule')
        return page
    day=dt.date.fromisoformat(day)
    latest=schedule(day)
    league,=latest['leagues'];season=league['season'];season_id=(season['year'],int(season['type']['type']))
    days=sorted({dt.date.fromisoformat(k.split('T')[0]) for k in league['calendar'] if k.split('T')[0]<=day.isoformat()})
    if day not in days:raise ValueError('no scheduled games for requested day')
    index={}
    for d in reversed(days):
        data=latest if d==day else schedule(d)
        for game in data['events']:
            k=game['id'];s=game['season']
            if (s['year'],s['type'])!=season_id:continue
            if k in index:raise ValueError('duplicate game')
            index[k]=dict(day=d.isoformat(),start=game['date'],name=game['shortName'],state=game['status']['type']['state'])
    for k,row in sorted(index.items(),key=lambda p:p[1]['start'],reverse=True):
        if row['state'] not in ('pre','post'):continue
        data=json.loads(get(root,'box-'+k+'.json',BASE+'summary?event='+k))
        assert data['header']['id']==k
        recorded,=data['header']['competitions']
        if row['day']==day.isoformat():
            assert row['state']==recorded['status']['type']['state']=='pre'
        if row['state']=='post' and recorded['status']['type']['completed']:
            assert len(data['boxscore']['players'])==2
    receipts={p.stem:json.loads(p.read_bytes()) for p in sorted(root.glob('*.receipt'))}
    path=root/'manifest.json'
    with path.open('x') as f:json.dump(dict(season=season_id,target=day.isoformat(),games=index,receipts=receipts),f,sort_keys=True)
    print(len(index),len(days),len(receipts),max(v['received'] for v in receipts.values()),sha256(path.read_bytes()).hexdigest())


if __name__=='__main__':collect(Path(sys.argv[1]),sys.argv[2])
