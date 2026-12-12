"""Bind NBA event identities to the complete dated study and pin official event records."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
from functools import lru_cache
from html.parser import HTMLParser
from urllib.parse import urlsplit
import sys

from zs_game_scenarios import canonical, digest, stamp
from zs_intervention_sources import get


class Page(HTMLParser):
    def __init__(self, data):
        super().__init__()
        self.payload = []
        self.slugs = set()
        self.reading = False
        self.feed(data.decode())
        self.close()

    def handle_starttag(self, tag, attrs):
        fields = dict(attrs)
        if tag == 'script':
            self.reading = fields.get('id')=='__NEXT_DATA__'
        if tag == 'a' and fields.get('href'):
            path = urlsplit(fields['href']).path.split('/')
            if len(path)>=3 and path[1]=='game':
                parts = path[2].split('-')
                if len(parts)==4 and parts[1]=='vs' and parts[3].isdecimal():
                    self.slugs.add(path[2])

    def handle_data(self, data):
        if self.reading:self.payload.append(data)

    def handle_endtag(self, tag):
        if tag=='script':self.reading=False


def document(data):
    page, = Page(data).payload
    return json.loads(page)['props']['pageProps']


@lru_cache(maxsize=64)
def calendar_slugs(data):
    return frozenset(Page(data).slugs)


def resolve(code, data):
    slugs = calendar_slugs(data)
    match, = [s for s in slugs if ''.join(s.split('-')[:3:2]).upper()==code]
    return 'https://www.nba.com/game/'+match+'/play-by-play'


def validate(data, url, day, code, row):
    doc = document(data)
    game = doc['game']
    assert game['gameId'] == doc['playByPlay']['gameId'] == url.split('/')[-2].split('-')[-1]
    assert game['gameCode']==day.replace('-','')+'/'+code and game['gameStatus']==3
    # Scheduled tip times can change. Never match on proximity: require
    # league date, ordered teams, unique game, and the entire score path.
    if stamp(game['gameTimeUTC']) != stamp(row['start']):
        print('schedule revision', game['gameId'], game['gameTimeUTC'], row['start'])
    comp, = row['competitions']
    for team in comp['competitors']:
        source = game[team['homeAway']+'Team']
        assert [s['score'] for s in source['periods']] == [int(s['displayValue']) for s in team['linescores']]
        assert source['score'] == int(team['score'])
    return game, doc['playByPlay']['actions']


def acquire(history, books, out):
    out.mkdir(exist_ok=True)
    meta=json.loads((history/'manifest.json').read_bytes())['games']
    refs=json.loads((books/'manifest.json').read_bytes())
    days=sorted({meta[k]['day'] for k in refs})
    def pull(day):
        return get(out, day, 'https://www.nba.com/games?date='+day)
    def event(k):
        day=meta[k]['day']
        code=refs[k]['url'].split('_')[-2]
        try:
            url=resolve(code,calendar[day])
            data=get(out,k,url)
            row=dict(meta[k], competitions=json.loads((history/f'box-{k}.json').read_bytes())['header']['competitions'])
            validate(data,url,day,code,row)
            return digest(data)
        except (ValueError,KeyError,AssertionError,OSError) as e:
            print('failed',k,day,code,repr(e),flush=True)
            return None
    with ThreadPoolExecutor(3) as pool:
        calendar=dict(zip(days,pool.map(pull,days),strict=True))
        result=dict(zip(refs,pool.map(event,refs),strict=True))
    print('events',sum(bool(x) for x in result.values()),len(result),flush=True)
    if not all(result.values()):raise ValueError('incomplete event corpus')
    (out/'manifest.json').write_bytes(canonical(result))


if __name__=='__main__':
    acquire(*map(Path,sys.argv[1:]))
