"""Independent corroboration, not a venue-designated determination.
Usage: boxscore.py ONEFOOTBALL_MD EVENT_JSON ALIASES_JSON OUT_JSONL
Aliases are separate entity crosswalk evidence, never selected by outcome.
"""
import json
import sys
from datetime import datetime
from pathlib import Path

from subjects import digest


def build(path, listing, aliases, out):
    lines = [line.strip() for line in path.read_text().splitlines() if line.strip()]
    url = lines[0].removeprefix('URL: ')
    if not url.startswith('https://onefootball.com/en/match/'):
        raise ValueError('unexpected source')
    final, = (i for i, line in enumerate(lines) if line == 'Full time')
    scores = lines[final-1].split(':')
    if len(scores) != 2 or not all(number.isdecimal() for number in scores):
        raise ValueError('no final score')
    day, = (line.rsplit('Kick-off',1)[1] for line in lines if 'Kick-off' in line)
    date = datetime.strptime(day,'%d/%m/%Y')
    mapping = json.loads(aliases.read_bytes())
    entries = []
    for i, score in zip([final-2,final+1],scores,strict=True):
        _, link = lines[i].split('](/en/team/')
        team, tail = link.split(')')
        if not team or tail:
            raise ValueError('not a complete team link')
        entries.append(dict(name=mapping[team], identifier=team,value=score))
    received = json.loads(listing.read_bytes())
    event = received['body']['event']
    if sorted(event['title'].rsplit(': ',1)[0].split(' vs ')) != sorted(e['name'] for e in entries):
        raise ValueError('roster mismatch')
    publication = dict(publisher='OneFootball',event_id=url,unit='goals',event_date=date.date().isoformat(),
                       entries=entries,alias_digest=digest(aliases))
    with out.open('x') as dst:
        for row, record in enumerate(received['body']['markets']):
            if record['event_ticker'] != event['event_ticker'] or record['rules_primary'].count(date.strftime('%b %-d, %Y')) != 1:
                raise ValueError('date or event mismatch')
            print(json.dumps(dict(code=record['ticker'],text=record['rules_primary'],source=received['url'],
                page=digest(listing),row=row,publication=publication,board=digest(path),
                recorded=record['result'],status=record['status'])),file=dst)


if __name__ == '__main__':
    build(*map(Path,sys.argv[1:]))
