"""Join public, named scoreboard publications to the issuer's declared event scope.
Only aliases and source addresses are features at binding. Neither game scores nor
published settlement labels are used to identify participants or fit the reader.
Usage: subjects.py SCOREBOARD_JSON UNIT OUT_JSONL EVENT_JSON [...]

An event input has url and body from the issuer's GET /events/{event_ticker}.
The scoreboard is the whole ESPN scoreboard JSON for the competition and day.
"""
import hashlib
import json
from datetime import datetime
from pathlib import Path
import sys
from zoneinfo import ZoneInfo


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def aligned(name, team):
    # An abbreviation is a candidate only; require a unique mapping of the entire
    # roster, including the issuer's independently stated abbreviations.
    words = name.split()
    full = team['location'].split()
    return len(words) == len(full) and all(
        a == b or (len(a)>1 and a.endswith('.') and b.startswith(a[:-1]))
        for a,b in zip(words,full))


def attach(event, games):
    names = event['title'].rsplit(': ', 1)[0].split(' vs ')
    tags, _, day = event['sub_title'].partition(' (')
    codes = tags.split(' vs ')
    if len(names) != len(set(names)) or len(codes) != len(set(codes)):
        raise ValueError('nonunique names or codes')
    if not any(s['name'] == 'ESPN' for s in event['settlement_sources']):
        raise ValueError('scoreboard not listed as a source')
    candidates = []
    for game in games:
        local = datetime.fromisoformat(game['date']).astimezone(ZoneInfo('America/New_York'))
        if day != local.strftime('%b %-d)'):
            continue
        for competition in game['competitions']:
            roster = competition['competitors']
            codes_match = sorted(codes) == sorted(c['team']['abbreviation'] for c in roster)
            exact_names = sorted(names) == sorted(c['team']['location'] for c in roster)
            if not (codes_match or exact_names):
                continue
            by_name = {}
            for name in names:
                matched = [c for c in roster if aligned(name,c['team'])]
                if len(matched) == 1:
                    by_name[name] = matched[0]
            if len(by_name)==len(names)==len(set(c['id'] for c in by_name.values()))==len(roster):
                candidates.append((game,competition,by_name,local))
    (game,competition,by_name,local), = candidates
    if not game['status']['type']['completed']:
        raise ValueError('not a final result')
    return dict(event_id=game['id'],competition=competition['id'],event_date=local.date().isoformat(),
                publisher='ESPN', final_status=game['status']['type']['name'],
                periods=game['status']['period'],
                entries=[dict(name=name,identifier=member['id'],value=member['score'])
                         for name,member in sorted(by_name.items())])


def build(board, unit, out, events):
    games = json.loads(board.read_bytes())['events']
    seen = set()
    with out.open('x') as dst:
        for path in events:
            record = json.loads(path.read_bytes())
            event = record['body']['event']
            publication = attach(event,games)
            publication['unit'] = unit
            # A settlement the next day does not change the game date. Validate
            # the local date on the cited statement instead of a cash timestamp.
            for row,market in enumerate(record['body']['markets']):
                if market['event_ticker'] != event['event_ticker'] or market['ticker'] in seen:
                    raise ValueError('unbound or duplicate market')
                scheduled = datetime.fromisoformat(publication['event_date']).strftime('%b %-d, %Y')
                if market['rules_primary'].count(scheduled) != 1:
                    raise ValueError('date not unambiguously grounded in declaration')
                seen.add(market['ticker'])
                print(json.dumps(dict(code=market['ticker'],text=market['rules_primary'],
                    source=record['url'],page=digest(path),row=row,publication=publication,
                    board=digest(board),recorded=market['result'],status=market['status'])),file=dst)
    print(len(events),'events',len(seen),'declarations')


if __name__ == '__main__':
    board,unit,out,*events=sys.argv[1:]
    build(Path(board),unit,Path(out),list(map(Path,events)))
