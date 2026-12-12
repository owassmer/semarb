"""League scorer reports: reconstruct periods from official period tables;
use the scoring sequence for order and clock, not for player stat credits.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q


def scoring_play(line):
    fields = line.split()
    if not fields or 'Possession:' in fields:
        return None
    minutes,sep,seconds = fields[0].partition(':')
    if not sep or not (minutes=='' or minutes.isdecimal()) or not seconds.replace('.', '', 1).isdecimal():
        return None
    remaining = 60*int(minutes or '0')+Q(seconds)
    for i,value in enumerate(fields[1:],1):
        left,sep,right = value.partition('-')
        if not sep or not left.isdecimal():
            continue
        width = 0
        while width<len(right) and right[width].isdecimal():
            width += 1
        if not width:
            continue
        # PDF glyph order can put lead before score and attach the away
        # scorer's name to the score. Check the signed lead both ways.
        a,b = int(left),int(right[:width])
        expected = 'TIE' if a==b else f'{a-b:+d}'
        if any(v.removesuffix('*')==expected for v in fields[i-1:i+2]):
            return a,b,remaining
    return None

ORDER = ('home','away')


def read_pages(text):
    tables = defaultdict(lambda: [{},{}])
    plays = defaultdict(list)
    headers = {}
    for page in text.split('\f'):
        if not page.strip():
            continue
        lines = [line.strip() for line in page.splitlines()]
        title = ' '.join(lines[1].split())
        parts = title.removesuffix(' ONLY').split()
        if len(parts)==2 and parts[1] in ('QUARTER','OT') and parts[0][-2:] in ('st','nd','rd','th'):
            period = int(parts[0][:-2]) + (4 if parts[1]=='OT' else 0)
        elif title == 'FINAL BOX':
            period = 0
        else:
            continue
        if "OFFICIAL SCORER'S REPORT" in lines[0]:
            side = None
            for line in lines:
                if line.startswith(('VISITOR:', 'HOME:')):
                    side = int(line.startswith('VISITOR:'))
                    headers[period,side] = line.split(':',1)[1].split(' (')[0].strip()
                if not line.partition(' ')[0].isdecimal() or ':' not in line:
                    continue
                parts = line.split()
                i = next(i for i,x in enumerate(parts) if ':' in x)
                assert side is not None and i>1 and len(parts)==i+17, line
                name = ' '.join(parts[1:i-1 if parts[i-1] in ('F','G','C') else i])
                fg,fga,three,tpa,ft,fta,off,defense,reb,ast,pf,stl,to,blk,pm,pts = map(int,parts[i+1:])
                assert off+defense==reb and 2*fg+three+ft==pts and three<=fg<=fga and three<=tpa and ft<=fta
                # The scorer repeats starters and earlier substitutes at
                # 00:00 in later periods. That does not imply a new appearance.
                # A recorded event at sub-second exposure still counts.
                if period and parts[i]=='00:00' and not any(map(int,parts[i+1:])):
                    continue
                team = tables[period][side]
                if parts[0] in team:
                    assert period == 0 and team[parts[0]][0] == name, (period,side,parts[0])
                team[parts[0]] = (name,dict(PTS=pts,REB=reb,AST=ast,BLK=blk,STL=stl,**{'3PT':three}))
        elif 'OFFICIAL PLAY-BY-PLAY' in lines[0]:
            for line in lines:
                change = scoring_play(line)
                if change is not None:
                    plays[period].append(change)
    return tables, plays, headers


def timed_increments(plays, scores):
    prev = (0, 0)
    assert set(plays) == set(range(1, len(scores[0])+1))
    for n in sorted(plays):
        prior = 720 if n<=4 else 300
        increments = []
        for a, b, remaining in plays[n]:
            assert 0 <= remaining <= prior, (n, remaining, prior)
            prior = remaining
            delta = (a-prev[0], b-prev[1])
            assert sorted(delta) in ([0,1],[0,2],[0,3]), (n,prev,a,b)
            side = int(delta[1] > 0)
            increments.append((side,delta[side],-remaining))
            prev = a,b
        assert prev == tuple(sum(row[:n]) for row in scores), (n,prev,scores)
        yield increments
