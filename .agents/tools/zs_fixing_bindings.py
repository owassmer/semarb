"""Produce a retrospective observation prior from the exact 15-minute
market declarations in the registered scope. No labels in the plan. Anchors
are recovered later, so availability is a stated embargo, not a receipt.
"""
import datetime as dt
import hashlib
import json
from pathlib import Path
import sys
from urllib.parse import urlencode
from zs_intervention_sources import get


def current(config, root, first, last):
    # The old selection declares the observation universe. Resolve each
    # current instrument from issuer records, not from a date-coded suffix.
    terms={}
    for b in config['drivers']:
        series=b['listing'][1].split('-',1)[0]
        if series in terms:
            assert b['quantity']==terms[series]['quantity'] and b['stream']==terms[series]['stream']
        terms[series]=b
    result=[]
    for series,d in sorted(terms.items()):
        seen=set();cursor=''
        while True:
            assert cursor not in seen;seen.add(cursor)
            args=dict(series_ticker=series,min_close_ts=first,max_close_ts=last)
            if cursor:args['cursor']=cursor
            raw=get(root,f'{series}-{len(seen)}.json','https://external-api.kalshi.com/trade-api/v2/markets?'+urlencode(args))
            page=json.loads(raw)
            for market in page['markets']:
                assert first<=dt.datetime.fromisoformat(market['close_time']).timestamp()<=last
                result.append(dict(d,listing=[d['listing'][0],market['ticker']]))
            cursor=page.get('cursor')
            if not cursor:break
    assert len(result)==len({d['listing'][1] for d in result})
    return result


def main(base, root, *calendar):
    root.mkdir(exist_ok=True)
    p=json.loads(base.read_bytes())
    if calendar:p['drivers']=current(p,root,*map(int,calendar))
    drivers={d['listing'][1]:d for d in p['drivers'] if d['publisher']==['party','cfbenchmarks']}
    query=urlencode(dict(tickers=','.join(sorted(drivers)),limit=len(drivers)))
    raw=get(root,'fixings.json','https://external-api.kalshi.com/trade-api/v2/markets?'+query)
    doc=json.loads(raw)
    assert not doc.get('cursor') and sorted(drivers)==sorted(m['ticker'] for m in doc['markets'])
    for m in doc['markets']:
        d=drivers[m['ticker']];text=m['rules_primary']
        prefix="If the simple average of the sixty seconds of CF Benchmarks' "
        mid=" is at least the simple average of the sixty seconds of CF Benchmarks' "
        suffix=", then the market resolves to Yes."
        if not (text.startswith(prefix) and text.endswith(suffix)):
            raise ValueError(text)
        body=text[len(prefix):-len(suffix)]
        if mid not in body:
            raise ValueError(text)
        left,right=body.split(mid,1)
        if ' before ' not in left or ' before ' not in right:
            raise ValueError(text)
        idx1,clock1=left.split(' before ',1)
        idx2,clock2=right.split(' before ',1)
        if not (idx1.replace('_','').isalnum() and idx1==idx2 and idx1==d['stream'].replace('_','') and m['strike_type']=='greater_or_equal'):
            raise ValueError(text)
        def utc(clock,fmt):
            t=dt.datetime.strptime(clock,'%I:%M %p EST on '+fmt+' %d, %Y')
            return t.replace(tzinfo=dt.timezone(dt.timedelta(hours=-5)))
        start=utc(clock2,'%B');end=utc(clock1,'%b')
        assert dt.datetime.fromisoformat(m['open_time'])==start and dt.datetime.fromisoformat(m['close_time'])==end
        assert (end-start).total_seconds()==900
        d['fixing']=dict(rule_sha256=list(hashlib.sha256(text.encode()).digest()),
                         samples_ns=[(int(end.timestamp())-n)*10**9 for n in range(60,0,-1)],
                         # Do not use an opening average at or before its final sample.
                         available_ns=(int(start.timestamp())+60)*10**9,
                         lower=m['floor_strike'],upper=None)
    out=root/'plan.json'
    with out.open('x') as f: json.dump(p,f,sort_keys=True)
    print(len(drivers),hashlib.sha256(out.read_bytes()).hexdigest())


if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]),*sys.argv[3:])
