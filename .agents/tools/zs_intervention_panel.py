"""Historical control, never a live training cut. Construct a public source history
and a separate keeper timeline. Derive sample clocks from issuer text, not
close_time (all these declarations allow early close). No contract prices.

Usage: from checkout, python3 .agents/tools/zs_intervention_panel.py SOURCES YYYY-MM-DD NEW.json
"""
import csv
import datetime as dt
from decimal import Decimal as D
import gzip
import hashlib
import io
import json
from pathlib import Path
import sys
import zipfile

NS = 10**9
# Empirical issuer-name -> candidate measurement transfer, not legal equivalence.
INDEX = {
    'Bitcoin Real-Time Index (BRTI)': 'BTC', 'BRTI': 'BTC',
    'Ethereum Real-Time Index (ERTI)': 'ETH', 'ETHUSDRTI': 'ETH',
    'Ripple-Dollar Real Time Index (XRPUSD_RTI)': 'XRP', 'XRPUSDRTI': 'XRP',
    'SOLUSD_RTI': 'SOL', 'SOLUSDRTI': 'SOL', 'DOGEUSDRTI': 'DOGE',
}


def ns(t):
    x = dt.datetime.fromisoformat(t) - dt.datetime(1970, 1, 1, tzinfo=dt.timezone.utc)
    return (x.days*86400+x.seconds)*NS+x.microseconds*1000


def _parse_est_clock_and_dec_date(text):
    est_idx = text.find(' EST')
    if est_idx < 0:
        raise ValueError(text)
    head = text[:est_idx].rstrip()
    low = head.lower()
    if low.endswith('am'):
        meridiem = 'am'
        head = head[:-2].rstrip()
    elif low.endswith('pm'):
        meridiem = 'pm'
        head = head[:-2].rstrip()
    else:
        raise ValueError(text)
    tok = head.rsplit(' ', 1)[-1]
    if ':' in tok:
        hr_s, min_s = tok.split(':', 1)
    else:
        hr_s, min_s = tok, '0'
    dec_idx = text.find('Dec ')
    if dec_idx < 0:
        raise ValueError(text)
    after_dec = text[dec_idx + 4:]
    comma = after_dec.find(',')
    if comma < 0:
        raise ValueError(text)
    day_s = after_dec[:comma].strip()
    year_s = after_dec[comma + 1:].lstrip()[:4]
    return int(hr_s), int(min_s), meridiem, int(day_s), int(year_s)


def rule(m):
    text = m['rules_primary']
    hr, minute, meridiem, day, year = _parse_est_clock_and_dec_date(text)
    hour=hr%12+(12 if meridiem=='pm' else 0)
    fix=dt.datetime(year,12,day,hour,minute,tzinfo=dt.timezone(dt.timedelta(hours=-5)))
    end=ns(fix.isoformat())
    if text.startswith('If the S&P 500 index value on '):
        name, samples = 'GSPC', [end]
    else:
        prefix = "If the simple average of the sixty seconds of CF Benchmarks' "
        if not text.startswith(prefix) or ' before ' not in text[len(prefix):]:
            raise ValueError(text)
        key = text[len(prefix):].split(' before ', 1)[0]
        name, samples = INDEX[key], list(range(end-60*NS,end,NS))
    if end!=ns(m['close_time']):
        raise ValueError('realized close differs from scheduled measurement; check protocol')
    # Level sets of the continuous source model, not a rounding or tie oracle.
    if m['strike_type']=='between':
        return name, samples, [float(m['floor_strike']),float(m['cap_strike'])]
    if m['strike_type'] not in ('greater','greater_or_equal'):
        raise ValueError(m['strike_type'])
    return name, samples, [float(m['floor_strike']),None]


def panel(root, day):
    sources={}
    def get(p):
        b=p.read_bytes(); r=json.loads(Path(str(p)+'.receipt').read_bytes())
        if len(b)!=r['bytes'] or hashlib.sha256(b).hexdigest()!=r['sha256']:
            raise ValueError(p)
        sources[p.name]=r['sha256']
        return b
    path=Path('tests/fixtures/exchange_truth')
    orders, fills, settlements = (json.load(gzip.open(path/f'kalshi_{k}.json.gz')) for k in ('orders','fills','settlements'))
    series={};claims={};markets=[]
    for p in sorted(root.glob('markets-*.json')):
        doc=json.loads(get(p),parse_float=D)
        assert not doc.get('cursor')
        for m in doc['markets']:
            name,samples,levels=rule(m); k=m['ticker']
            assert k not in claims and m['status']=='finalized'
            claims[k]=dict(source=name,samples=samples,interval=levels,
                           rule_sha256=hashlib.sha256(m['rules_primary'].encode()).hexdigest(),
                           issued=ns(m['created_time']),published=ns(m['settlement_ts']))
        markets.append(dict(channel='rest/markets', body=json.loads(get(p))))
    assert set(claims)=={o['ticker'] for o in orders+fills}
    def minutes(asset):
        bars={}
        for p in sorted(root.glob(asset+'-USD-*.json')):
            for b in json.loads(get(p))['candles']:
                t=int(b['start'])+60
                assert t not in bars
                bars[t]=D(b['close'])
        return bars
    fx=minutes('USDT')
    for asset in sorted({x['source'] for x in claims.values()}):
        if asset=='GSPC':
            d,=json.loads(get(root/'GSPC.json'))['chart']['result']
            assert d['meta']['symbol']=='^GSPC' and d['meta']['currency']=='USD' and d['meta']['dataGranularity']=='5m'
            t=d['timestamp']; prices=d['indicators']['quote'][0]['close']
            assert len(t)==len(prices)
            series[asset]=dict(window=7200*NS,gap=601*NS,levels=[[int(s+300)*NS,x] for s,x in zip(t,prices) if x is not None])
            continue
        path=root/f'{asset}USDT-1s-{day}.zip'
        zdata=get(path); check=get(Path(str(path)+'.CHECKSUM')).decode().split()
        assert check==[hashlib.sha256(zdata).hexdigest(),path.name]
        usd=minutes(asset);levels=[];quotes=[];bases=[];ticks={}
        with zipfile.ZipFile(io.BytesIO(zdata)) as z:
            file,=z.namelist()
            for row in csv.reader(io.TextIOWrapper(z.open(file))):
                # Archive uses microsecond open/close times, end inclusive.
                end=int(row[6])+1
                assert end-int(row[0])==10**6 and end%10**6==0
                t=end//10**6; x=D(row[4]);ticks[t]=x
                if t in usd:
                    bases.append((t,usd[t]-x))
                # Estimate difference in feed levels only from completed,
                # simultaneous minute closes. No future interpolation.
                while bases and bases[0][0]<=t-300:bases.pop(0)
                if len(bases)>=3:
                    basis=sorted(y for _,y in bases)[len(bases)//2]
                    levels.append([t*NS,float(x+basis)])
                if (t//60)*60 in fx:
                    quotes.append([t*NS,float(x*fx[(t//60)*60])])
        assert len(ticks)==86400 and max(ticks)-min(ticks)==86399
        series[asset]=dict(window=900*NS,gap=2*NS,levels=levels)
        series[asset+'/fx']=dict(window=900*NS,gap=2*NS,levels=quotes)
        series[asset+'/minute']=dict(window=900*NS,gap=181*NS,levels=[[s*NS,float(x)] for s,x in sorted(usd.items())])
    archive=dict(origin='kalshi',orders=dict(channel='rest/orders',body=dict(orders=orders)),
                 fills=dict(channel='rest/fills',body=dict(fills=fills)),
                 intervals={o['order_id']:[ns(o['created_time']),ns(o['last_update_time'])] for o in orders},
                 fill_times={f['fill_id']:ns(f['created_time']) for f in fills})
    return dict(history=archive,settlements=dict(channel='rest/settlements',body=dict(settlements=settlements)),
                markets=markets,claims=claims,series=series,receipts=sources,
                settlement_times={s['ticker']:ns(s['settled_time']) for s in settlements},embargo_ns=NS)


if __name__=='__main__':
    data=panel(Path(sys.argv[1]),sys.argv[2]); out=Path(sys.argv[3])
    with out.open('x') as f:json.dump(data,f,separators=(',',':'),allow_nan=False)
    print(len(data['claims']),len(data['receipts']),hashlib.sha256(out.read_bytes()).hexdigest())
