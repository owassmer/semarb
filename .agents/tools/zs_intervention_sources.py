"""Acquire the public declarations and independent measurements for a historical action census.
No credentials. The venue clocks inside the historical files are not our receipt clocks.
Usage: python3 .agents/tools/zs_intervention_sources.py DIRECTORY YYYY-MM-DD
"""
import datetime as dt
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time
import urllib.parse
import urllib.request


def get(root, name, url):
    dest = root / name
    receipt = root / (name + '.receipt')
    if not receipt.exists():
        for attempt in range(5):
            try:
                sent = time.time_ns()
                with urllib.request.urlopen(urllib.request.Request(url, headers={'User-Agent': 'SemArb research'}), timeout=20) as r:
                    body = r.read()
                end = time.time_ns()
                break
            except OSError:
                if attempt == 4:
                    raise
                time.sleep(2**attempt)
        dest.write_bytes(body)
        with receipt.open('x') as f:
            json.dump(dict(url=url, sent=sent, received=end, bytes=len(body), sha256=hashlib.sha256(body).hexdigest()), f)
        time.sleep(.35)
    r = json.loads(receipt.read_bytes())
    data = dest.read_bytes()
    if r['url'] != url or len(data) != r['bytes'] or hashlib.sha256(data).hexdigest() != r['sha256']:
        raise ValueError(name)
    print(name, r['sha256'], flush=True)
    return data


def main(root, day):
    root.mkdir(exist_ok=True)
    files = Path('tests/fixtures/exchange_truth')
    ids = sorted({item['ticker'] for field in ('orders', 'fills')
                  for item in json.load(gzip.open(files / f'kalshi_{field}.json.gz'))})
    # Explicit training inventory for this cohort, not recognition by ticker prefix.
    assets = ['BTC', 'ETH', 'SOL', 'XRP', 'DOGE']
    start = int(dt.datetime.fromisoformat(day+'T00:00:00+00:00').timestamp())
    for i in range(0, len(ids), 40):
        subset = ids[i:i+40]
        params = urllib.parse.urlencode(dict(tickers=','.join(subset), limit=len(subset)))
        data = json.loads(get(root, f'markets-{i}.json', 'https://external-api.kalshi.com/trade-api/v2/markets?'+params))
        if data.get('cursor') or sorted(row['ticker'] for row in data['markets']) != subset:
            raise ValueError('unreconciled market population')
    for asset in assets:
        name = f'{asset}USDT-1s-{day}.zip'
        url = f'https://data.binance.vision/data/spot/daily/klines/{asset}USDT/1s/{name}'
        raw = get(root, name, url)
        check = get(root, name+'.CHECKSUM', url+'.CHECKSUM').decode().split()
        if check != [hashlib.sha256(raw).hexdigest(), name]:
            raise ValueError(check)
    for asset in assets + ['USDT']:
        for at in range(start, start+86400, 300*60):
            end = min(at+300*60, start+86400)-60
            url = f'https://api.coinbase.com/api/v3/brokerage/market/products/{asset}-USD/candles?start={at}&end={end}&granularity=ONE_MINUTE'
            if not json.loads(get(root, f'{asset}-USD-{at}.json', url))['candles']:
                raise ValueError('empty source')
    url = f'https://query1.finance.yahoo.com/v8/finance/chart/%5EGSPC?period1={start}&period2={start+86400}&interval=5m'
    get(root, 'GSPC.json', url)


if __name__ == '__main__':
    main(Path(sys.argv[1]), sys.argv[2])
