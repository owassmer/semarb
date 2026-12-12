"""Prepare the archived orders and fills for zstar executions. No live API.
Run from a checkout: python3 .agents/tools/zs_order_history.py NEW_PATH.json
"""
import datetime as dt
import gzip
import json
from pathlib import Path
import sys

base=Path('tests/fixtures/exchange_truth')

def ns(text):
    stamp=dt.datetime.fromisoformat(text.replace('Z','+00:00'))
    assert stamp.tzinfo is not None
    delta=stamp-dt.datetime(1970,1,1,tzinfo=dt.timezone.utc)
    return (delta.days*86400+delta.seconds)*10**9+delta.microseconds*1000

orders,fills=[json.loads(gzip.decompress((base/f'kalshi_{name}.json.gz').read_bytes())) for name in ['orders','fills']]
intervals={o['order_id']:[ns(o['created_time']),ns(o['last_update_time'])] for o in orders}
clocks={f['fill_id']:ns(f['created_time']) for f in fills}
assert len(intervals)==len(orders) and len(clocks)==len(fills)
with Path(sys.argv[1]).open('x') as dest:
    json.dump(dict(origin='kalshi',orders=dict(channel='rest/orders',body=dict(orders=orders)),
                   fills=dict(channel='rest/fills',body=dict(fills=fills)),intervals=intervals,fill_times=clocks),dest)
