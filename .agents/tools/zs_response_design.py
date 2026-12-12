"""Fit an empirical conditional *whole-path* kernel, no traded RFQ or causal claim.
Run from a checkout with the public declarations from zs_intervention_sources.py:
python3 .agents/tools/zs_response_design.py SOURCES BASE_PLAN START_S NEW_PLAN
All published paths remove order/trade IDs. No synthesized independent fills.
"""
import collections
import datetime as dt
from fractions import Fraction as F
import gzip
import hashlib
import json
from pathlib import Path
import sys


def load(directory, name):
    return json.load(gzip.open(directory / f'kalshi_{name}.json.gz'))


def ns(value):
    t = dt.datetime.fromisoformat(value) - dt.datetime(1970, 1, 1, tzinfo=dt.timezone.utc)
    return (t.days*86400 + t.seconds)*10**9 + t.microseconds*1000


def canonical(x):
    return json.dumps(x, separators=(',', ':'), sort_keys=True)


def fit(directory, base, start):
    fixtures = Path('tests/fixtures/exchange_truth')
    market = {}
    inputs = hashlib.sha256(Path(__file__).read_bytes())
    for path in sorted(directory.glob('markets-*.json')):
        body = path.read_bytes()
        assert hashlib.sha256(body).hexdigest() == json.loads(Path(str(path)+'.receipt').read_bytes())['sha256']
        inputs.update(body)
        for m in json.loads(body)['markets']:
            assert m['ticker'] not in market and m['status']=='finalized' and ns(m['settlement_ts'])<start*10**9
            assert m['result'] in ('yes', 'no') and F(m['settlement_value_dollars']) == (m['result']=='yes')
            market[m['ticker']] = int(m['result']=='yes')
    orders, fills = (load(fixtures,k) for k in ('orders','fills'))
    for body in (orders, fills):
        inputs.update(canonical(body).encode())
    grouped = collections.defaultdict(list)
    assert len({f['fill_id'] for f in fills})==len(fills)
    assert len({o['order_id'] for o in orders})==len(orders)
    for f in fills:
        grouped[f['order_id']].append(f)
    horizon = 600*10**9
    def scenario(row, paths):
        return dict(fills=paths, settlement_row=row, elapsed_ns=horizon, released=False,
                    successor='observation-horizon', weight='1')
    offers = [dict(tag='hold', legs=[], outcomes=[scenario(i, []) for i in range(2)])]
    for buy in [False, True]:
        paths = collections.Counter()
        for o in orders:
            if F(o['initial_count_fp']) != 2 or (o['outcome_side']=='yes')!=buy:
                continue
            assert o['outcome_side'] in ['yes','no'] and o['type']=='limit'
            assert o['status'] in ['executed','canceled']
            issued = ns(o['created_time'])
            end = ns(o['last_update_time'])
            assert issued<=end<start*10**9 and end-issued<horizon
            trace=[]
            for f in sorted(grouped[o['order_id']], key=lambda a:ns(a['created_time'])):
                clock=ns(f['created_time'])
                assert f['ticker']==o['ticker'] and f['outcome_side']==o['outcome_side'] and issued<=clock<=end
                assert isinstance(f['is_taker'],bool)
                trace.append(dict(quantity=str(F(f['count_fp'])),price='limit',elapsed_ns=clock-issued,maker=not f['is_taker']))
            assert sum(F(f['quantity']) for f in trace)==F(o['fill_count_fp'])
            paths[canonical(scenario(market[o['ticker']], [trace]))]+=1
        outcomes=[]
        for x,n in sorted(paths.items()):
            s=json.loads(x);s['weight']=str(n);outcomes.append(s)
        leg=dict(origin='kalshi',claim=0,buy=buy,limit='bid' if buy else 'ask',quantity='2',condition='limit_gtc')
        offers.append(dict(tag='bid' if buy else 'ask',legs=[leg],outcomes=outcomes))
        print(leg['limit'],sum(paths.values()),len(paths))
    plan=json.loads(base.read_bytes());plan['start_s']=start
    plan['opponents']=[1,0,0]
    plan['target']='All scheduled roles, binary final. Compare market against source, source against market, blend against market, per-role likelihood ratio, floor 1/2. Every late or missing issue reported. No live authority.'
    plan['responses']=dict(estimator_sha256=list(inputs.digest()),horizon_ns=horizon,baskets=offers)
    plan['target']+=' Research response analog: 2-unit limit at same-side touch. Preserve joint relative fill times, quantities and maker/taker roles from all historical 2-unit orders on this side conditional on the public final. Price at limit, no assumed improvement. Policy, queue, timing and population transfer not established. Censor recovery at observation horizon; never infer a recovery or permission. Empirical support is not physical support.'
    return plan


if __name__=='__main__':
    result=fit(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]))
    with Path(sys.argv[4]).open('x') as f:
        f.write(canonical(result))
