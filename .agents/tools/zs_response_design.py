"""Materialize recorded path weights in a declared response policy.

python3 .agents/tools/zs_response_design.py SOURCES BASE_PLAN START_S NEW_PLAN

Orders, horizons and transfer premises belong to BASE_PLAN.responses. This
reader owns none of them. Only arms explicitly requesting outcomes="recorded"
use this archive. The archive does NOT identify quote survival or queue position.
The issuer compiles the resulting plan against its actual native books.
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
    plan = json.loads(base.read_bytes())
    plan['start_s'] = start
    response = plan['responses']
    horizon = response['horizon_ns']
    if type(horizon) is not int or horizon <= 0:
        raise ValueError('nonpositive native response horizon')
    selected = [a for a in response['baskets'] if a['outcomes'] == 'recorded']
    if not selected:
        raise ValueError('no historical fit requested; supply the complete plan directly to the issuer')
    fixtures = Path('tests/fixtures/exchange_truth')
    market = {}
    inputs = hashlib.sha256(Path(__file__).read_bytes())
    inputs.update(canonical(response).encode())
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
    def scenario(row, paths):
        return dict(fills=paths, settlement_row=row, elapsed_ns=horizon, released=False,
                    successor='observation-horizon', weight='1')
    for offer in selected:
        # A single historical order cannot furnish a joint execution law
        # for a multi-leg action, or an immediate-cancel distribution.
        leg, = offer['legs']
        if (leg['origin'] != 'kalshi' or leg['claim'] != 0 or leg.get('reduce_only')
                or leg['condition'] != 'limit_gtc' or type(leg['buy']) is not bool):
            raise ValueError(f"unmatched historical order population: {offer['tag']}")
        buy = leg['buy']
        quantity = F(leg['quantity'])
        if quantity <= 0:
            raise ValueError('nonpositive historical order size')
        paths = collections.Counter()
        for o in orders:
            if F(o['initial_count_fp']) != quantity or (o['outcome_side']=='yes')!=buy:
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
        if {s['settlement_row'] for s in outcomes} != {0, 1}:
            raise ValueError(f"missing historical conditional: {offer['tag']}")
        offer['outcomes'] = outcomes
    response['estimator_sha256'] = list(inputs.digest())
    return plan


if __name__=='__main__':
    result=fit(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]))
    with Path(sys.argv[4]).open('x') as f:
        f.write(canonical(result))
