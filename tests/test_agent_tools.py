"""The operational tools under .agents/tools, held to what each says it does."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".agents" / "tools"


def run_tool(name: str, *args: object) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(TOOLS / name), *map(str, args)], capture_output=True, text=True, timeout=300,
    )


def test_supervisor_uses_one_mandate_not_independent_child_flags() -> None:
    for flag in ("--dispatch", "--word", "--persist-economic"):
        result = run_tool("live_desk.py", "release", "tape", "demand", "--sources", "sources",
                          "--sources-sha256", "2"*64, "--plan", "plan", "--plan-sha256", "0"*64,
                          "--release-sha256", "1"*64, flag)
        assert result.returncode == 2
        assert f"unrecognized arguments: {flag}" in result.stderr


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


# Real subprocess, socket, filesystem and termination behavior. The children
# speak only the startup protocol and never submit a tape record or order.
def release(root):
    (root / 'rows/sources').mkdir(parents=True)
    (root / 'rows/sources/test.json').write_text(json.dumps({
        'origin': 'ibkr', 'terms': [{'rule': {'kind': 'feed_manifest', 'brokerage_session': {}}}]}))
    (root / 'rows/sources/future.json').write_text(json.dumps({
        'origin': 'future-feed', 'terms': [{'rule': {'kind': 'feed_manifest', 'rest_host': 'example.test'}}]}))
    (root / 'sources').write_text(json.dumps({
        'schema': 1, 'public': ['cloudflare_ntp'], 'signed': [],
        'broker': {'origin': 'ibkr', 'gateway': '127.0.0.1:4001', 'client': 17,
                   'environment': ['IBKR_FLEX_TOKEN', 'IBKR_FLEX_QUERY_ID'], 'exclude_publishers': ['KALSHI']}}))
    (root / 'tape').mkdir()
    (root / 'demand').write_text('{}')
    (root / 'plan').write_text('{"schema":3}')
    (root / '.env').write_text('IBKR_FLEX_TOKEN=test-only\nIBKR_FLEX_QUERY_ID=test-fixture\n')
    for name in ('capture', 'desk', 'zstar'):
        path = root / name
        path.write_text(f'#!{sys.executable}\n' + r"""
import hashlib, json, os, socket, sys, time
from pathlib import Path
name=Path(sys.argv[0]).name
args=sys.argv[1:]
assert 'UNRELATED_PRIVATE' not in os.environ
profile=json.loads(Path('sources').read_bytes())
for key in ('IBKR_FLEX_TOKEN','IBKR_FLEX_QUERY_ID','SEMARB_PRODUCTION_ACCOUNTS'):
    assert (key in os.environ)==(name=='capture' and key in profile.get('broker',{}).get('environment',[]))
if 'SEMARB_PRODUCTION_ACCOUNTS' in os.environ:
    assert json.loads(os.environ['SEMARB_PRODUCTION_ACCOUNTS'])=={'ibkr':['test-private']}
assert 'TEST_KEY' not in os.environ and 'TEST_ID' not in os.environ
assert not any('test-private' in arg for arg in args)
if name!='capture':
    assert not any(k.startswith('SEMARB_CAPTURE_') for k in os.environ)
else:
    if profile['signed']:
        assert os.environ['SEMARB_CAPTURE_ID_0']=='test-id'
        assert os.environ['SEMARB_CAPTURE_KEY_0']=='test-private'
    Path('capture-args').write_text(json.dumps(args))
funded=Path('mandate').exists()
if name=='capture' and funded:
    word=json.loads(Path(args[args.index('--word')+1]).read_bytes())
    assert sorted(word)==['acting','at','given_in','said','verifier']
    assert word['verifier']['custody_tape']==[170]*32
    assert word['verifier']['execution_plans']==[list(hashlib.sha256(Path('plan').read_bytes()).digest())]
    assert word['verifier']['sha256']==list(hashlib.sha256(Path('desk').read_bytes()).digest())
    assert word['verifier']['path']==str(Path.cwd()/'desk')
elif name!='desk' or not funded:
    assert not {'--dispatch','--word','--persist-economic'}.intersection(args)
with open('starts','a') as f: print(name,os.getpid(),file=f)
if name=='capture':
    sockets=[]
    for filename in ('live','decisions'):
        s=socket.socket(socket.AF_UNIX)
        p=Path(args[0])/filename
        p.unlink(missing_ok=True)
        s.bind(str(p));s.listen();sockets.append(s)
    while not Path(args[-1]).exists(): time.sleep(.01)
elif name=='desk':
    assert args==['decide',str(Path.cwd()/'tape'),'--live']+(['--persist-economic','--dispatch'] if funded else [])
    while not Path('ready').exists(): time.sleep(.01)
    print('LIVE '+json.dumps({'dispatch':Path('armed').exists(),'cut':11}),flush=True)
    while not Path('reader-exit').exists(): time.sleep(.01)
else:
    assert args[:2]==['roll',str(Path.cwd()/'tape')]
    blob=Path(args[2]).read_bytes()
    if args[3:]==['--reconcile-only']:
        assert 'SEMARB_SUPERVISED_ISSUER' not in os.environ
        if blob==Path('plan').read_bytes():
            row={'plan':hashlib.sha256(blob).hexdigest(),'tape':'a'*64,'cut':17,'issues':0,'reconciled':True,
                 'last_issue':None,'last_before_ns':None,'missed':False,'next_before_ns':time.time_ns()+60000000000}
            if Path('override').exists(): row.update(json.loads(Path('override').read_bytes()))
            print(json.dumps(row),flush=True)
            sys.exit(0)
        assert blob==Path('prior').read_bytes()
        n=int(Path('old-history').exists())
        print(json.dumps({'plan':hashlib.sha256(blob).hexdigest(),'tape':'a'*64,'cut':15,'issues':n,'reconciled':True,'last_issue':13 if n else None,'last_before_ns':100 if n else None,'recovered_issue':None,'missed':True,'next_before_ns':200}),flush=True)
        sys.exit(0)
    assert args[3:]==['--supervised','--follow']
    assert blob==Path('plan').read_bytes()
    plan=hashlib.sha256(blob).hexdigest()
    assert os.environ['SEMARB_SUPERVISED_ISSUER']=='1'
    tape='a'*64
    n=int(Path('history').exists())
    row={'plan':plan,'tape':tape,'cut':15,'issues':n,'reconciled':True,'last_issue':13 if n else None,'last_before_ns':100 if n else None}
    if Path('override').exists(): row.update(json.loads(Path('override').read_bytes()))
    print(json.dumps(row),flush=True)
    assert sys.stdin.readline()==f'FOLLOW {plan} {tape} {row["cut"]}\n'
    print(json.dumps({'plan':plan,'cut':row['cut'],'issues':row['issues'],'trained':0}),flush=True)
    Path('followed').touch()
    if Path('pending').exists():
        print(json.dumps({'plan':plan,'cut':15,'submitted':16}),flush=True)
        if Path('verified').exists():print(json.dumps({'plan':plan,'cut':17,'verified_issue':16}),flush=True)
    while not Path('issuer-exit').exists(): time.sleep(.01)
""")
        path.chmod(0o700)
    (root/'live_desk.py').write_bytes((TOOLS/'live_desk.py').read_bytes())
    manifest=root/'binaries.sha256'
    manifest.write_text(''.join(f'{digest(root/p)}  {p}\n' for p in ('capture','desk','zstar','live_desk.py','rows/sources/test.json','rows/sources/future.json')))
    return [sys.executable,str(root/'live_desk.py'),str(root),str(root/'tape'),str(root/'demand'),
            '--sources',str(root/'sources'),'--sources-sha256',digest(root/'sources'),'--plan',str(root/'plan'),
            '--plan-sha256',digest(root/'plan'),'--release-sha256',digest(manifest)]


def until(check):
    end=time.monotonic()+10
    while not check():
        assert time.monotonic()<end
        time.sleep(.02)


@contextmanager
def service(root,cmd):
    with (root/'out').open('w') as out, (root/'err').open('w') as err:
        p=subprocess.Popen(cmd,cwd=root,stdout=out,stderr=err,env=dict(os.environ,UNRELATED_PRIVATE='test'))
        try:
            yield p
        finally:
            p.terminate()
            assert p.wait(timeout=12)==0, (root/'err').read_text()


def repin_sources(root, cmd, profile):
    (root / 'sources').write_text(json.dumps(profile))
    cmd[cmd.index('--sources-sha256')+1] = digest(root / 'sources')


def test_signed_and_public_lanes_use_one_writer_and_private_bindings(monkeypatch):
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        (root/'.env').unlink()
        # The remote host runs without dotenv or a site-packages directory.
        cmd.insert(1, '-S')
        profile = json.loads((root/'sources').read_text())
        profile['public'].append('future-feed')
        profile['signed'] = [{'origin':'future-feed','id_env':'TEST_ID','key_env':'TEST_KEY'}]
        profile['hosts'] = {'future-feed':'example.test'}
        profile['broker']['gateway']='unix:/run/broker/stream'
        profile['broker']['environment'].append('SEMARB_PRODUCTION_ACCOUNTS')
        monkeypatch.setenv('SEMARB_PRODUCTION_ACCOUNTS',json.dumps({'ibkr':['test-private']}))
        repin_sources(root,cmd,profile)
        for name, value in {'TEST_KEY':'test-private','TEST_ID':'test-id',
            'IBKR_FLEX_TOKEN':'test-private','IBKR_FLEX_QUERY_ID':'example'}.items():
            monkeypatch.setenv(name,value)
        (root/'ready').touch()
        with service(root,cmd):
            until(lambda:(root/'followed').exists())
            flags=json.loads((root/'capture-args').read_text())
            assert flags.count('--public')==1 and flags.count('--key')==1
            assert flags[flags.index('--key')+1]=='future-feed=SEMARB_CAPTURE_ID_0:SEMARB_CAPTURE_KEY_0'
            assert flags[flags.index('--host')+1]=='future-feed=example.test'
            assert flags[flags.index('--tws-exclude-publisher')+1]=='KALSHI'
            assert flags[flags.index('--server')+1]=='ibkr/tws-api=unix:/run/broker/stream'
            assert (root/'starts').read_text().count('capture ')==1
        assert digest(root/'sources') in (root/'out').read_text()
        assert all('test-private' not in (root/f).read_text() for f in ('out','err','capture-args'))


def test_broker_roster_is_scoped_explicit_and_never_logged(monkeypatch):
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root=Path(temp).resolve()
        cmd=release(root)
        profile=json.loads((root/'sources').read_text())
        key='SEMARB_PRODUCTION_ACCOUNTS'
        profile['broker']['environment']=[key]
        repin_sources(root,cmd,profile)
        monkeypatch.delenv(key,raising=False)
        for raw in [None,'test-private','{"foreign":["test-private"]}','{"ibkr":[]}',
                    '{"ibkr":["test-private","test-private"]}', '{"ibkr":[" test-private"]}',
                    '{"ibkr":["test-private"],"ibkr":["test-private"]}']:
            if raw is not None:
                monkeypatch.setenv(key,raw)
            p=subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
            assert p.returncode and not (root/'starts').exists()
            assert b'test-private' not in p.stderr+p.stdout
        monkeypatch.setenv(key,'{"ibkr":["test-private"]}')
        (root/'ready').touch()
        with service(root,cmd):
            until(lambda:(root/'followed').exists())
        assert all('test-private' not in (root/f).read_text() for f in ('out','err','capture-args'))


def test_public_only_requires_no_broker_or_private_configuration():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        (root/'.env').unlink()
        repin_sources(root,cmd,{'schema':1,'public':['future-feed'],'signed':[]})
        (root/'ready').touch()
        with service(root,cmd):
            until(lambda:(root/'followed').exists())
            flags=json.loads((root/'capture-args').read_text())
            assert flags[1:-2]==['--public','future-feed']


def test_all_declared_origins_and_independent_gateway(monkeypatch, tmp_path):
    from runpy import run_path
    from types import SimpleNamespace

    supervisor = run_path(str(TOOLS / 'live_desk.py'))
    monkeypatch.chdir(tmp_path)
    manifests = [json.loads(p.read_bytes()) for p in (ROOT/'rows/sources').glob('*.json')]
    origins = {m['origin'] for m in manifests if any(t['rule']['kind']=='feed_manifest' for t in m['terms'])}
    signed = []
    for i, name in enumerate(('kalshi', 'polymarket-us', 'coinbase')):
        signed.append({'origin':name,'id_env':f'TEST_ID_{i}','key_env':f'TEST_KEY_{i}'})
        monkeypatch.setenv(f'TEST_ID_{i}', f'test-id-{i}')
        monkeypatch.setenv(f'TEST_KEY_{i}', f'test-private-{i}')
    sources = tmp_path/'sources'
    profile = {'schema':1, 'public':sorted(origins), 'signed':signed,
               'hosts':{'kalshi':'external-api.kalshi.com'},
               'broker':{'origin':'ibkr','gateway':'[::1]:4001','client':17,
                         'environment':[],'exclude_publishers':['KALSHI']}}
    sources.write_text(json.dumps(profile))
    args = SimpleNamespace(sources=sources,sources_sha256=digest(sources),release=ROOT,demand=tmp_path/'demand')
    flags, private = supervisor['source_profile'](args)
    assert flags.count('--key')==3 and flags.count('--public')==len(origins)-3
    assert flags.count('--tws')==1 and flags.count('--server')==1
    assert len(private)==6 and 'test-private' not in str(flags)
    for i, entry in enumerate(signed):
        assert f"{entry['origin']}=SEMARB_CAPTURE_ID_{i}:SEMARB_CAPTURE_KEY_{i}" in flags
        assert private[f'SEMARB_CAPTURE_KEY_{i}']==f'test-private-{i}'
    assert 'kalshi=external-api.kalshi.com' in flags
    assert 'KALSHI' in flags


def test_reject_invalid_sources_before_start(monkeypatch):
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root=Path(temp).resolve()
        cmd=release(root)
        profile=json.loads((root/'sources').read_text())
        monkeypatch.delenv('SEMARB_TEST_MISSING',raising=False)
        def refused():
            p=subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
            assert p.returncode!=0 and not (root/'starts').exists()
            assert b'test-private' not in p.stderr+p.stdout
        (root/'sources').write_text('{}')
        refused()
        broker=profile['broker']
        for bad in [dict(profile,public=['unknown']),dict(profile,public=['future-feed']*2),
                    dict(profile,public=['future-feed'],hosts={'future-feed':'wrong.test'}),
                    dict(profile,broker=dict(broker,exclude_publishers=["KALSHI","KALSHI"])),
                    dict(profile,broker=dict(broker,environment=['IBKR_FLEX_TOKEN'])),
                    dict(profile,signed=[{'origin':'future-feed','id_env':'SEMARB_TEST_MISSING','key_env':'KEY'}]),
                    dict(profile,extra_flag='--word')]:
            repin_sources(root,cmd,bad)
            refused()
        for gateway in ['192.0.2.2:4001','localhost:4001','127.0.0.1:65536','unix:relative',
                        'unix:/tmp/../bad','unix:/tmp/a=b','unix:/tmp/\x00','unix://bad']:
            repin_sources(root,cmd,dict(profile,broker=dict(broker,gateway=gateway)))
            refused()


def test_standing_mandate_binds_native_plan_and_custody_tape():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root=Path(temp).resolve()
        cmd=release(root)
        path=root/'mandate'
        mandate={'tape':str(root/'tape'),'tape_sha256':'a'*64,'acting':['ibkr'],
                 'said':'trade the full bankroll','at':'2026-12-13','given_in':'operator',
                 'replay_timeout_ns':10000000000}
        path.write_text(json.dumps(mandate))
        cmd+=['--mandate',str(path),'--mandate-sha256',digest(path)]
        # A scoring-only plan is not a cash valuation.
        p=subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
        assert p.returncode and b'native per-claim' in p.stderr and not (root/'starts').exists()
        (root/'plan').write_text('{"schema":3,"group":{"native":true}}')
        cmd[cmd.index('--plan-sha256')+1]=digest(root/'plan')
        public = json.loads((root/'sources').read_bytes())
        public['public'].append('future-feed')
        repin_sources(root, cmd, public)
        path.write_text(json.dumps(dict(mandate,acting=['ibkr','future-feed'])))
        cmd[-1]=digest(path)
        p=subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
        assert p.returncode and b'authenticated feeds' in p.stderr and not (root/'starts').exists()
        # A mandate that states an amount is not the standing mandate.
        path.write_text(json.dumps(dict(mandate,bound={'asset':{'code':'USD'},'loss':'50'})))
        cmd[-1]=digest(path)
        p=subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
        assert p.returncode and b'states an amount' in p.stderr and not (root/'starts').exists()
        path.write_text(json.dumps(mandate))
        cmd[-1]=digest(path)
        (root/'armed').touch();(root/'ready').touch()
        with service(root,cmd):
            until(lambda:(root/'followed').exists())
            assert 'dispatch=true' in (root/'out').read_text()
        (root/'followed').unlink()
        (root/'plan').write_text('{"schema":3,"claims":[{"registry":"market"}],"payouts":[["0"],["1"]]}')
        cmd[cmd.index('--plan-sha256')+1]=digest(root/'plan')
        (root/'tape/.live-desk-issuer.json').unlink()
        (root/'override').write_text(json.dumps({'tape':'b'*64}))
        with service(root,cmd):
            until(lambda:'mandate and replay identify different tapes' in (root/'err').read_text())
            assert not (root/'followed').exists()
        (root/'override').unlink()
        with service(root,cmd):
            until(lambda:(root/'followed').exists())
        path.write_text(json.dumps(dict(mandate,tape=str(root/'other'))))
        p=subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
        assert p.returncode and b'wrong SHA256' in p.stderr
        cmd[-1]=digest(path)
        p=subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
        assert p.returncode and b'different custody tape' in p.stderr


def test_check_startup_replays_transition_without_taking_custody(tmp_path):
    root = tmp_path.resolve()
    cmd = release(root) + ['--check-startup']
    checkpoint = root/'tape/.live-desk-issuer.json'
    old = digest(root/'plan')
    checkpoint.write_text(json.dumps({'plan':old,'release':'0'*64}))
    original = checkpoint.read_bytes()
    (root/'plan').rename(root/'prior')
    (root/'plan').write_text(json.dumps({'schema':3,'first_ns':time.time_ns()+60_000_000_000}))
    cmd[cmd.index('--plan-sha256')+1] = digest(root/'plan')
    cmd += ['--transition-from',old,'--prior-plan','prior','--adopt-v1','13']

    def check():
        p = subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
        assert list((root/'tape').iterdir()) == [checkpoint] and checkpoint.read_bytes() == original
        assert all(line.startswith('zstar ') for line in (root/'starts').read_text().splitlines())
        assert not (root/'followed').exists()
        assert b'test-only' not in p.stdout+p.stderr
        return p

    assert b'differs from replay' in check().stderr
    (root/'old-history').touch()
    schedule = {'schema':4,'first_ns':time.time_ns()+60_000_000_000,'group':{'native':True}}
    (root/'plan').write_text(json.dumps(schedule))
    cmd[cmd.index('--plan-sha256')+1] = digest(root/'plan')
    assert b'native price sweeps' in check().stderr
    schedule['group']['sweep'] = True
    (root/'plan').write_text(json.dumps(schedule))
    cmd[cmd.index('--plan-sha256')+1] = digest(root/'plan')
    ok = check()
    assert ok.returncode == 0, ok.stderr
    receipt = json.loads(ok.stdout)
    assert receipt['transition'] and receipt['replay_cut']==17 and not receipt['dispatch']
    assert receipt['completion_protocol'] is None
    for ceiling in ("0", "3/4"):
        protocol = {"completion_ceiling": ceiling, "can_earn_positive_completion": ceiling != "0"}
        (root/'override').write_text(json.dumps({"completion_protocol": protocol}))
        assert json.loads(check().stdout)["completion_protocol"] == protocol
    for change in ({'missed':True},{'tape':'b'*64},{'cut':14},{'next_before_ns':1},{'issues':1}):
        (root/'override').write_text(json.dumps(change))
        assert check().returncode != 0
    (root/'prior').write_text('changed')
    assert b'wrong SHA256' in check().stderr


def test_supervisor_is_part_of_the_release():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        with (root/'live_desk.py').open('a') as out:
            out.write('\n# different supervisor revision\n')
        p = subprocess.run(cmd, cwd=root, capture_output=True, timeout=5)
        assert p.returncode and b'wrong SHA256' in p.stderr and not (root/'starts').exists()
        cmd[1] = str(TOOLS/'live_desk.py')
        p = subprocess.run(cmd, cwd=root, capture_output=True, timeout=5)
        assert p.returncode and b'pinned release' in p.stderr and not (root/'starts').exists()


def test_supervisor_requires_current_reader_and_preserves_writer():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root=Path(temp).resolve()
        cmd=release(root)
        with service(root,cmd) as p:
            until(lambda:(root/'starts').exists() and 'desk ' in (root/'starts').read_text())
            assert 'zstar' not in (root/'starts').read_text()
            (root/'ready').touch()
            until(lambda:'"issues": 0' in (root/'out').read_text())
            (root/'issuer-exit').touch()
            until(lambda:'issuer exited' in (root/'err').read_text())
            (root/'issuer-exit').unlink()
            until(lambda:(root/'out').read_text().count('ISSUER READY')==2)
            assert p.poll() is None
            (root/'reader-exit').touch()
            until(lambda:'desk exited' in (root/'err').read_text())
            (root/'reader-exit').unlink()
            until(lambda:(root/'out').read_text().count('ISSUER READY')==3)
            assert (root/'starts').read_text().count('desk ')==2
            assert (root/'starts').read_text().count('capture ')==1
            assert (root/'starts').read_text().count('zstar ')==3


def test_issuer_recovery_requires_outstanding_receipt_before_follow():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        (root/'ready').touch()
        (root/'pending').touch()
        checkpoint = root/'tape/.live-desk-issuer.json'
        with service(root, cmd):
            until(lambda: checkpoint.exists() and json.loads(checkpoint.read_bytes())['pending'] == 16)
            (root/'followed').unlink()
            (root/'pending').unlink()
            (root/'issuer-exit').touch()
            until(lambda: 'missing outstanding receipt' in (root/'err').read_text())
            assert json.loads(checkpoint.read_bytes())['pending'] == 16
            assert not (root/'followed').exists()
            assert (root/'starts').read_text().count('capture ') == 1


def test_adopt_previous_verified_receipt_only():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root=Path(temp).resolve()
        cmd=release(root)
        state=root/'tape/.live-desk-issuer.json'
        state.write_text(json.dumps({'plan':digest(root/'plan'),'release':'0'*64}))
        (root/'ready').touch();(root/'history').touch()
        with service(root,cmd+['--adopt-v1','13']):
            until(lambda:(root/'followed').exists())
            assert json.loads(state.read_bytes())['last']==13


def test_supervisor_pins_sources_and_plan():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root=Path(temp).resolve()
        cmd=release(root)
        (root/'plan').write_text('{"schema":1}')
        (root/'ready').touch()
        with service(root,cmd):
            until(lambda:'wrong SHA256' in (root/'err').read_text())
            assert 'zstar ' not in (root/'starts').read_text()
        (root/'rows/sources/test.json').write_text('changed')
        failed=subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
        assert failed.returncode!=0 and b'wrong SHA256' in failed.stderr


def test_no_authorization_for_stale_reader_or_unreconciled_plan():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root=Path(temp).resolve()
        cmd=release(root)
        (root/'ready').touch()
        (root/'armed').touch()
        with service(root,cmd):
            until(lambda:'bad selector readiness' in (root/'err').read_text())
            assert 'zstar' not in (root/'starts').read_text()
        (root/'armed').unlink()
        for change in ({'plan':'0'*64},{'reconciled':False},{'issues':1,'last_issue':15}):
            (root/'override').write_text(json.dumps(change))
            with service(root,cmd) as p:
                until(lambda:'issuer reconciliation failed' in (root/'err').read_text())
                assert p.poll() is None and not (root/'followed').exists()


def test_restart_reconciles_lost_ack_and_refuses_truncation():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root=Path(temp).resolve()
        cmd=release(root)
        (root/'ready').touch()
        (root/'pending').touch()
        path=root/'tape/.live-desk-issuer.json'
        def state():
            return json.loads(path.read_bytes()) if path.exists() else {}
        with service(root,cmd):
            until(lambda:state().get('pending')==16)
        (root/'pending').unlink()
        (root/'followed').unlink()
        with service(root,cmd):
            until(lambda:'missing outstanding receipt' in (root/'err').read_text())
            assert not (root/'followed').exists()
        (root/'override').write_text(json.dumps({'cut':17,'issues':1,'last_issue':16,'last_before_ns':100,'recovered_issue':16}))
        with service(root,cmd):
            until(lambda:state().get('last')==16)
            assert state()['pending'] is None
        (root/'override').unlink()
        with service(root,cmd):
            until(lambda:'foreign or truncated tape' in (root/'err').read_text())


def test_transition_requires_old_digest_and_new_plan():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root=Path(temp).resolve()
        cmd=release(root)
        (root/'ready').touch()
        old=digest(root/'plan')
        with service(root,cmd):
            until(lambda:(root/'followed').exists())
        (root/'followed').unlink()
        (root/'plan').rename(root/'prior')
        (root/'plan').write_text(json.dumps({'schema':3,'role':'next','first_ns':time.time_ns()+60_000_000_000}))
        cmd[cmd.index('--plan-sha256')+1]=digest(root/'plan')
        with service(root,cmd):
            until(lambda:'schedule transition required' in (root/'err').read_text() or 'schedule transition requires' in (root/'err').read_text())
            assert not (root/'followed').exists()
        with service(root,cmd+['--transition-from',old,'--prior-plan','prior']):
            until(lambda:(root/'followed').exists())
            retired=json.loads((root/'tape/.live-desk-issuer.json').read_bytes())['retired']
            assert retired['plan']==old and retired['missed'] is True


def test_retire_v1_only_after_exact_final_replay():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root=Path(temp).resolve()
        cmd=release(root)
        old=digest(root/'plan')
        state=root/'tape/.live-desk-issuer.json'
        state.write_text(json.dumps({'plan':old,'release':'0'*64}))
        (root/'plan').rename(root/'prior')
        (root/'plan').write_text(json.dumps({'schema':3,'first_ns':time.time_ns()+60_000_000_000}))
        cmd[cmd.index('--plan-sha256')+1]=digest(root/'plan')
        cmd+=['--transition-from',old,'--prior-plan','prior','--adopt-v1','13']
        (root/'ready').touch()
        with service(root,cmd):
            until(lambda:'differs from replay' in (root/'err').read_text())
            assert not (root/'followed').exists() and json.loads(state.read_bytes())['plan']==old
        (root/'old-history').touch()
        with service(root,cmd):
            until(lambda:(root/'followed').exists())
            verified=json.loads(state.read_bytes())
            assert verified['retired']['last_issue']==13 and verified['plan']==digest(root/'plan')


def test_disk_free_without_arguments_prints_usage() -> None:
    done = run_tool("disk_free.py")
    assert done.returncode == 1
    assert "Usage" in done.stderr
    assert "Traceback" not in done.stderr


def test_disk_free_prints_bytes_in_the_one_unit() -> None:
    source = (TOOLS / "disk_free.py").read_text(encoding="utf-8")
    assert "from disk_read import" in source
    for divisor in ("1 << 30", "1024**3", "1024 ** 3", "2**30", "1e9", "1e6"):
        assert divisor not in source, f"disk_free.py divides by {divisor}"

