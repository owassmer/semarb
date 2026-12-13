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
        result = run_tool("live_desk.py", "release", "tape", "demand", "--gateway", "127.0.0.1:4001",
                          "--client", 8719, "--plan", "plan", "--plan-sha256", "0"*64,
                          "--release-sha256", "1"*64, flag)
        assert result.returncode == 2
        assert f"unrecognized arguments: {flag}" in result.stderr


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


# Real subprocess, socket, filesystem and termination behavior. The children
# speak only the startup protocol and never submit a tape record or order.
def release(root):
    (root / 'rows/sources').mkdir(parents=True)
    (root / 'rows/sources/test.json').write_text('{}')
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
for key in ('IBKR_FLEX_TOKEN','IBKR_FLEX_QUERY_ID'):
    assert (key in os.environ)==(name=='capture')
funded=Path('mandate').exists()
if name=='capture' and funded:
    word=json.loads(Path(args[args.index('--word')+1]).read_bytes())
    assert word['bound']=={'asset':{'code':'USD'},'loss':'50'}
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
        assert 'SEMARB_SUPERVISED_ISSUER' not in os.environ and blob==Path('prior').read_bytes()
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
    manifest=root/'binaries.sha256'
    manifest.write_text(''.join(f'{digest(root/p)}  {p}\n' for p in ('capture','desk','zstar','rows/sources/test.json')))
    return [sys.executable,str(TOOLS/'live_desk.py'),str(root),str(root/'tape'),str(root/'demand'),
            '--gateway','localhost:0','--client','17','--plan',str(root/'plan'),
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


def test_standing_mandate_binds_native_plan_and_custody_tape():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root=Path(temp).resolve()
        cmd=release(root)
        path=root/'mandate'
        mandate={'tape':str(root/'tape'),'tape_sha256':'a'*64,'acting':['ibkr'],
                 'said':'standing allocation','at':'2026-12-13','given_in':'operator',
                 'bound':{'asset':{'code':'USD'},'loss':'50'},'replay_timeout_ns':10000000000}
        path.write_text(json.dumps(mandate))
        cmd+=['--mandate',str(path),'--mandate-sha256',digest(path)]
        # A scoring-only plan is not a cash valuation.
        p=subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
        assert p.returncode and b'native per-claim' in p.stderr and not (root/'starts').exists()
        (root/'plan').write_text('{"schema":3,"group":{"native":true}}')
        cmd[cmd.index('--plan-sha256')+1]=digest(root/'plan')
        (root/'armed').touch();(root/'ready').touch()
        with service(root,cmd):
            until(lambda:(root/'followed').exists())
            assert 'dispatch=true' in (root/'out').read_text()
        path.write_text(json.dumps(dict(mandate,tape=str(root/'other'))))
        p=subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
        assert p.returncode and b'wrong SHA256' in p.stderr
        cmd[-1]=digest(path)
        p=subprocess.run(cmd,cwd=root,capture_output=True,timeout=5)
        assert p.returncode and b'different custody tape' in p.stderr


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
            assert p.poll() is None
            (root/'reader-exit').touch()
            until(lambda:'desk exited' in (root/'err').read_text())
            (root/'reader-exit').unlink()
            until(lambda:(root/'starts').read_text().count('desk ')==2)
            assert (root/'starts').read_text().count('capture ')==1
            assert (root/'starts').read_text().count('zstar ')==1
        with service(root,cmd):
            until(lambda:'ISSUER READY' in (root/'out').read_text())
            assert (root/'starts').read_text().count('zstar ')==2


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

