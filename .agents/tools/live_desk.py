"""One custodian, one live selector and one pinned prospective issuer.

A standing mandate selects funded execution on the same evidence path.
Only capture owns venue access; only certified programs can be dispatched.
"""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import selectors
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time

from dotenv import dotenv_values


def commands(release: Path, tape: Path, demand: Path, gateway: str, client: int, stop: Path, plan: Path):
    return (
        [release / 'capture', tape, '--public', 'cloudflare_ntp', '--public', 'ibkr-public',
         '--public', 'ibkr', '--server', f'ibkr/tws-api={gateway}', '--tws',
         f'v228..228 +PACEAPI,228,{client}', '--tws-demand', demand, '--stop-file', stop],
        [release / 'desk', 'decide', tape, '--live'],
        [release / 'zstar', 'roll', tape, plan, '--supervised', '--follow'],
    )


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f'wrong SHA256: {path}')
    return data


def verify(release, digest):
    manifest = pinned(release / 'binaries.sha256', digest)
    expected = {'capture', 'desk', 'zstar'}
    for name in expected:
        if not os.access(release / name, os.X_OK):
            raise ValueError(f'missing executable: {name}')
    if not (release / 'rows' / 'sources').is_dir():
        raise ValueError('missing release sources')
    for path in (release / 'rows').rglob('*'):
        if path.is_symlink():
            raise ValueError(f'not a release file: {path}')
        if not path.is_dir():
            expected.add(path.relative_to(release).as_posix())
    for line in manifest.decode().splitlines():
        sha, _, name = line.partition('  ')
        if name not in expected:
            raise ValueError(f'foreign or duplicate release entry: {name}')
        expected.remove(name)
        path = release / name
        if not stat.S_ISREG(path.lstat().st_mode):
            raise ValueError(f'not a regular release file: {path}')
        pinned(path, sha)
    if expected:
        raise ValueError(f'unpinned release entries: {sorted(expected)}')


def mandate_word(args):
    """Bind the standing allocation to this tape, release and economic plan.

    The allocation is not recreated from a new schedule, the account's
    current balance or the number of processes. Capture folds its full WAL.
    """
    if args.mandate is None and args.mandate_sha256 is None:
        return None
    if not args.mandate or not args.mandate_sha256:
        raise ValueError('mandate path and digest must be supplied together')
    authorization = json.loads(pinned(args.mandate, args.mandate_sha256))
    if Path(authorization['tape']) != args.tape:
        raise ValueError('mandate belongs to a different custody tape')
    plan = json.loads(pinned(args.plan, args.plan_sha256))
    if plan.get('group', {}).get('native') is not True:
        raise ValueError('funded selection requires native per-claim payouts')
    if authorization['bound'] != {'asset': {'code': 'USD'}, 'loss': '50'}:
        raise ValueError('mandate differs from the standing USD 50 allocation')
    desk = args.release / 'desk'
    word = {k: authorization[k] for k in ('said', 'at', 'given_in', 'bound', 'acting')}
    word['verifier'] = {
        'path': str(desk), 'sha256': list(hashlib.sha256(desk.read_bytes()).digest()),
        'execution_plans': [list(bytes.fromhex(args.plan_sha256))],
        'replay_timeout_ns': authorization['replay_timeout_ns'],
        'custody_tape': list(bytes.fromhex(authorization['tape_sha256'])),
    }
    return json.dumps(word, separators=(',', ':')).encode()


def sockets(tape):
    result = []
    for name in ('live', 'decisions'):
        try:
            s = (tape / name).lstat()
        except FileNotFoundError:
            result.append(None)
            continue
        result.append((s.st_dev, s.st_ino, s.st_ctime_ns) if stat.S_ISSOCK(s.st_mode) else None)
    return tuple(result)


def warn(message):
    print(f'ISSUANCE UNAVAILABLE: {message}', file=sys.stderr, flush=True)


def save(path, state):
    with tempfile.NamedTemporaryFile('w',dir=path.parent,delete=False) as out:
        json.dump(state,out)
        out.flush()
        os.fsync(out.fileno())
    os.replace(out.name,path)
    fd=os.open(path.parent,os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def natural(n):
    return type(n) is int and n>=0


class Recovery:
    """Only verified issuer replay may clear an uncertain writer boundary."""
    def __init__(self,args):
        self.path=args.tape/'.live-desk-issuer.json'
        self.approved=False
        self.buffer=bytearray()
        self.plan=args.plan_sha256
        self.release=args.release_sha256
        self.adopt=None
        self.previous={}
        self.retiring=None
        self.retirement=None
        if self.path.exists():
            old=json.loads(self.path.read_bytes())
            if 'version' not in old:
                if args.adopt_v1 is None:
                    raise ValueError('v1 requires confirmed drain and --adopt-v1 LAST_VERIFIED_SEQ')
                self.adopt=args.adopt_v1
            elif old['version']!=2:
                raise ValueError('unknown issuer checkpoint')
            else:
                self.previous=old
            if old['plan']!=self.plan:
                if args.transition_from!=old['plan'] or not args.prior_plan:
                    raise ValueError('schedule transition requires --prior-plan OLD_PATH --transition-from '+old['plan'])
                self.retiring=old['plan']
        elif args.adopt_v1 is not None or args.transition_from is not None:
            raise ValueError('no prior issuer checkpoint to transition')

    def check(self,row,plan):
        tape=row['tape'];cut=row['cut'];last=row['last_issue'];n=row['issues'];deadline=row['last_before_ns']
        if row['reconciled'] is not True or row['plan']!=plan or not natural(cut) or cut==0 or not natural(n):
            raise ValueError('issuer did not reconcile the pinned plan')
        if not isinstance(tape,str) or len(tape)!=64 or bytes.fromhex(tape).hex()!=tape:
            raise ValueError('invalid tape identity')
        if n==0:
            if last is not None or deadline is not None: raise ValueError('inconsistent empty replay')
        elif not natural(last) or last>=cut or not natural(deadline) or not deadline:
            raise ValueError('incomplete issue replay')
        if self.adopt is not None and last!=self.adopt:
            raise ValueError('v1 last verified receipt differs from replay')
        old=self.previous
        if old:
            if old['tape']!=tape or cut<old['cut']: raise ValueError('foreign or truncated tape')
            if old['plan']==plan:
                if (n==old['issues'] and last!=old['last']) or n<old['issues'] or (old['last'] is not None and (last is None or last<old['last'])):
                    raise ValueError('issuer history regressed')
                if old['pending'] is not None and last!=old['pending']:
                    raise ValueError('missing outstanding receipt')
            elif n:
                raise ValueError('new plan already has history')
        if row.get('recovered_issue') is not None and row['recovered_issue']!=last:
            raise ValueError('recovered receipt is not the last issue')
        return {'version':2,'plan':plan,'release':self.release,'tape':tape,'cut':cut,'issues':n,'last':last,'pending':None}

    def retire(self):
        # Once the original writer has drained, verify even an expired
        # schedule against the committed WAL using the issuer's own parser.
        row=json.loads(self.buffer)
        self.previous=self.check(row,self.retiring)
        if type(row['missed']) is not bool or not natural(row['next_before_ns']):
            raise ValueError('incomplete retirement report')
        if row['recovered_issue'] is not None or (self.path.parent/'.rolling-pending').exists():
            raise ValueError('old pending intent must be resolved on its original plan')
        self.retirement=row
        self.adopt=None
        self.retiring=None
        self.buffer.clear()

    def start(self,row,child,live):
        if row.get('missed',False) is not False:
            raise ValueError('missed rolling window; never backfill')
        self.state=self.check(row,self.plan)
        if self.retirement:
            if self.first_ns<=time.time_ns() or self.first_ns<(self.retirement['last_before_ns'] or 0):
                raise ValueError('new schedule must start in the future after the last issued window')
            self.state['retired']=self.retirement
        elif 'retired' in self.previous:
            self.state['retired']=self.previous['retired']
        tape=self.state['tape'];cut=self.state['cut'];last=self.state['last']
        save(self.path,self.state)
        if not live() or child.poll() is not None: raise ValueError('lost selector or writer during replay')
        child.stdin.write(f'FOLLOW {self.plan} {tape} {cut}\n'.encode())
        child.stdin.flush()
        self.approved=True
        print(f'ISSUER READY plan={self.plan} replay_cut={cut} last_issue={last}',flush=True)

    def read(self,chunk,child,live):
        self.buffer.extend(chunk)
        while b'\n' in self.buffer:
            raw,_,self.buffer=self.buffer.partition(b'\n')
            row=json.loads(raw)
            if not self.approved:
                self.start(row,child,live)
                continue
            state=self.state
            if row['plan']!=self.plan or not natural(row['cut']) or row['cut']<state['cut']:
                raise ValueError('foreign or regressing issuer row')
            state['cut']=row['cut']
            if 'verified_issue' in row:
                seq=row['verified_issue']
                if not natural(seq) or seq!=state['pending'] or seq>=state['cut']:
                    raise ValueError('unexpected verified issue')
                state.update(last=seq, pending=None, issues=state['issues']+1)
            if 'submitted' in row:
                seq=row['submitted']
                if not natural(seq) or state['pending'] is not None or seq<state['cut']:
                    raise ValueError('unexpected submission')
                state['pending']=seq
            if 'submitted' in row or 'verified_issue' in row: save(self.path,state)


def terminate(child):
    if child.poll() is None:
        child.terminate()
    try:
        child.wait(timeout=5)
    except subprocess.TimeoutExpired:
        child.kill()
        child.wait()


def supervise(args, shutdown, lock):
    release, tape = args.release, args.tape
    verify(release, args.release_sha256)
    public = {k: os.environ[k] for k in ('HOME', 'PATH', 'TMPDIR') if k in os.environ}
    public['SEMARB_SOURCES_DIR'] = str(release / 'rows' / 'sources')
    private = public.copy()
    values = dotenv_values('.env', interpolate=False)
    for name in ('IBKR_FLEX_TOKEN', 'IBKR_FLEX_QUERY_ID'):
        if not values.get(name):
            raise ValueError(f'missing statement configuration: {name}')
        private[name] = values[name]
    stop = tape / f'.stop-{os.getpid()}'
    stop.unlink(missing_ok=True)
    capture, desk, issuer = commands(release, tape, args.demand, args.gateway, args.client, stop, args.plan)
    old = sockets(tape)
    children = {}
    selector = selectors.DefaultSelector()
    ready = False
    paused = False
    recovery = None
    retry_at = 0.0
    current = None
    options = dict(stdin=subprocess.DEVNULL, pass_fds=(lock,))
    word = mandate_word(args)
    dispatch = word is not None
    if dispatch:
        # Pass the exact approved bytes into the existing custody boundary;
        # never let the selector or issuer inherit the mandate descriptor.
        with tempfile.TemporaryFile(dir=tape) as source:
            source.write(word)
            source.seek(0)
            capture[2:2] = ['--word', f'/dev/fd/{source.fileno()}']
            desk.extend(['--persist-economic', '--dispatch'])
            writer = subprocess.Popen(capture, env=private, stdin=subprocess.DEVNULL,
                                      pass_fds=(lock, source.fileno()))
    else:
        writer = subprocess.Popen(capture, env=private, **options)
    print(f'capture={writer.pid} release={release.name} tape={tape}', flush=True)
    warn('waiting for fresh writer sockets and LIVE selector')

    def remove(role):
        child = children.pop(role, None)
        if child is not None:
            selector.unregister(child.stdout)
            terminate(child)
            child.stdout.close()
            if child.stdin: child.stdin.close()

    def live():
        return (ready and not shutdown.is_set() and 'desk' in children and children['desk'].poll() is None
                and writer.poll() is None and sockets(tape)==current)

    def launch():
        verify(release, args.release_sha256)
        payload = pinned(args.plan, args.plan_sha256)
        schedule=json.loads(payload)
        if not isinstance(schedule,dict): raise ValueError('invalid plan document')
        command=issuer.copy()
        env=dict(public,SEMARB_SUPERVISED_ISSUER='1')
        role='issuer'
        if recovery.retiring:
            role='retirement'
            recovery.first_ns=schedule['first_ns']
            if not natural(recovery.first_ns) or recovery.first_ns<=time.time_ns():
                raise ValueError('new schedule must start in the future')
            payload=pinned(args.prior_plan,recovery.retiring)
            command[4:]=['--reconcile-only']
            env=public
        # Seal precisely the bytes that passed verification, not a path
        # another deployment can replace before the child reaches open().
        with tempfile.TemporaryFile(dir=tape) as plan:
            plan.write(payload); plan.seek(0)
            if not live(): raise ValueError('lost consumer or writer before issuer launch')
            command[3]=Path(f'/dev/fd/{plan.fileno()}')
            child=subprocess.Popen(command,env=env,stdout=subprocess.PIPE,
                stdin=subprocess.DEVNULL if recovery.retiring else subprocess.PIPE,pass_fds=(lock,plan.fileno()))
        children[role]=child
        selector.register(child.stdout,selectors.EVENT_READ,role)
        print(f'{role}={child.pid} plan={recovery.retiring or args.plan_sha256} awaiting receipts',flush=True)

    try:
        while not shutdown.is_set():
            if writer.poll() is not None:
                warn(f'capture exited {writer.returncode}')
                return 1
            pair = sockets(tape)
            if current and current != pair:
                warn('writer sockets changed; refusing stale session')
                return 1
            if all(pair) and all(a != b for a, b in zip(pair, old)):
                current = pair
            if current and 'desk' not in children and time.monotonic() >= retry_at:
                try:
                    verify(release, args.release_sha256)
                    reader = subprocess.Popen(desk, env=public, stdout=subprocess.PIPE, **options)
                    children['desk'] = reader
                    selector.register(reader.stdout, selectors.EVENT_READ, 'desk')
                    header = bytearray()
                    print(f'desk={reader.pid} dispatch={json.dumps(dispatch)}', flush=True)
                except (OSError, ValueError) as error:
                    warn(f'selector start failed: {error}')
                    retry_at = time.monotonic() + 2
            for key, _ in selector.select(0.25):
                role = key.data
                if role not in children or key.fileobj is not children[role].stdout:
                    continue
                chunk = os.read(key.fd, 65536)
                if role=='retirement':
                    if chunk:
                        recovery.buffer.extend(chunk)
                        continue
                    try:
                        status=children[role].wait(timeout=5)
                        remove(role)
                        if status: raise ValueError(f'prior plan replay exited {status}')
                        recovery.retire()
                        print('RETIRED',json.dumps(recovery.retirement),flush=True)
                        launch()
                    except (OSError, ValueError, KeyError, TypeError,subprocess.TimeoutExpired) as error:
                        remove(role)
                        warn(f'issuer paused during plan transition: {error}')
                    continue
                if not chunk:
                    warn(f'{role} exited or closed stdout, status={children[role].poll()}')
                    if role == 'desk':
                        if 'issuer' in children or 'retirement' in children:
                            remove('issuer')
                            remove('retirement')
                            paused=False  # fresh reader and verified startup required
                        ready = False
                        retry_at = time.monotonic() + 2
                    remove(role)
                    continue
                sys.stdout.buffer.write(chunk)
                sys.stdout.buffer.flush()
                if role=='issuer':
                    try:
                        recovery.read(chunk,children['issuer'],live)
                    except (ValueError,TypeError,KeyError,OSError) as error:
                        warn(f'issuer reconciliation failed: {error}')
                        remove('issuer')
                    continue
                if ready:
                    continue
                header.extend(chunk)
                if b'\n' not in header and len(header) <= 4096:
                    continue
                try:
                    line = bytes(header).split(b'\n', 1)[0]
                    if not line.startswith(b'LIVE '):
                        raise ValueError('expected LIVE header')
                    event = json.loads(line[5:])
                    if event['dispatch'] is not dispatch or type(event['cut']) is not int or event['cut'] <= 0:
                        raise ValueError('LIVE header differs from mandate')
                except (ValueError, KeyError, TypeError) as error:
                    warn(f'bad selector readiness: {error}')
                    remove('desk')
                    retry_at = time.monotonic() + 2
                    continue
                ready = True
                if paused:
                    warn('issuer paused pending explicit recovery')
                    continue
                paused = True
                try:
                    recovery=Recovery(args)
                    launch()
                except (OSError, ValueError, KeyError, TypeError) as error:
                    warn(f'issuer paused: {error}')
    finally:
        remove('issuer')
        remove('retirement')
        remove('desk')
        selector.close()
        if writer.poll() is None:
            stop.touch()
            writer.wait()
        stop.unlink(missing_ok=True)
    return writer.returncode


def run() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ('release', 'tape', 'demand'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--gateway', required=True)
    parser.add_argument('--client', required=True, type=int)
    parser.add_argument('--mandate', type=Path)
    parser.add_argument('--mandate-sha256')
    parser.add_argument('--plan', required=True, type=Path)
    parser.add_argument('--plan-sha256', required=True)
    parser.add_argument('--release-sha256', required=True)
    parser.add_argument('--prior-plan', type=Path)
    parser.add_argument('--transition-from', metavar='PRIOR_PLAN_SHA256')
    parser.add_argument('--adopt-v1', type=int, metavar='LAST_VERIFIED_SEQ')
    args = parser.parse_args()
    os.umask(0o077)
    args.release = args.release.resolve(strict=True)
    args.tape = args.tape.resolve(strict=True)
    args.demand = args.demand.absolute()
    shutdown = threading.Event()
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, lambda *_: shutdown.set())
    with (args.tape / '.live-desk.lock').open('a') as guard:
        fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return supervise(args, shutdown, guard.fileno())


if __name__ == '__main__':
    raise SystemExit(run())
