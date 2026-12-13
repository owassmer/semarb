"""One custodian, one live selector and one pinned prospective issuer.

A standing mandate selects funded execution on the same evidence path.
Only capture owns venue access; only certified programs can be dispatched.

--sources PATH --sources-sha256 HEX pins a schema 1 document. public lists
manifest origins; signed entries name origin, id_env and key_env. A signed
lane includes its public data. hosts maps selected origins to declared hosts.
The optional broker sets origin, gateway (loopback:port or unix:/path),
client, environment (optional Flex pair and optional SEMARB_PRODUCTION_ACCOUNTS),
and exclude_publishers. Account identity does not authorize dispatch.

--check-startup checks the same release, sources, mandate and issuer replay
against an existing tape without taking custody or starting live children.
It cannot attest live broker connectivity, funding or market availability.
"""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import ipaddress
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


def token(name, punctuation='_.-'):
    return (isinstance(name, str) and bool(name) and name.isascii() and name[0].isalnum()
            and all(ch.isalnum() or ch in punctuation for ch in name))


def unique_fields(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise ValueError('duplicate source configuration field')
        out[key] = value
    return out


def broker_flags(broker, declared, demand, private, value):
    fields = {'origin', 'gateway', 'client', 'environment', 'exclude_publishers'}
    if not isinstance(broker, dict) or broker.keys() != fields:
        raise ValueError('invalid brokerage configuration')
    origin = broker['origin']
    sessions = {o for o, rule in declared.items() if rule.get('brokerage_session') is not None}
    # Capture has a single TWS connection setting. Never silently enable
    # another brokerage session from a newly installed manifest.
    if not isinstance(origin, str) or sessions != {origin}:
        raise ValueError('broker must select the unique declared TWS session')
    gateway, client = broker['gateway'], broker['client']
    if type(client) is not int or not 0 < client <= 2147483647 or not isinstance(gateway, str):
        raise ValueError('invalid broker client or gateway')
    if gateway.startswith('unix:'):
        path = gateway.removeprefix('unix:')
        if (not path.startswith('/') or '=' in path or '\0' in path
                or any(part in ('', '.', '..') for part in path.split('/')[1:])):
            raise ValueError('invalid broker socket path')
    else:
        host, _, port = gateway.rpartition(':')
        if host != '[::1]' and not ipaddress.IPv4Address(host).is_loopback:
            raise ValueError('broker gateway must be loopback')
        if not port.isascii() or not port.isdecimal() or len(port) > 5 or not 0 < int(port) <= 65535:
            raise ValueError('invalid broker port')
    flags = ['--server', f'{origin}/tws-api={gateway}', '--tws',
             f'v228..228 +PACEAPI,228,{client}', '--tws-demand', demand]
    exclude = broker['exclude_publishers']
    if (not isinstance(exclude, list) or not all(token(o) for o in exclude)
            or len(set(exclude)) != len(exclude)):
        raise ValueError('invalid publisher exclusions')
    for publisher in exclude:
        flags.extend(['--tws-exclude-publisher', publisher])
    names = broker['environment']
    statement = {'IBKR_FLEX_TOKEN', 'IBKR_FLEX_QUERY_ID'}
    accounts = 'SEMARB_PRODUCTION_ACCOUNTS'
    if (not isinstance(names, list) or not all(isinstance(n, str) for n in names)
            or len(set(names)) != len(names) or set(names) - {accounts} not in (set(), statement)):
        raise ValueError('broker statement bindings must be complete')
    for key in names:
        private[key] = value(key)
    if accounts in names:
        try:
            roster = json.loads(private[accounts], object_pairs_hook=unique_fields)
        except (ValueError, RecursionError):
            raise ValueError('invalid private brokerage roster') from None
        if not isinstance(roster, dict) or roster.keys() != {origin}:
            raise ValueError('brokerage designation must match the selected session')
        ids = roster[origin]
        if (not isinstance(ids, list) or not ids
                or not all(isinstance(i, str) and i and i.strip() == i and i.isprintable() for i in ids)
                or len(set(ids)) != len(ids)):
            raise ValueError('invalid private brokerage roster')
    return flags


def source_profile(args):
    """Resolve the pinned selection against the release, never the set of available keys."""
    profile = json.loads(pinned(args.sources, args.sources_sha256), object_pairs_hook=unique_fields)
    required = {'schema', 'public', 'signed'}
    if (not isinstance(profile, dict) or not required <= profile.keys()
            or profile.keys() - required - {'hosts', 'broker'}
            or type(profile['schema']) is not int or profile['schema'] != 1):
        raise ValueError('invalid source configuration')
    declared = {}
    for path in sorted((args.release / 'rows' / 'sources').glob('*.json')):
        doc = json.loads(path.read_bytes())
        for entry in doc['terms']:
            rule = entry['rule']
            if rule['kind'] == 'feed_manifest':
                origin = doc['origin']
                if not token(origin) or origin in declared:
                    raise ValueError('invalid or duplicate feed manifest')
                declared[origin] = rule

    def checked(origin):
        # The clock is a built-in capture worker, not a venue term.
        if not isinstance(origin, str) or (origin not in declared and origin != 'cloudflare_ntp'):
            raise ValueError('undeclared source origin')
        return origin

    public, signed = profile['public'], profile['signed']
    hosts = profile.get('hosts', {})
    if not isinstance(public, list) or not isinstance(signed, list) or not isinstance(hosts, dict):
        raise ValueError('invalid source collections')
    enabled = {checked(o) for o in public}
    if len(enabled) != len(public):
        raise ValueError('duplicate public origin')
    flags, private = [], {}
    local = None

    def value(key):
        nonlocal local
        if not isinstance(key, str) or not key.isascii() or not key.isidentifier():
            raise ValueError('expected environment variable name')
        if key in os.environ:
            field = os.environ[key]
        else:
            if local is None:
                local = {}
                if Path('.env').is_file():
                    from dotenv import dotenv_values
                    local = dotenv_values('.env', interpolate=False)
            field = local.get(key)
        if not field or not field.strip() or '\0' in field:
            raise ValueError('missing capture environment binding')
        return field

    authenticated = set()
    for i, source in enumerate(signed):
        if not isinstance(source, dict) or source.keys() != {'origin', 'id_env', 'key_env'}:
            raise ValueError('invalid signing configuration')
        origin = checked(source['origin'])
        if (origin not in declared or origin in authenticated or source['id_env'] == source['key_env']
                or 'SEMARB_PRODUCTION_ACCOUNTS' in (source['id_env'], source['key_env'])):
            raise ValueError('invalid or duplicate signing authority')
        authenticated.add(origin)
        # Only the capture binary gets these values, never its argument vector.
        identity, signing = f'SEMARB_CAPTURE_ID_{i}', f'SEMARB_CAPTURE_KEY_{i}'
        private[identity] = value(source['id_env'])
        private[signing] = value(source['key_env'])
        flags.extend(['--key', f'{origin}={identity}:{signing}'])
    enabled.update(authenticated)
    for origin in public:
        if origin not in authenticated:
            flags.extend(['--public', origin])
    if 'broker' in profile:
        broker = profile['broker']
        flags.extend(broker_flags(broker, declared, args.demand, private, value))
        enabled.add(broker['origin'])
    if not enabled:
        raise ValueError('no selected feeds')
    for origin, host in hosts.items():
        if (checked(origin) not in enabled or origin not in declared or not isinstance(host, str)
                or host != declared[origin].get('rest_host') or not token(host, '.-')):
            raise ValueError('host override is not in selected release manifest')
        flags.extend(['--host', f'{origin}={host}'])
    return flags, private


def commands(release, tape, flags, stop, plan):
    return (
        [release / 'capture', tape, *flags, '--stop-file', stop],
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
    if Path(__file__).resolve() != release / 'live_desk.py':
        raise ValueError('supervisor must run from its pinned release')
    expected.add('live_desk.py')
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
    """Bind the standing mandate to this tape, release and economic plan.

    The mandate names the acting origins and states no amount: the bankroll is
    each acting account's balance as its venue reports it. Capture folds its
    full WAL, so reserves and exposure carry across restarts.
    """
    if args.mandate is None and args.mandate_sha256 is None:
        return None
    if not args.mandate or not args.mandate_sha256:
        raise ValueError('mandate path and digest must be supplied together')
    authorization = json.loads(pinned(args.mandate, args.mandate_sha256), object_pairs_hook=unique_fields)
    if Path(authorization['tape']) != args.tape:
        raise ValueError('mandate belongs to a different custody tape')
    plan = json.loads(pinned(args.plan, args.plan_sha256), object_pairs_hook=unique_fields)
    # Native coordinates can be generated from the public population or
    # declared explicitly. The pinned issuer validates the complete law.
    group = plan.get('group')
    payouts = plan.get('payouts')
    generated = isinstance(group, dict) and group.get('native') is True
    explicit = isinstance(payouts, list) and payouts and all(isinstance(row, list) and row for row in payouts)
    if not (generated or explicit):
        raise ValueError('funded selection requires native per-claim payouts')
    # A public declaration or clock does not deliver private balances. Check
    # acquisition at launch, then check fresh observed totals at reconciliation.
    sources = json.loads(pinned(args.sources, args.sources_sha256), object_pairs_hook=unique_fields)
    accounts = {entry['origin'] for entry in sources['signed']}
    if 'broker' in sources:
        accounts.add(sources['broker']['origin'])
    acting = authorization['acting']
    if (not isinstance(acting, list) or not acting or not all(token(o) for o in acting)
            or len(set(acting)) != len(acting) or not set(acting) <= accounts):
        raise ValueError('mandate requires authenticated feeds for every acting origin')
    if 'bound' in authorization:
        raise ValueError('mandate states an amount; the standing mandate has none')
    desk = args.release / 'desk'
    word = {k: authorization[k] for k in ('said', 'at', 'given_in', 'acting')}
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
    def __init__(self, args, word):
        self.path=args.tape/'.live-desk-issuer.json'
        self.custody = None if word is None else bytes(json.loads(word)['verifier']['custody_tape']).hex()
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
        if self.custody is not None and self.custody != tape:
            raise ValueError('mandate and replay identify different tapes')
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

    def payload(self, args):
        payload = pinned(args.plan, self.plan)
        schedule = json.loads(payload, object_pairs_hook=unique_fields)
        if not isinstance(schedule, dict):
            raise ValueError('invalid plan document')
        if schedule.get('schema') == 4:
            group = schedule.get('group')
            if not isinstance(group, dict) or group.get('native') is not True or group.get('sweep') is not True:
                raise ValueError('joint schedule requires native price sweeps')
        if self.retiring:
            self.first_ns = schedule['first_ns']
            if not natural(self.first_ns) or self.first_ns <= time.time_ns():
                raise ValueError('new schedule must start in the future')
            return pinned(args.prior_plan, self.retiring)
        return payload

    def reconcile(self, row):
        if row.get('missed',False) is not False:
            raise ValueError('missed rolling window; never backfill')
        self.state=self.check(row,self.plan)
        if self.retirement:
            if self.first_ns<=time.time_ns() or self.first_ns<(self.retirement['last_before_ns'] or 0):
                raise ValueError('new schedule must start in the future after the last issued window')
            self.state['retired']=self.retirement
        elif 'retired' in self.previous:
            self.state['retired']=self.previous['retired']

    def start(self,row,child,live):
        self.reconcile(row)
        tape=self.state['tape'];cut=self.state['cut'];last=self.state['last']
        save(self.path,self.state)
        if not live() or child.poll() is not None: raise ValueError('lost selector or writer during replay')
        child.stdin.write(f'FOLLOW {self.plan} {tape} {cut}\n'.encode())
        child.stdin.flush()
        self.approved=True
        print(f'ISSUER READY plan={self.plan} replay_cut={cut} last_issue={last}',flush=True)
        if row.get('completion_protocol') is not None:
            print('COMPLETION ' + json.dumps({
                'plan': self.plan, 'cut': cut,
                'completion_protocol': row['completion_protocol'],
            }), flush=True)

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


def prepare(args):
    verify(args.release, args.release_sha256)
    flags, bindings = source_profile(args)
    public = {k: os.environ[k] for k in ('HOME', 'PATH', 'TMPDIR') if k in os.environ}
    public['SEMARB_SOURCES_DIR'] = str(args.release / 'rows' / 'sources')
    return flags, public, public | bindings, mandate_word(args)


def check_startup(args):
    flags, public, _, word = prepare(args)
    if '--tws-demand' in flags:
        # Demand is hot-replaced, not immutable release data. Capture owns
        # subscription validation against the live brokerage allocation.
        if not isinstance(json.loads(args.demand.read_bytes(), object_pairs_hook=unique_fields), dict):
            raise ValueError('invalid demand document')
    recovery = Recovery(args, word)
    while True:
        payload = recovery.payload(args)
        # zstar's audit mode consumes the WAL without acquiring the issuer
        # lock, clearing pending intent, training, or following the writer.
        with tempfile.TemporaryFile() as plan:
            plan.write(payload)
            plan.seek(0)
            cmd = [args.release / 'zstar', 'roll', args.tape,
                   f'/dev/fd/{plan.fileno()}', '--reconcile-only']
            result = subprocess.run(cmd, env=public, pass_fds=(plan.fileno(),), stdin=subprocess.DEVNULL,
                                    capture_output=True, check=False)
        if result.returncode:
            raise ValueError(f'issuer audit failed: exit {result.returncode}')
        if not recovery.retiring:
            break
        recovery.buffer.extend(result.stdout)
        recovery.retire()
    row = json.loads(result.stdout)
    if row.get('missed') is not False or not natural(row.get('next_before_ns')) or row['next_before_ns'] <= time.time_ns():
        raise ValueError('expired or missing next issuer window')
    recovery.reconcile(row)
    print(json.dumps({'check': 'startup', 'release': args.release_sha256, 'sources': args.sources_sha256,
                      'plan': recovery.plan, 'replay_cut': row['cut'], 'issues': row['issues'],
                      'next_before_ns': row['next_before_ns'], 'transition': recovery.retirement is not None,
                      'completion_protocol': row.get('completion_protocol'),
                      'dispatch': False}))
    return 0


def supervise(args, shutdown, lock):
    release, tape = args.release, args.tape
    flags, public, private, word = prepare(args)
    stop = tape / f'.stop-{os.getpid()}'
    stop.unlink(missing_ok=True)
    capture, desk, issuer = commands(release, tape, flags, stop, args.plan)
    old = sockets(tape)
    children = {}
    selector = selectors.DefaultSelector()
    ready = False
    # A clean pipe closure can lose the final acknowledgement. Reopen
    # through the normal replay handshake. A failed proof stays paused.
    issuer_retry_at = 0.0
    recovery = None
    retry_at = 0.0
    current = None
    options = dict(stdin=subprocess.DEVNULL, pass_fds=(lock,))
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
    print(f'capture={writer.pid} release={release.name} tape={tape} sources={args.sources_sha256}', flush=True)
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
        payload = recovery.payload(args)
        command=issuer.copy()
        env=dict(public,SEMARB_SUPERVISED_ISSUER='1')
        role='issuer'
        if recovery.retiring:
            role='retirement'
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
            if live() and issuer_retry_at is not None and time.monotonic() >= issuer_retry_at:
                issuer_retry_at = None
                try:
                    recovery = Recovery(args, word)
                    launch()
                except (OSError, ValueError, KeyError, TypeError) as error:
                    warn(f'issuer paused: {error}')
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
                            issuer_retry_at = 0.0
                        ready = False
                        retry_at = time.monotonic() + 2
                    elif role == 'issuer' and recovery.approved:
                        issuer_retry_at = time.monotonic() + 2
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
                if issuer_retry_at is None:
                    warn('issuer paused pending explicit recovery')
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
    parser.add_argument('--check-startup', action='store_true')
    parser.add_argument('--sources', required=True, type=Path)
    parser.add_argument('--sources-sha256', required=True)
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
    if args.check_startup:
        return check_startup(args)
    shutdown = threading.Event()
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, lambda *_: shutdown.set())
    with (args.tape / '.live-desk.lock').open('a') as guard:
        fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return supervise(args, shutdown, guard.fileno())


if __name__ == '__main__':
    raise SystemExit(run())
