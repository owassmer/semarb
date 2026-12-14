"""Start capture from a pinned release, on pinned sources, under the standing mandate.

    start_capture.py RELEASE TAPE DEMAND --release-sha256 HEX --sources PATH --sources-sha256 HEX
                     --stop-file PATH --floor BYTES [--bus RING=BYTES] [--bindings PATH]...
                     [--mandate PATH --mandate-sha256 HEX] [--check]

It checks every file of the release against the release's manifest, resolves the
feed selection against the release's source declarations, and then replaces
itself with the release's capture. Nothing else is started here: the recorder,
the order auditor and a decider are their own units, and each reaches capture
through the tape, its bus or its submission socket.

--sources PATH --sources-sha256 HEX pins a schema 1 document. public lists
manifest origins; signed entries name origin, id_env and key_env. A signed
lane includes its public data. hosts maps selected origins to declared hosts.
The optional broker sets origin, gateway (loopback:port or unix:/path),
client, environment (optional Flex pair and optional SEMARB_PRODUCTION_ACCOUNTS),
and exclude_publishers. Each named variable is taken from this process's
environment, else from a --bindings file (a JSON object of name to value, such
as the machine's fetched secrets), else from .env in the working directory.
Only capture receives a key, in its environment and never in its arguments.

--mandate PATH --mandate-sha256 HEX pins the standing mandate: said, at,
given_in, acting, tape and tape_sha256 (the digest capture prints when it
starts a tape; absent only for a tape that does not exist yet). It names the acting origins and states
no amount: the bankroll is each acting account's balance as its venue reports
it. Capture receives the word as an inherited descriptor, so no path stands
between the pinned bytes and what capture reads. Without a mandate capture
records and cannot send an order.

--stop-file, --floor and --bus are capture's own and are facts of the machine,
stated by whoever deploys it. --check does everything except start capture and
prints what it would run.
"""
from __future__ import annotations

import argparse
import hashlib
import ipaddress
import json
import os
from pathlib import Path
import tempfile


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
        if not isinstance(origin, str) or origin not in declared:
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
                    local = dict(dotenv_values('.env', interpolate=False))
                # A later file does not replace an earlier file's binding: two files that
                # both state a name are a configuration to refuse, not to resolve.
                for path in args.bindings:
                    stated = json.loads(path.read_bytes(), object_pairs_hook=unique_fields)
                    if not isinstance(stated, dict) or stated.keys() & local.keys():
                        raise ValueError('bindings must be one object per file and state each name once')
                    local.update(stated)
            field = local.get(key)
        if not isinstance(field, str):
            raise ValueError('missing capture environment binding')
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


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f'wrong SHA256: {path}')
    return data


def cited(declaration):
    """Every archived file a source declaration's terms cite."""
    if isinstance(declaration, dict):
        if isinstance(declaration.get('provenance'), list):
            for citation in declaration['provenance']:
                yield citation['file']
        for value in declaration.values():
            yield from cited(value)
    elif isinstance(declaration, list):
        for value in declaration:
            yield from cited(value)


def verify(release, digest):
    """Every file the manifest names is the file it names, and no source declaration is unnamed.

    What a release contains is its manifest's to say. This launcher needs three things of
    it: an executable capture, itself, and everything under rows/. The source declarations
    decide what capture reads and how, and the documents they cite (rows/evidence) are what
    capture records beside each term, so a file there the manifest does not name is refused
    and so is a declaration citing a document the release does not hold: capture would refuse
    it at start anyway, and here the refusal names the release.
    """
    manifest = pinned(release / 'binaries.sha256', digest)
    if Path(__file__).resolve() != release / 'start_capture.py':
        raise ValueError('launcher must run from its pinned release')
    if not (release / 'rows' / 'sources').is_dir():
        raise ValueError('missing release sources')
    rows = set()
    for path in (release / 'rows').rglob('*'):
        if path.is_symlink():
            raise ValueError(f'not a release file: {path}')
        if not path.is_dir():
            rows.add(path.relative_to(release).as_posix())
    named = set()
    for line in manifest.decode().splitlines():
        sha, _, name = line.partition('  ')
        parts = Path(name).parts
        if name in named or not parts or Path(name).is_absolute() or '..' in parts:
            raise ValueError(f'foreign or duplicate release entry: {name}')
        path = release / name
        named.add(name)
        if path.is_symlink() or not path.is_file():
            raise ValueError(f'not a regular release file: {path}')
        pinned(path, sha)
    if not rows <= named:
        raise ValueError(f'unpinned release entries: {sorted(rows - named)}')
    for path in sorted((release / 'rows' / 'sources').glob('*.json')):
        for file in cited(json.loads(path.read_bytes())):
            if f'rows/evidence/{file}' not in named:
                raise ValueError(f'{path.name} cites a document the release does not hold: {file}')
    if not {'capture', 'start_capture.py'} <= named or not os.access(release / 'capture', os.X_OK):
        raise ValueError('missing executable: capture')


def mandate_word(args):
    """The word capture is started with, from the pinned standing mandate, or None.

    The mandate belongs to one custody tape, by path and by the digest of that tape's first
    envelope, and every origin it acts on has an authenticated feed in the pinned sources.
    """
    if args.mandate is None and args.mandate_sha256 is None:
        return None
    if not args.mandate or not args.mandate_sha256:
        raise ValueError('mandate path and digest must be supplied together')
    authorization = json.loads(pinned(args.mandate, args.mandate_sha256), object_pairs_hook=unique_fields)
    if not isinstance(authorization, dict) or 'bound' in authorization:
        raise ValueError('mandate states an amount; the standing mandate has none')
    stated = {'said', 'at', 'given_in', 'acting', 'tape'}
    if not stated <= authorization.keys() <= stated | {'tape_sha256'}:
        raise ValueError('mandate fields are said, at, given_in, acting, tape and tape_sha256')
    if Path(authorization['tape']) != args.tape:
        raise ValueError('mandate belongs to a different custody tape')
    # A public declaration or clock does not deliver private balances.
    sources = json.loads(pinned(args.sources, args.sources_sha256), object_pairs_hook=unique_fields)
    accounts = {entry['origin'] for entry in sources['signed']}
    if 'broker' in sources:
        accounts.add(sources['broker']['origin'])
    acting = authorization['acting']
    if (not isinstance(acting, list) or not acting or not all(token(o) for o in acting)
            or len(set(acting)) != len(acting) or not set(acting) <= accounts):
        raise ValueError('mandate requires authenticated feeds for every acting origin')
    word = {k: authorization[k] for k in ('said', 'at', 'given_in', 'acting')}
    # The word holds on one custody history: the tape whose first envelope has this digest.
    # A mandate without it is for a tape that does not exist yet: capture accepts its word only
    # on a tape that very run begins, and prints the digest every later start must state.
    if 'tape_sha256' in authorization:
        word['tape'] = list(bytes.fromhex(authorization['tape_sha256']))
        if len(word['tape']) != hashlib.sha256().digest_size:
            raise ValueError('mandate tape_sha256 is not a SHA-256 digest')
    return json.dumps(word, separators=(',', ':')).encode()


def prepare(args):
    """Capture's arguments, its environment, and the word it is given, if any."""
    verify(args.release, args.release_sha256)
    flags, bindings = source_profile(args)
    private = {k: os.environ[k] for k in ('HOME', 'PATH', 'TMPDIR') if k in os.environ}
    private['SEMARB_SOURCES_DIR'] = str(args.release / 'rows' / 'sources')
    private.update(bindings)
    argv = [str(args.release / 'capture'), str(args.tape), *map(str, flags),
            '--stop-file', str(args.stop_file), '--floor', str(args.floor)]
    if args.bus is not None:
        argv.extend(['--bus', args.bus])
    if args.ops_carry is not None:
        argv.extend(['--ops-carry', str(args.ops_carry)])
    if args.thread_cpus is not None:
        argv.extend(['--thread-cpus', args.thread_cpus])
    return argv, private, mandate_word(args)


def run() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ('release', 'tape', 'demand'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--release-sha256', required=True)
    parser.add_argument('--sources', required=True, type=Path)
    parser.add_argument('--sources-sha256', required=True)
    parser.add_argument('--stop-file', required=True, type=Path)
    parser.add_argument('--floor', required=True, type=int)
    parser.add_argument('--bus')
    parser.add_argument('--ops-carry', type=int)
    parser.add_argument('--thread-cpus')
    parser.add_argument('--bindings', type=Path, action='append', default=[])
    parser.add_argument('--mandate', type=Path)
    parser.add_argument('--mandate-sha256')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    os.umask(0o077)
    args.release = args.release.resolve(strict=True)
    args.tape = args.tape.resolve(strict=True)
    args.demand = args.demand.absolute()
    argv, private, word = prepare(args)
    if args.check:
        print(json.dumps({'check': 'launch', 'release': args.release_sha256,
                          'sources': args.sources_sha256, 'mandate': args.mandate_sha256,
                          'capture': argv}))
        return 0
    if word is not None:
        # The approved bytes go to capture as an open, already unlinked file. It is the only
        # process that inherits the descriptor.
        with tempfile.TemporaryFile(dir=args.tape) as source:
            source.write(word)
            source.flush()
            source.seek(0)
            handle = os.dup(source.fileno())
        os.set_inheritable(handle, True)
        argv[2:2] = ['--word', f'/dev/fd/{handle}']
    print(f'capture release={args.release.name} tape={args.tape} sources={args.sources_sha256} '
          f'mandate={args.mandate_sha256}', flush=True)
    os.execve(argv[0], argv, private)


if __name__ == '__main__':
    raise SystemExit(run())
