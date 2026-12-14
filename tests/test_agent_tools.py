"""The operational tools under .agents/tools, held to what each says it does."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".agents" / "tools"
DEPLOY = ROOT / "deploy"


def run_tool(name: str, *args: object) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(TOOLS / name), *map(str, args)], capture_output=True, text=True, timeout=300,
    )


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


# The launcher is run as it is deployed: a real process that replaces itself with the
# release's capture. Here capture is a script that writes down what it was started with.
# (The interpreter that runs that script adds LC_CTYPE and __CF_USER_TEXT_ENCODING itself.)
CAPTURE = r"""
import json, os, sys
from pathlib import Path
args = sys.argv[1:]
assert 'UNRELATED_PRIVATE' not in os.environ
word = None
if '--word' in args:
    at = args.index('--word')
    word = json.loads(Path(args[at + 1]).read_bytes())
    args[at + 1] = '<descriptor>'
Path('started').write_text(json.dumps({
    'args': args, 'word': word, 'cwd': os.getcwd(),
    'environment': sorted(k for k in os.environ if k not in ('HOME', 'PATH', 'TMPDIR', '__CF_USER_TEXT_ENCODING', 'LC_CTYPE')),
    'sources_dir': os.environ.get('SEMARB_SOURCES_DIR')}))
Path('started-values').write_text(json.dumps(dict(os.environ)))
"""


def release(root):
    (root / 'rows/sources').mkdir(parents=True)
    (root / 'rows/sources/test.json').write_text(json.dumps({
        'origin': 'ibkr', 'terms': [{'rule': {'kind': 'feed_manifest', 'brokerage_session': {}}}]}))
    (root / 'rows/sources/future.json').write_text(json.dumps({
        'origin': 'future-feed', 'terms': [{'rule': {'kind': 'feed_manifest', 'rest_host': 'example.test'}}]}))
    (root / 'sources').write_text(json.dumps({
        'schema': 1, 'public': ['future-feed'], 'signed': [],
        'broker': {'origin': 'ibkr', 'gateway': '127.0.0.1:4001', 'client': 17,
                   'environment': ['IBKR_FLEX_TOKEN', 'IBKR_FLEX_QUERY_ID'], 'exclude_publishers': ['KALSHI']}}))
    (root / 'tape').mkdir()
    (root / 'demand').write_text('{}')
    (root / '.env').write_text('IBKR_FLEX_TOKEN=test-only\nIBKR_FLEX_QUERY_ID=test-fixture\n')
    (root / 'capture').write_text(f'#!{sys.executable}\n' + CAPTURE)
    (root / 'capture').chmod(0o700)
    (root / 'order_audit').write_text('a second release binary this launcher never starts')
    (root / 'start_capture.py').write_bytes((DEPLOY / 'start_capture.py').read_bytes())
    manifest = root / 'binaries.sha256'
    manifest.write_text(''.join(f'{digest(root / p)}  {p}\n' for p in (
        'capture', 'order_audit', 'start_capture.py', 'rows/sources/test.json', 'rows/sources/future.json')))
    return [sys.executable, str(root / 'start_capture.py'), str(root), str(root / 'tape'), str(root / 'demand'),
            '--release-sha256', digest(manifest), '--sources', str(root / 'sources'),
            '--sources-sha256', digest(root / 'sources'),
            '--stop-file', str(root / 'stop'), '--floor', '4096']


def launch(root, cmd):
    return subprocess.run(cmd, cwd=root, capture_output=True, timeout=20,
                          env=dict(os.environ, UNRELATED_PRIVATE='test'))


def started(root):
    return json.loads((root / 'started').read_text())


def refused(root, cmd, reason=None):
    p = launch(root, cmd)
    assert p.returncode != 0 and not (root / 'started').exists()
    assert b'test-private' not in p.stderr + p.stdout
    if reason is not None:
        assert reason in p.stderr, p.stderr
    return p


def repin_sources(root, cmd, profile):
    (root / 'sources').write_text(json.dumps(profile))
    cmd[cmd.index('--sources-sha256') + 1] = digest(root / 'sources')


def repin_release(root, cmd, names):
    manifest = root / 'binaries.sha256'
    manifest.write_text(''.join(f'{digest(root / p)}  {p}\n' for p in names))
    cmd[cmd.index('--release-sha256') + 1] = digest(manifest)


def test_the_launcher_starts_nothing_but_capture_and_takes_no_flag_that_arms_it() -> None:
    # `--ops` too: capture writes no full checkpoint; the checkpoint oneshot does.
    for flag in ('--dispatch', '--word', '--persist-economic', '--plan', '--ops'):
        result = subprocess.run(
            [sys.executable, str(DEPLOY / 'start_capture.py'), 'release', 'tape', 'demand',
             '--sources', 'sources', '--sources-sha256', '2' * 64, '--release-sha256', '1' * 64,
             '--stop-file', 'stop', '--floor', '1', flag], capture_output=True, text=True, timeout=60)
        assert result.returncode == 2
        assert f'unrecognized arguments: {flag}' in result.stderr


def test_capture_is_started_with_the_selected_feeds_and_the_machines_own_settings():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        p = launch(root, cmd + ['--bus', '/dev/shm/ring=1048576', '--ops-carry', '100000', '--thread-cpus', 'applier=0,8;*=1-3'])
        assert p.returncode == 0, p.stderr
        seen = started(root)
        assert seen['args'][0] == str(root / 'tape')
        assert seen['args'][-10:] == ['--stop-file', str(root / 'stop'), '--floor', '4096',
                                      '--bus', '/dev/shm/ring=1048576', '--ops-carry', '100000',
                                      '--thread-cpus', 'applier=0,8;*=1-3']
        assert '--word' not in seen['args'] and seen['word'] is None
        assert seen['args'][seen['args'].index('--public') + 1] == 'future-feed'
        assert seen['args'][seen['args'].index('--server') + 1] == 'ibkr/tws-api=127.0.0.1:4001'
        assert seen['sources_dir'] == str(root / 'rows' / 'sources')
        assert seen['environment'] == ['IBKR_FLEX_QUERY_ID', 'IBKR_FLEX_TOKEN', 'SEMARB_SOURCES_DIR']
        assert digest(root / 'sources') in p.stdout.decode()


def test_check_prints_the_launch_and_starts_nothing():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        p = launch(root, cmd + ['--check'])
        assert p.returncode == 0 and not (root / 'started').exists()
        row = json.loads(p.stdout)
        assert row['check'] == 'launch' and row['capture'][0] == str(root / 'capture')
        assert row['capture'][1] == str(root / 'tape') and row['mandate'] is None


def test_signed_and_public_lanes_use_one_writer_and_private_bindings(monkeypatch):
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        (root / '.env').unlink()
        # The remote host runs without dotenv or a site-packages directory.
        cmd.insert(1, '-S')
        profile = json.loads((root / 'sources').read_text())
        profile['signed'] = [{'origin': 'future-feed', 'id_env': 'TEST_ID', 'key_env': 'TEST_KEY'}]
        profile['hosts'] = {'future-feed': 'example.test'}
        profile['broker']['gateway'] = 'unix:/run/broker/stream'
        profile['broker']['environment'].append('SEMARB_PRODUCTION_ACCOUNTS')
        monkeypatch.setenv('SEMARB_PRODUCTION_ACCOUNTS', json.dumps({'ibkr': ['test-private']}))
        repin_sources(root, cmd, profile)
        for name, value in {'TEST_KEY': 'test-private', 'TEST_ID': 'test-id',
                            'IBKR_FLEX_TOKEN': 'test-private', 'IBKR_FLEX_QUERY_ID': 'example'}.items():
            monkeypatch.setenv(name, value)
        p = launch(root, cmd)
        assert p.returncode == 0, p.stderr
        flags = started(root)['args']
        assert flags.count('--public') == 0 and flags.count('--key') == 1
        assert flags[flags.index('--key') + 1] == 'future-feed=SEMARB_CAPTURE_ID_0:SEMARB_CAPTURE_KEY_0'
        assert flags[flags.index('--host') + 1] == 'future-feed=example.test'
        assert flags[flags.index('--tws-exclude-publisher') + 1] == 'KALSHI'
        assert flags[flags.index('--server') + 1] == 'ibkr/tws-api=unix:/run/broker/stream'
        # Capture holds the keys under the launcher's own names; neither the caller's
        # variable names nor any value reaches its arguments or the launcher's output.
        values = json.loads((root / 'started-values').read_text())
        assert values['SEMARB_CAPTURE_KEY_0'] == 'test-private' and values['SEMARB_CAPTURE_ID_0'] == 'test-id'
        assert 'TEST_KEY' not in values and 'TEST_ID' not in values
        assert json.loads(values['SEMARB_PRODUCTION_ACCOUNTS']) == {'ibkr': ['test-private']}
        assert b'test-private' not in p.stdout + p.stderr
        assert 'test-private' not in (root / 'started').read_text()


def test_broker_roster_is_scoped_explicit_and_never_logged(monkeypatch):
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        profile = json.loads((root / 'sources').read_text())
        key = 'SEMARB_PRODUCTION_ACCOUNTS'
        profile['broker']['environment'] = [key]
        repin_sources(root, cmd, profile)
        monkeypatch.delenv(key, raising=False)
        for raw in [None, 'test-private', '{"foreign":["test-private"]}', '{"ibkr":[]}',
                    '{"ibkr":["test-private","test-private"]}', '{"ibkr":[" test-private"]}',
                    '{"ibkr":["test-private"],"ibkr":["test-private"]}']:
            if raw is not None:
                monkeypatch.setenv(key, raw)
            refused(root, cmd)
        monkeypatch.setenv(key, '{"ibkr":["test-private"]}')
        p = launch(root, cmd)
        assert p.returncode == 0 and b'test-private' not in p.stdout + p.stderr
        assert 'test-private' not in (root / 'started').read_text()


def test_public_only_requires_no_broker_or_private_configuration():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        (root / '.env').unlink()
        repin_sources(root, cmd, {'schema': 1, 'public': ['future-feed'], 'signed': []})
        assert launch(root, cmd).returncode == 0
        assert started(root)['args'][1:-4] == ['--public', 'future-feed']
        assert started(root)['environment'] == ['SEMARB_SOURCES_DIR']


def test_all_declared_origins_and_independent_gateway(monkeypatch, tmp_path):
    from runpy import run_path
    from types import SimpleNamespace

    launcher = run_path(str(DEPLOY / 'start_capture.py'))
    monkeypatch.chdir(tmp_path)
    manifests = [json.loads(p.read_bytes()) for p in (ROOT / 'rows/sources').glob('*.json')]
    origins = {m['origin'] for m in manifests if any(t['rule']['kind'] == 'feed_manifest' for t in m['terms'])}
    # Every origin a capture can be asked for is one a declaration names, the clock included.
    assert 'cloudflare_ntp' in origins
    signed = []
    for i, name in enumerate(('kalshi', 'polymarket-us', 'coinbase')):
        signed.append({'origin': name, 'id_env': f'TEST_ID_{i}', 'key_env': f'TEST_KEY_{i}'})
        monkeypatch.setenv(f'TEST_ID_{i}', f'test-id-{i}')
        monkeypatch.setenv(f'TEST_KEY_{i}', f'test-private-{i}')
    sources = tmp_path / 'sources'
    profile = {'schema': 1, 'public': sorted(origins), 'signed': signed,
               'hosts': {'kalshi': 'external-api.kalshi.com'},
               'broker': {'origin': 'ibkr', 'gateway': '[::1]:4001', 'client': 17,
                          'environment': [], 'exclude_publishers': ['KALSHI']}}
    sources.write_text(json.dumps(profile))
    args = SimpleNamespace(sources=sources, sources_sha256=digest(sources), release=ROOT,
                           demand=tmp_path / 'demand', bindings=[])
    flags, private = launcher['source_profile'](args)
    assert flags.count('--key') == 3 and flags.count('--public') == len(origins) - 3
    assert flags.count('--tws') == 1 and flags.count('--server') == 1
    assert len(private) == 6 and 'test-private' not in str(flags)
    for i, entry in enumerate(signed):
        assert f"{entry['origin']}=SEMARB_CAPTURE_ID_{i}:SEMARB_CAPTURE_KEY_{i}" in flags
        assert private[f'SEMARB_CAPTURE_KEY_{i}'] == f'test-private-{i}'
    assert 'kalshi=external-api.kalshi.com' in flags
    assert 'KALSHI' in flags


def test_reject_invalid_sources_before_start(monkeypatch):
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        profile = json.loads((root / 'sources').read_text())
        monkeypatch.delenv('SEMARB_TEST_MISSING', raising=False)
        (root / 'sources').write_text('{}')
        refused(root, cmd)
        broker = profile['broker']
        for bad in [dict(profile, public=['unknown']), dict(profile, public=['future-feed'] * 2),
                    dict(profile, public=['future-feed'], hosts={'future-feed': 'wrong.test'}),
                    dict(profile, broker=dict(broker, exclude_publishers=['KALSHI', 'KALSHI'])),
                    dict(profile, broker=dict(broker, environment=['IBKR_FLEX_TOKEN'])),
                    dict(profile, signed=[{'origin': 'future-feed', 'id_env': 'SEMARB_TEST_MISSING', 'key_env': 'KEY'}]),
                    dict(profile, extra_flag='--word')]:
            repin_sources(root, cmd, bad)
            refused(root, cmd)
        for gateway in ['192.0.2.2:4001', 'localhost:4001', '127.0.0.1:65536', 'unix:relative',
                        'unix:/tmp/../bad', 'unix:/tmp/a=b', 'unix:/tmp/\x00', 'unix://bad']:
            repin_sources(root, cmd, dict(profile, broker=dict(broker, gateway=gateway)))
            refused(root, cmd)


def test_keys_are_read_from_binding_files_when_the_environment_does_not_state_them(monkeypatch):
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        (root / '.env').unlink()
        for name in ('IBKR_FLEX_TOKEN', 'IBKR_FLEX_QUERY_ID', 'TEST_ID', 'TEST_KEY'):
            monkeypatch.delenv(name, raising=False)
        profile = json.loads((root / 'sources').read_text())
        profile['signed'] = [{'origin': 'future-feed', 'id_env': 'TEST_ID', 'key_env': 'TEST_KEY'}]
        repin_sources(root, cmd, profile)
        (root / 'secrets.json').write_text(json.dumps({'TEST_ID': 'test-id', 'TEST_KEY': 'test-private'}))
        (root / 'broker.json').write_text(json.dumps(
            {'IBKR_FLEX_TOKEN': 'test-private', 'IBKR_FLEX_QUERY_ID': 'example'}))
        files = ['--bindings', str(root / 'secrets.json'), '--bindings', str(root / 'broker.json')]
        refused(root, cmd + files[:2])
        p = launch(root, cmd + files)
        assert p.returncode == 0, p.stderr
        values = json.loads((root / 'started-values').read_text())
        assert values['SEMARB_CAPTURE_KEY_0'] == 'test-private' and values['IBKR_FLEX_QUERY_ID'] == 'example'
        assert '--bindings' not in started(root)['args']
        assert b'test-private' not in p.stdout + p.stderr
        # Two files that both state a name are refused, whichever value either gives.
        (root / 'started').unlink()
        (root / 'broker.json').write_text(json.dumps(
            {'IBKR_FLEX_TOKEN': 'test-private', 'IBKR_FLEX_QUERY_ID': 'example', 'TEST_KEY': 'test-private'}))
        refused(root, cmd + files, b'state each name once')


def test_the_standing_mandate_reaches_capture_as_the_word_for_its_own_tape():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        path = root / 'mandate'
        mandate = {'tape': str(root / 'tape'), 'tape_sha256': 'aa' * 32, 'acting': ['ibkr'],
                   'said': 'trade the full bankroll', 'at': '2026-12-13', 'given_in': 'operator'}

        def pin(document):
            path.write_text(json.dumps(document))
            return cmd + ['--mandate', str(path), '--mandate-sha256', digest(path)]

        # A mandate that states an amount, acts where no feed is authenticated, belongs to
        # another tape, or carries a field this launcher does not know starts nothing.
        refused(root, pin(dict(mandate, bound={'asset': 'USD', 'loss': '50'})), b'states an amount')
        refused(root, pin(dict(mandate, acting=['ibkr', 'future-feed'])), b'authenticated feeds')
        refused(root, pin(dict(mandate, tape=str(root / 'other'))), b'different custody tape')
        refused(root, pin(dict(mandate, replay_timeout_ns=1)), b'mandate fields')
        refused(root, pin(dict(mandate, tape_sha256='aa' * 31)), b'not a SHA-256 digest')
        refused(root, pin(mandate)[:-2], b'supplied together')
        wrong = pin(mandate)
        wrong[-1] = '0' * 64
        refused(root, wrong, b'wrong SHA256')

        p = launch(root, pin(mandate))
        assert p.returncode == 0, p.stderr
        seen = started(root)
        # The word is the mandate's own words, the acting origins and the tape's digest, read
        # by capture from a descriptor: no file of it is left on the tape.
        assert seen['word'] == {'said': 'trade the full bankroll', 'at': '2026-12-13', 'given_in': 'operator',
                                'acting': ['ibkr'], 'tape': [170] * 32}
        assert seen['args'][1:3] == ['--word', '<descriptor>']
        assert sorted(p.name for p in (root / 'tape').iterdir()) == []
        assert digest(path) in p.stdout.decode()
        # A mandate for a tape that does not exist yet states no digest, and neither does its
        # word: capture holds such a word to a tape that very run begins.
        (root / 'started').unlink()
        fresh = {k: v for k, v in mandate.items() if k != 'tape_sha256'}
        assert launch(root, pin(fresh)).returncode == 0
        assert 'tape' not in started(root)['word']


def test_every_release_file_is_the_one_the_manifest_names():
    with tempfile.TemporaryDirectory(dir='/tmp') as temp:
        root = Path(temp).resolve()
        cmd = release(root)
        names = ['capture', 'order_audit', 'start_capture.py', 'rows/sources/test.json', 'rows/sources/future.json']
        # A changed launcher, a launcher from outside the release, a changed binary the
        # launcher never starts, an unnamed source declaration, and a manifest that does not
        # name capture: each is refused before anything starts.
        with (root / 'start_capture.py').open('a') as out:
            out.write('\n# another revision\n')
        refused(root, cmd, b'wrong SHA256')
        (root / 'start_capture.py').write_bytes((DEPLOY / 'start_capture.py').read_bytes())
        outside = cmd.copy()
        outside[1] = str(DEPLOY / 'start_capture.py')
        refused(root, outside, b'pinned release')
        (root / 'order_audit').write_text('changed')
        refused(root, cmd, b'wrong SHA256')
        repin_release(root, cmd, names)
        (root / 'rows/sources/unnamed.json').write_text('{}')
        refused(root, cmd, b'unpinned release entries')
        (root / 'rows/sources/unnamed.json').unlink()
        repin_release(root, cmd, names[1:])
        refused(root, cmd, b'missing executable: capture')
        repin_release(root, cmd, names + ['../outside'] if (root.parent / 'outside').exists() else names + ['capture'])
        refused(root, cmd, b'foreign or duplicate release entry')
        # A declaration citing a document the release does not hold is refused, and taken
        # once the document is in the release under the manifest.
        (root / 'rows/sources/future.json').write_text(json.dumps({
            'origin': 'future-feed', 'terms': [
                {'rule': {'kind': 'feed_manifest', 'rest_host': 'example.test'},
                 'provenance': [{'doc_key': 'rules', 'sha256': '0' * 64, 'file': 'sources/rules.md'}]}]}))
        repin_release(root, cmd, names)
        refused(root, cmd, b'cites a document the release does not hold: sources/rules.md')
        (root / 'rows/evidence/sources').mkdir(parents=True)
        (root / 'rows/evidence/sources/rules.md').write_text('the rules')
        refused(root, cmd, b'unpinned release entries')
        repin_release(root, cmd, names + ['rows/evidence/sources/rules.md'])
        assert launch(root, cmd).returncode == 0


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

