#!/usr/bin/env python3
"""Cut a release from a commit the gate has passed, and start it beside the running capture.

    release.py stage  HOST SHA
    release.py start  HOST SHA --said WORDS --at WHEN --given-in WHERE --acting ORIGIN...
    release.py upgrade HOST SHA --manifest DIGEST
    release.py status HOST
    release.py retire HOST --unit NAME --stop-file PATH [--confirm]

HOST is a file under deploy/hosts: where the gate builds, where the desk runs, the bucket
between them, and what a release contains. Nothing about a host is stated in this file.

stage changes no running process. It requires the commit's release-gate verdict, checks the
binaries against its published digests, lays the release out on the gate from the runner's own mirror
(binaries, launcher, recorder, source declarations, units), writes the manifest every file
is pinned by, and unpacks it on the desk under its commit, checking every file against the
manifest there.

start begins a new tape beside whatever is recording: a fresh tape directory, the mandate as it
was given with no tape digest (capture takes such a word only on a tape that very run begins),
the launcher's own --check, then the unit. It reads the digest of the tape's first envelope from
capture's start line and pins the mandate to it for every later start, with no restart now. A
word capture refuses is reported with capture's reason, and capture is started again on the
same tape without it, so the tape records either way. While another capture runs, the new one's memory
ceiling is what that one leaves and it yields the processor to it; retire lifts both.

upgrade moves the tape capture is recording to a staged release: the release is held to its
manifest, the units and the launcher come from it, and capture restarts on the same tape. The
tape must state the same first envelope after the restart, so the mandate pinned to it holds.

retire stops the old capture by its own stop file, once someone has read what the new tape
holds (status) and says so with --confirm.
"""
from __future__ import annotations

import argparse
import hashlib
import inspect
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

REPO = Path(__file__).resolve().parent.parent


def manifest(files: dict[str, bytes]) -> bytes:
    """The release manifest: one line per file, `sha256  name`, by name."""
    for name in files:
        parts = Path(name).parts
        if not parts or Path(name).is_absolute() or '..' in parts or '\n' in name:
            raise ValueError(f'not a release name: {name!r}')
    return ''.join(f'{hashlib.sha256(files[name]).hexdigest()}  {name}\n'
                   for name in sorted(files)).encode()


def units_to_restart(units, installed, changed, binaries):
    """The units an upgrade on the same tape restarts: each whose unit file changed, or whose
    running process reads a release file that changed. Everything else keeps running.

    `units` and `installed` map each unit file name to its bytes in the new release and as
    installed now. `changed` maps each release link the units name (the host's `current` and
    `decide`) to the release names that differ between the release it names now and the new one.
    What a process reads is what its ExecStart and ExecStartPre lines name under a link; a helper
    the manager runs on reload or stop is read when it runs. Every release binary also reads
    rows/, since it finds rows/sources beside itself (codec terms.rs), and a unit handed the
    release itself runs its launcher, which pins capture and rows/ (start_capture.py). A timer or
    path trigger restarts only for its own file: the job it starts reads the release when it runs.
    A service with no [Install] runs only on demand or when its trigger fires (the shadow catalog,
    the cutover), so no upgrade restarts it."""
    restart = set()
    for name, text in units.items():
        if name.endswith('.service') and b'[Install]' not in text:
            continue
        if installed.get(name) != text:
            restart.add(name)
            continue
        if name.endswith(('.timer', '.path')):
            continue
        reads = set()
        for line in text.decode().splitlines():
            key, _, command = line.partition('=')
            if key.strip() not in ('ExecStart', 'ExecStartPre'):
                continue
            for word in command.split():
                for link in changed:
                    if word == link:
                        reads |= {(link, 'capture'), (link, 'rows/')}
                    elif word.startswith(link + '/'):
                        path = word[len(link) + 1:]
                        reads.add((link, path))
                        if path in binaries:
                            reads.add((link, 'rows/'))
        if any(path == read or (read.endswith('/') and path.startswith(read))
               for link, read in reads for path in changed[link]):
            restart.add(name)
    return restart


def catalog_plan(restart, identity):
    """Whether an upgrade restarts the catalog or builds the new one beside it: (units, shadow).

    `identity` is what the new build's `catalog identity` states for the tape, or None where the
    catalog is not among the units to restart. A build that can restore a Meaning root restarts
    warm. One that cannot would fold the tape before it served System One again, so the serving
    catalog keeps its build and semarb-catalog-shadow builds the new one beside it, until
    semarb-catalog-cutover moves the serving catalog onto it."""
    if identity is None or identity.get('compatible_root') is not None:
        return restart, False
    return restart - {'semarb-catalog.service'}, True


def run(argv, *, stdin: bytes | None = None, check: bool = True) -> str:
    done = subprocess.run(argv, input=stdin, stdout=subprocess.PIPE, check=False)
    if check and done.returncode != 0:
        raise SystemExit(f'failed ({done.returncode}): {shlex.join(map(str, argv[:6]))} ...')
    return done.stdout.decode()


def on_gate(host, script: str, *args: str) -> str:
    gate = host['gate']
    # ssh hands the remote shell one string, so every argument is quoted for that shell.
    return run(['ssh', '-i', os.path.expanduser(gate['key']), '-o', 'BatchMode=yes', gate['ssh'],
                shlex.join(['python3', '-IS', '-', *args])], stdin=script.encode())


def on_desk(host, script: str, *args: str) -> str:
    desk = host['desk']
    command = shlex.join(['sudo', 'python3', '-IS', '-', *args])
    return run(['gcloud', 'compute', 'ssh', desk['instance'], '--project', desk['project'],
                '--zone', desk['zone'], '--command', command], stdin=script.encode())


def ci(*args: str) -> str:
    return run([sys.executable, str(REPO / '.agents' / 'tools' / 'ci.py'), *args])


def release_sources(mirror, sha, destinations, trees):
    """Read the exact tree blobs without starting a git process for each source."""
    import io
    import subprocess

    git = ['git', '--git-dir', str(mirror)]
    paths = dict(destinations)
    for name, directory in trees.items():
        raw = subprocess.check_output([*git, 'ls-tree', '-rz', '--name-only', sha, '--', directory + '/'])
        if not raw:
            raise ValueError(f'the commit has no {directory}')
        for source in raw.decode().split('\0')[:-1]:
            paths[name + source[len(directory):]] = source
    if any('\n' in source for source in paths.values()):
        raise ValueError('newline in release source')
    query = ''.join(f'{sha}:{source}\n' for source in paths.values()).encode()
    reply = io.BytesIO(subprocess.check_output([*git, 'cat-file', '--batch'], input=query))
    files = {}
    for name, source in paths.items():
        header = reply.readline().split()
        if len(header) != 3 or header[1] != b'blob':
            raise ValueError(f'expected a blob for {source}')
        files[name] = reply.read(int(header[2]))
        if reply.read(1) != b'\n':
            raise ValueError(f'incomplete git reply for {source}')
    if reply.read(1):
        raise ValueError('unexpected trailing git output')
    return files


# Runs on the gate: lay the release out from the runner's mirror and its built binaries.
ASSEMBLE = r'''
import fcntl, hashlib, json, os, shutil, subprocess, sys, tarfile, io
from pathlib import Path
host, sha, digests = json.loads(sys.argv[1]), sys.argv[2], json.loads(sys.argv[3])
gate = host['gate']
out = Path(gate['staging']) / sha
out.parent.mkdir(parents=True, exist_ok=True)
lock = (out.parent / (sha + '.lock')).open('a')
fcntl.flock(lock, fcntl.LOCK_EX)
shutil.rmtree(out, ignore_errors=True)
out.mkdir(parents=True)
files = release_sources(gate['mirror'], sha, host['files'], host['trees'])
for binary in host['binaries']:
    built = Path(gate['bins']) / sha[:12] / binary['name']
    data = built.read_bytes()
    stated = digests[binary['name']]
    if hashlib.sha256(data).hexdigest() != stated:
        raise SystemExit(f'{built} is not the file the release gate published')
    files[binary['name']] = data
lines = manifest(files)
executable = {b['name'] for b in host['binaries']} | set(host['executable'])
for name, data in files.items():
    path = out / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    path.chmod(0o700 if name in executable else 0o600)
(out / 'binaries.sha256').write_bytes(lines)
archive = Path(gate['staging']) / f'{sha}.tar'
with tarfile.open(archive, 'w') as tar:
    tar.add(out, arcname=sha)
target = f"{host['bucket']['staging']}/{sha}.tar"
subprocess.run(['gcloud', 'storage', 'cp', '--quiet', str(archive), target], check=True,
               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
print(json.dumps({'manifest': hashlib.sha256(lines).hexdigest(), 'files': len(files), 'archive': target}))
'''

# Runs on the desk as root: unpack under the commit and hold every file to the manifest.
UNPACK = r'''
import fcntl, hashlib, json, os, subprocess, sys, tarfile, tempfile
from pathlib import Path
host, sha, digest = json.loads(sys.argv[1]), sys.argv[2], sys.argv[3]
os.umask(0o077)
releases = Path(host['desk']['releases'])
final = releases / sha
lock = (releases / (sha + '.lock')).open('a')
fcntl.flock(lock, fcntl.LOCK_EX)
with tempfile.TemporaryDirectory(dir=releases) as scratch:
    archive = Path(scratch) / 'release.tar'
    subprocess.run(['gcloud', 'storage', 'cp', '--quiet', f"{host['bucket']['staging']}/{sha}.tar", str(archive)],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    with tarfile.open(archive) as tar:
        for member in tar.getmembers():
            parts = Path(member.name).parts
            if (not (member.isreg() or member.isdir()) or Path(member.name).is_absolute()
                    or '..' in parts or parts[:1] != (sha,)):
                raise SystemExit(f'not a release member: {member.name}')
        tar.extractall(scratch)
    root = Path(scratch) / sha
    lines = (root / 'binaries.sha256').read_bytes()
    if hashlib.sha256(lines).hexdigest() != digest:
        raise SystemExit('the manifest is not the one the gate wrote')
    named = {}
    for line in lines.decode().splitlines():
        want, _, name = line.partition('  ')
        named[name] = want
    found = {p.relative_to(root).as_posix() for p in root.rglob('*') if not p.is_dir()} - {'binaries.sha256'}
    if found != set(named):
        raise SystemExit(f'files and manifest differ: {sorted(found ^ set(named))}')
    for name, want in named.items():
        path = root / name
        if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != want:
            raise SystemExit(f'not the file the manifest names: {name}')
    executable = {b['name'] for b in host['binaries']} | set(host['executable'])
    for name in named:
        (root / name).chmod(0o700 if name in executable else 0o600)
    if final.exists():
        # A concurrent promotion may already be executing this directory.
        if final.is_symlink() or (final / 'binaries.sha256').read_bytes() != lines:
            raise SystemExit('installed release has another manifest')
        subprocess.run(['sha256sum', '--quiet', '-c', 'binaries.sha256'], cwd=final, check=True)
    else:
        os.rename(root, final)
print(json.dumps({'release': str(final), 'files': len(named)}))
'''

# Stop and disable obsolete timers and services before replacing the release link. The
# previous release manifest limits retirement to units installed by this desk.
RETIRE_UNITS = r"""
previous_units = Path(desk['current']) / 'systemd'
for old in sorted([*previous_units.glob('*.timer'), *previous_units.glob('*.path')]):
    if (release / 'systemd' / old.name).exists():
        continue
    timer = units / old.name
    service = timer.with_suffix('.service')
    if timer.exists() or timer.is_symlink():
        sh('systemctl', 'disable', '--now', timer.name)
        timer.unlink(missing_ok=True)
    if not (release / 'systemd' / service.name).exists() and (service.exists() or service.is_symlink()):
        sh('systemctl', 'stop', service.name)
        service.unlink(missing_ok=True)
# A service the new release no longer ships (semarb-desk.service, which became the template
# semarb-desk@.service) stops, and its unit and its drop-ins go.
timer_jobs = {old.stem for old in [*previous_units.glob('*.timer'), *previous_units.glob('*.path')]}
for old in sorted(previous_units.glob('*.service')):
    if old.stem in timer_jobs or (release / 'systemd' / old.name).exists():
        continue
    service = units / old.name
    if service.exists() or service.is_symlink():
        sh('systemctl', 'disable', '--now', service.name)
        service.unlink(missing_ok=True)
    shutil.rmtree(units / (old.name + '.d'), ignore_errors=True)
"""

# Both activation paths transfer all unfinished tapes to the singleton before
# starting it. Also remove dormant boot links left by completed instances.
START_FOLLOWERS = r"""
template = units / 'semarb-recorder@.service'
if template.exists():
    instances = {path.name for path in (units / 'multi-user.target.wants').glob('semarb-recorder@*.service')}
    listed = sh('systemctl', 'list-units', '--all', '--plain', '--no-legend', 'semarb-recorder@*.service')
    instances.update(line.split()[0] for line in listed.splitlines() if line.strip())
    if instances:
        sh('systemctl', 'disable', '--now', *sorted(instances))
    template.unlink()
    sh('systemctl', 'daemon-reload')
def instance(stem):
    # A template (semarb-desk@) runs one writer at a time, as instance a or b: the one enabled
    # for boot, which a handoff moves to the instance it promotes, else a.
    if not stem.endswith('@'):
        return stem
    for name in (stem + 'a', stem + 'b'):
        if sh('systemctl', 'is-enabled', name, check=False).strip() == 'enabled':
            return name
    return stem + 'a'
def unit_file(follower):
    if follower.endswith('.timer'):
        return follower
    return follower.split('@')[0] + '@.service' if '@' in follower else follower + '.service'
# A timer or path trigger starts its own job; a service with no [Install] runs only on demand or
# when its trigger fires (the shadow catalog, the cutover). Neither job is a follower.
triggers = [*(release / 'systemd').glob('*.timer'), *(release / 'systemd').glob('*.path')]
timed = {trigger.stem for trigger in triggers}
followers = sorted([instance(unit.stem) for unit in (release / 'systemd').glob('*.service')
                    if unit.stem != 'semarb-capture' and unit.stem not in timed
                    and '[Install]' in unit.read_text()]
                   + [trigger.name for trigger in triggers])
sh('systemctl', 'enable', 'semarb-capture', *followers)
# A new tape starts every follower; an upgrade restarts only the units it chose (`restart`).
chosen = [unit for unit in followers if restart is None or unit_file(unit) in restart]
if chosen:
    sh('systemctl', 'restart', *chosen)
"""

# Runs on the desk as root: a new tape, its configuration, the launcher's check, the units.
START = r"""
import hashlib, json, os, re, shutil, subprocess, sys, time
from pathlib import Path
host, sha, digest, mandate, genesis = json.loads(sys.argv[1]), sys.argv[2], sys.argv[3], json.loads(sys.argv[4]), sys.argv[5]
os.umask(0o077)
desk = host['desk']
root, config = Path(desk['root']), Path(desk['root']) / 'config'
release = Path(desk['releases']) / sha
units = Path(desk['units'])
def sh(*argv, check=True):
    return subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=check).stdout.decode()
def active(unit):
    return sh('systemctl', 'is-active', unit, check=False).strip()
def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def meminfo(field):
    for line in Path('/proc/meminfo').read_text().splitlines():
        if line.startswith(field + ':'):
            return int(line.split()[1]) * 1024
    raise SystemExit(f'no {field}')
def anon(unit):
    for line in Path(f'/sys/fs/cgroup/system.slice/{unit}/memory.stat').read_text().splitlines():
        if line.startswith('anon '):
            return int(line.split()[1])
    raise SystemExit(f'no anon memory for {unit}')
if sha256(release / 'binaries.sha256') != digest:
    raise SystemExit('the staged release is not the one named')
if active('semarb-capture') == 'active':
    raise SystemExit('semarb-capture is already running; retire it or stop it first')
tape = root / f'tape-{genesis}'
if tape.exists():
    raise SystemExit(f'tape already exists: {tape}')
# The tape capture recorded until now, as its environment names it. Once this tape's capture is
# up, the former tape's ops store goes: a closed tape never restarts, and the tape itself is
# archived whole, so its store is a cache that only takes room (15-36 GB a tape on this box).
former_env = {}
if (config / 'capture.env').exists():
    for line in (config / 'capture.env').read_text().splitlines():
        key, _, value = line.partition('=')
        former_env[key] = value
former_tape = Path(former_env['SEMARB_TAPE']) if former_env.get('SEMARB_TAPE') else None
# Restarting a timer leaves its running service on the previous tape. Retire both
# before replacing capture.env or reclaiming that tape's ops store.
if former_tape is not None:
    previous = Path(desk['current']) / 'systemd'
    timed_units = [name for timer in sorted(previous.glob('*.timer'))
                   for name in (timer.name, timer.with_suffix('.service').name)
                   if (units / name).exists()]
    # A shadow building the former tape's catalog stops with it, and its ready file must not
    # cut the new tape's catalog over.
    timed_units += [unit.name for unit in sorted(previous.glob('*.service'))
                    if '[Install]' not in unit.read_text() and (units / unit.name).exists()]
    if timed_units:
        sh('systemctl', 'stop', *timed_units)
    (Path(desk['root']) / 'catalog-next.ready').unlink(missing_ok=True)
tape.mkdir()
# A tape keeps its exact reader edition across restarts and upgrades.
shutil.copytree(release / 'system-one', tape / 'system-one')
ring = f"/dev/shm/semarb-{tape.name}.ring"
bus = f"{ring}={host['bus']['bytes']}"
mandate_path = config / 'mandate.json'
def environment(mandate_args):
    return ''.join(f'{k}={v}\n' for k, v in {
        'SEMARB_TAPE': tape,
        'SEMARB_RELEASE_SHA256': digest,
        'SEMARB_SOURCES_SHA256': sha256(config / 'sources.json'),
        'SEMARB_DISK_FLOOR_BYTES': host['disk_floor']['bytes'],
        'SEMARB_BUS': bus,
        'SEMARB_RING': ring,
        'SEMARB_OPS': host['ops']['receipts'],
        'SEMARB_OPS_CARRY': host['ops']['carry'],
        'SEMARB_THREAD_CPUS': ';'.join(f'{role}={cpus}' for role, cpus in host['cores']['threads']['roles'].items()) if 'cores' in host else '',
        'SEMARB_MANDATE_ARGS': mandate_args,
    }.items())
(config / 'capture.env').write_text(environment(''))
(config / 'recorder.env').write_text(
    f"SEMARB_TAPES_ARCHIVE={host['bucket']['tapes']}\nSEMARB_BLOB_ARCHIVE={host['bucket']['blobs']}\n")
""" + RETIRE_UNITS + r"""
current = Path(desk['current'])
staged = current.with_name(current.name + '.next')
if staged.is_symlink():
    staged.unlink()
staged.symlink_to(release)
os.replace(staged, current)
# decide's own link follows the release too; `desk` moves it alone.
decide_link = Path(desk['decide'])
decide_staged = decide_link.with_name(decide_link.name + '.next')
if decide_staged.is_symlink():
    decide_staged.unlink()
decide_staged.symlink_to(release)
os.replace(decide_staged, decide_link)
launch = ['/usr/bin/python3', '-IS', str(current / 'start_capture.py'), str(current), str(tape),
          str(config / 'demand.json'), '--release-sha256', digest, '--sources', str(config / 'sources.json'),
          '--sources-sha256', sha256(config / 'sources.json'), '--bindings', '/run/semarb/secrets.json',
          '--bindings', str(config / 'broker.json'), '--stop-file', str(tape / 'stop'),
          '--floor', str(host['disk_floor']['bytes']), '--bus', bus,
          '--ops-carry', str(host['ops']['carry']),
          '--thread-cpus', ';'.join(f'{role}={cpus}' for role, cpus in host['cores']['threads']['roles'].items()) if 'cores' in host else '', '--check']
checked = subprocess.run(launch, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
if checked.returncode != 0:
    raise SystemExit(f'the launcher refuses this configuration: {checked.stderr.decode().strip()[-600:]}')
# While another capture records on this box the new one may use what that one leaves, with room
# for the running one to double, and yields the processor to it.
others = sum(anon(line.split()[0]) for line in sh(
    'systemctl', 'list-units', '--type=service', '--state=active', '--no-legend', '--plain', 'semarb-capture*').splitlines()
    if line.split()[0] != 'semarb-capture.service')
ceiling = meminfo('MemTotal') - 2 * others
if ceiling <= 0:
    raise SystemExit(f'the running capture leaves no memory: {others} bytes in use')
dropin = units / 'semarb-capture.service.d'
dropin.mkdir(exist_ok=True)
(dropin / 'beside.conf').write_text(f'[Service]\nMemoryMax={ceiling}\nCPUWeight=20\n' if others else '')
for unit in sorted([*(release / 'systemd').glob('*.service'), *(release / 'systemd').glob('*.timer')]):
    target = units / unit.name
    if target.is_symlink():
        target.unlink()
    target.write_bytes(unit.read_bytes())
    target.chmod(0o644)
sh('systemctl', 'daemon-reload')
log = root / 'capture.log'
def started(since, waited=120):
    # The digest capture states for this tape on a start after `since` bytes of its log.
    deadline = time.monotonic() + waited
    while time.monotonic() < deadline:
        time.sleep(1)
        if log.exists():
            with log.open('rb') as f:
                f.seek(since)
                found = re.search(rb'capture: tape (\S+) first envelope sha256 ([0-9a-f]{64})', f.read())
            if found and found.group(1).decode() == str(tape):
                return found.group(2).decode()
        if active('semarb-capture') in ('failed', 'activating') and time.monotonic() > deadline - waited + 15:
            break
    return None
def why():
    return sh('tail', '-n', '15', str(root / 'capture.err'), check=False)[-1200:]
if mandate_path.exists():
    os.replace(mandate_path, config / f'mandate.json.before-{genesis}')
mandate_path.write_text(json.dumps(dict(mandate, tape=str(tape)), sort_keys=True))
(config / 'capture.env').write_text(environment(f'--mandate {mandate_path} --mandate-sha256 {sha256(mandate_path)}'))
mark = log.stat().st_size if log.exists() else 0
sh('systemctl', 'start', 'semarb-capture')
first = started(mark)
def restarts():
    return int(sh('systemctl', 'show', 'semarb-capture', '-p', 'NRestarts', '--value').strip() or 0)
def word_taken(before):
    # capture binds the tape's order socket only once it holds a word; it exits on a refused one.
    while True:
        if (tape / 'submissions').exists():
            return True
        if active('semarb-capture') != 'active' or restarts() > before:
            return False
        time.sleep(1)
word, refusal = ('taken', None) if first is not None and word_taken(restarts()) else (None, why())
if word is None:
    # The word was refused (or capture did not start): the tape records without one.
    (config / 'capture.env').write_text(environment(''))
    sh('systemctl', 'reset-failed', 'semarb-capture', check=False)
    mark = log.stat().st_size if log.exists() else 0
    sh('systemctl', 'restart', 'semarb-capture')
    first = started(mark)
    if first is None:
        raise SystemExit('capture did not start, with or without the word: ' + why())
else:
    # Every later start names this tape by its first envelope.
    mandate_path.write_text(json.dumps(dict(mandate, tape=str(tape), tape_sha256=first), sort_keys=True))
    (config / 'capture.env').write_text(environment(f'--mandate {mandate_path} --mandate-sha256 {sha256(mandate_path)}'))
restart = None
""" + START_FOLLOWERS + r"""
former_store = None
if first is not None and former_tape is not None and former_tape != tape and (former_tape / 'ops').is_dir():
    former_store = str(former_tape / 'ops')
    shutil.rmtree(former_tape / 'ops')
# Market history serves restarts on its own tape and is never archived; at about 65 GB an hour
# it is most of a closed tape. A closed tape never restarts, so its history only takes room.
former_history = None
if first is not None and former_tape is not None and former_tape != tape and (former_tape / 'market-publications').is_dir():
    former_history = str(former_tape / 'market-publications')
    shutil.rmtree(former_tape / 'market-publications')
# Everything a tape keeps in shared memory is named for it: its ring, its books' and series'
# cells, and the cells' segments, which grow with the books. A closed tape only holds them, so
# every file named for the former tape goes, and nothing named for this one.
former_shm = []
if first is not None and former_tape is not None and former_tape != tape and former_env.get('SEMARB_RING'):
    former_ring = Path(former_env['SEMARB_RING'])
    named = former_ring.with_suffix('').name + '.'
    own = Path(ring).with_suffix('').name + '.'
    for kept in sorted(former_ring.parent.iterdir()):
        if kept.name.startswith(named) and not kept.name.startswith(own):
            kept.unlink()
            former_shm.append(str(kept))
print(json.dumps({'tape': str(tape), 'first_envelope': first, 'bus': bus, 'word': word, 'refusal': refusal,
                  'memory_ceiling': ceiling if others else None, 'former_store_removed': former_store, 'former_history_removed': former_history, 'former_shared_memory_removed': former_shm,
                  'units': {unit: active(unit) for unit in ['semarb-capture', *followers]}}))
"""

# Runs on the desk as root: the tape capture records moves to another staged release.
UPGRADE = r"""
import fcntl, hashlib, json, os, re, shutil, subprocess, sys, time
from pathlib import Path
host, sha, digest = json.loads(sys.argv[1]), sys.argv[2], sys.argv[3]
desk = host['desk']
root, config = Path(desk['root']), Path(desk['root']) / 'config'
release = Path(desk['releases']) / sha
units = Path(desk['units'])
def sh(*argv, check=True):
    return subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=check).stdout.decode()
if hashlib.sha256((release / 'binaries.sha256').read_bytes()).hexdigest() != digest:
    raise SystemExit('the staged release is not the one named')
lock = (root / 'release.lock').open('a')
fcntl.flock(lock, fcntl.LOCK_EX)
subprocess.run(['sha256sum', '--quiet', '-c', 'binaries.sha256'], cwd=release, check=True)
env_path = config / 'capture.env'
env = dict(line.split('=', 1) for line in env_path.read_text().splitlines() if line)
tape = env['SEMARB_TAPE']
log = root / 'capture.log'
def first_envelopes(text):
    return [m.group(1).decode() for m in re.finditer(
        rb'capture: tape ' + re.escape(tape.encode()) + rb' first envelope sha256 ([0-9a-f]{64})', text)]
before = first_envelopes(log.read_bytes())
if not before:
    raise SystemExit(f'capture never stated the first envelope of {tape}')
# Restart only what this release changes for a running unit (units_to_restart), decided
# before anything moves, so a refusal leaves the desk exactly as it was.
def manifest_of(directory):
    pairs = (line.partition('  ') for line in (directory / 'binaries.sha256').read_text().splitlines())
    return {name: want for want, _, name in pairs}
new = manifest_of(release)
changed = {}
for link in (desk['current'], desk['decide']):
    old = manifest_of(Path(link).resolve(strict=True)) if Path(link).exists() else {}
    changed[link] = {name for name in old.keys() | new.keys() if old.get(name) != new.get(name)}
shipped = {unit.name: unit.read_bytes()
           for unit in [*(release / 'systemd').glob('*.service'), *(release / 'systemd').glob('*.timer'),
                        *(release / 'systemd').glob('*.path')]}
installed = {name: (units / name).read_bytes() if (units / name).is_file() else None for name in shipped}
restart = units_to_restart(shipped, installed, changed, {binary['name'] for binary in host['binaries']})
identity = None
if 'semarb-catalog.service' in restart:
    identity = json.loads(subprocess.run([str(release / 'catalog'), 'identity', '--tape', tape],
                                         stdout=subprocess.PIPE, check=True).stdout)
restart, shadow = catalog_plan(restart, identity)
launched = {k: v for k, v in env.items() if k != 'SEMARB_RELEASE_SHA256'}
env['SEMARB_RELEASE_SHA256'] = digest
env['SEMARB_OPS'] = str(host['ops']['receipts'])
env['SEMARB_OPS_CARRY'] = str(host['ops']['carry'])
env['SEMARB_THREAD_CPUS'] = ';'.join(f'{role}={cpus}' for role, cpus in host['cores']['threads']['roles'].items()) if 'cores' in host else ''
env_path.write_text(''.join(f'{k}={v}\n' for k, v in env.items()))
# What capture's launcher is started with is capture's input too; the release digest it
# states names whichever release it was started from.
if {k: v for k, v in env.items() if k != 'SEMARB_RELEASE_SHA256'} != launched:
    restart.add('semarb-capture.service')
""" + RETIRE_UNITS + r"""
current = Path(desk['current'])
staged = current.with_name(current.name + '.next')
if staged.is_symlink():
    staged.unlink()
staged.symlink_to(release)
os.replace(staged, current)
# decide's own link follows the release too; `desk` moves it alone.
decide_link = Path(desk['decide'])
decide_staged = decide_link.with_name(decide_link.name + '.next')
if decide_staged.is_symlink():
    decide_staged.unlink()
decide_staged.symlink_to(release)
os.replace(decide_staged, decide_link)
for unit in sorted([*(release / 'systemd').glob('*.service'), *(release / 'systemd').glob('*.timer')]):
    target = units / unit.name
    if target.is_symlink():
        target.unlink()
    target.write_bytes(unit.read_bytes())
    target.chmod(0o644)
sh('systemctl', 'daemon-reload')
stated = [before[-1]]
if 'semarb-capture.service' in restart:
    mark = log.stat().st_size
    sh('systemctl', 'restart', 'semarb-capture')
    deadline = time.monotonic() + 180
    stated = []
    while not stated and time.monotonic() < deadline:
        time.sleep(1)
        with log.open('rb') as f:
            f.seek(mark)
            stated = first_envelopes(f.read())
    if not stated:
        raise SystemExit('capture did not state its tape after the upgrade: ' + sh('tail', '-n', '15', str(root / 'capture.err'), check=False)[-1200:])
    if stated[0] != before[-1]:
        raise SystemExit(f'the tape states another first envelope: {stated[0]} after {before[-1]}')
""" + START_FOLLOWERS + r"""
# A catalog restarted onto this build supersedes any shadow still building an earlier one; a
# catalog this build cannot restore warm is built beside the serving one (catalog_plan).
if 'semarb-catalog.service' in restart:
    sh('systemctl', 'stop', 'semarb-catalog-shadow', check=False)
if shadow:
    sh('systemctl', 'restart', 'semarb-catalog-shadow')
print(json.dumps({'tape': tape, 'release': sha, 'first_envelope': stated[0], 'restarted': sorted(restart),
                  'catalog_shadow': shadow,
                  'units': {unit: sh('systemctl', 'is-active', unit, check=False).strip()
                            for unit in ['semarb-capture', *followers]}}))
"""

# Runs on the desk as root: each plane of the desk on whole physical cores of its own. The host file
# states the plan and the sibling groups it was drawn on; the kernel's own groups are read first,
# and a plan that is drawn on other groups, gives one CPU to two planes or splits a core between
# planes is refused before anything is written. Each unit gets a drop-in with its CPUs (and the
# batch plane its priorities), and what runs now takes its CPUs at once, with no restart: a
# restart of the IB gateway asks Owen for a code.
PLACE = r'''
import json, subprocess, sys
from pathlib import Path
host = json.loads(sys.argv[1])
units = Path(host['desk']['units'])
cores = host['cores']
def sh(*argv, check=True):
    return subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=check).stdout.decode()
def cpulist(text):
    cpus = set()
    for part in text.strip().split(','):
        first, _, last = part.partition('-')
        cpus.update(range(int(first), int(last or first) + 1))
    return frozenset(cpus)
system = Path('/sys/devices/system/cpu')
online = cpulist((system / 'online').read_text())
groups = {cpulist((system / f'cpu{c}' / 'topology' / 'thread_siblings_list').read_text()) for c in online}
stated = {cpulist(group) for group in cores['siblings']}
if stated != groups:
    raise SystemExit(f'the host file states sibling groups {sorted(map(sorted, stated))}; this box has {sorted(map(sorted, groups))}')
taken = set()
for plane in cores['planes']:
    cpus = cpulist(plane['cpus'])
    if not cpus <= online:
        raise SystemExit(f"{plane['units']}: CPUs {sorted(cpus - online)} are not online")
    if cpus & taken:
        raise SystemExit(f"{plane['units']}: CPUs {sorted(cpus & taken)} are another plane's")
    split = [sorted(group) for group in groups if group & cpus and not group <= cpus]
    if split:
        raise SystemExit(f"{plane['units']}: the plan splits the cores {split} with another plane")
    taken |= cpus
capture_cpus = next((cpulist(plane['cpus']) for plane in cores['planes'] if 'semarb-capture.service' in plane['units']), frozenset())
for role, cpus in cores.get('threads', {}).get('roles', {}).items():
    if not cpulist(cpus) <= capture_cpus:
        raise SystemExit(f"capture's thread role {role} is given CPUs {sorted(cpulist(cpus) - capture_cpus)} outside capture's plane")
for plane in cores['planes']:
    lines = ['[Service]', f"AllowedCPUs={plane['cpus']}"]
    if plane.get('batch'):
        lines += ['Nice=19', 'IOSchedulingClass=idle']
    for unit in plane['units']:
        dropin = units / f'{unit}.d'
        dropin.mkdir(exist_ok=True)
        (dropin / 'cores.conf').write_text('\n'.join(lines) + '\n')
sh('systemctl', 'daemon-reload')
placed = {}
for plane in cores['planes']:
    for unit in plane['units']:
        # A template's drop-in covers every instance; its running instances take the CPUs now.
        pattern = unit.replace('@.', '@*.')
        names = [line.split()[0] for line in sh('systemctl', 'list-units', '--no-legend', '--plain', '--state=active', pattern, check=False).splitlines() if line.strip()]
        for name in names:
            sh('systemctl', 'set-property', '--runtime', name, f"AllowedCPUs={plane['cpus']}")
            if plane.get('batch'):
                # Nice and the I/O class are a process's own: those running now take them here,
                # later ones from the drop-in.
                procs = Path('/sys/fs/cgroup/system.slice') / name / 'cgroup.procs'
                for pid in procs.read_text().split() if procs.exists() else []:
                    sh('renice', '-n', '19', '-p', pid, check=False)
                    sh('ionice', '-c', '3', '-p', pid, check=False)
            placed[name] = sh('systemctl', 'show', name, '-p', 'EffectiveCPUs', '--value', check=False).strip()
print(json.dumps({'placed': placed}, sort_keys=True))
'''

# Runs on the desk as root: a staged release's decide replaces the running one, and nothing else
# moves. decide follows capture's ring, so capture and its tape go on; a decide that cannot read
# the ring's steps refuses it and exits, and then the link goes back to the decide that was
# running, which is restarted, and the refusal is the answer.
DESK = r'''
import fcntl, hashlib, json, os, runpy, subprocess, sys, time
from pathlib import Path
host, sha, digest = json.loads(sys.argv[1]), sys.argv[2], sys.argv[3]
desk = host['desk']
release = Path(desk['releases']) / sha
link = Path(desk['decide'])
root = Path(desk['root'])
lock = (root / 'release.lock').open('a')
fcntl.flock(lock, fcntl.LOCK_EX)
def sh(*argv, check=True):
    return subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=check).stdout.decode()
if hashlib.sha256((release / 'binaries.sha256').read_bytes()).hexdigest() != digest:
    raise SystemExit('the staged release is not the one named')
if sh('systemctl', 'is-active', 'semarb-capture', check=False).strip() != 'active':
    raise SystemExit('no capture is recording, so there is no ring to follow: start a release instead')
if not link.is_symlink():
    raise SystemExit(f'{link} is not a link yet: the next start or upgrade places it')
if not (Path(desk['units']) / 'semarb-desk@.service').is_file():
    raise SystemExit('decide runs as instances of semarb-desk@.service: upgrade to a release that installs it first')
before = link.resolve(strict=True)
for directory in (before, release):
    subprocess.run(['sha256sum', '--quiet', '-c', 'binaries.sha256'], cwd=directory, check=True)
if before == release:
    raise SystemExit('this decision release is already installed')
env = dict(line.split('=', 1) for line in (root / 'config/capture.env').read_text().splitlines())
tape = Path(env['SEMARB_TAPE'])
health = runpy.run_path(str(release / 'desk_health.py'))
inspect_desk = health['inspect_desk']
previous = inspect_desk(root, tape, 120_000_000_000, False)

def point(target):
    staged = link.with_name(link.name + '.next')
    if staged.is_symlink():
        staged.unlink()
    staged.symlink_to(target)
    os.replace(staged, link)
def switch_and_check(target, warm):
    writer = health['writer'](tape)
    if warm:
        # The idle instance warms beside the writer, bounded by its own cgroup (handoff.py).
        standby = writer[:-1] + ('b' if writer.endswith('a') else 'a')
        done = subprocess.run(['python3', '-IS', str(target / 'handoff.py'), writer, standby, str(tape),
                               str(root / 'desk-decisions.jsonl')],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if done.returncode:
            raise RuntimeError('standby handoff refused: ' + done.stdout.decode()[-600:])
    else:
        sh('systemctl', 'restart', writer)
    deadline = time.monotonic() + 240
    pid = None
    while True:
        status = inspect_desk(root, tape, 120_000_000_000, False)
        current = status['desk']['MainPID']
        if current == '0' or (pid is not None and pid != current):
            raise RuntimeError('decision process exited or restarted')
        pid = current
        if not (Path('/proc') / pid / 'exe').samefile(target / 'decide'):
            raise RuntimeError('unexpected running decision binary')
        # The deploy is judged on what it can break: the new process records a continuous
        # chain. What its decisions are worth is the outcome beside it, never a refusal here.
        if status['health'] == 'advancing':
            return status
        if status['health'] in health['BROKEN']:
            raise RuntimeError(status['health'])
        if time.monotonic() >= deadline:
            raise RuntimeError(f'no recorded decision chain from the new process: {status}')
        time.sleep(1)

old_pid = previous['desk']['MainPID']
warm = old_pid != '0' and (before / 'handoff.py').is_file()
point(release)
try:
    status = switch_and_check(release, warm)
    refused = None
except (OSError, ValueError, KeyError, RuntimeError, subprocess.CalledProcessError) as error:
    refused = str(error)
if refused is not None:
    point(before)
    current_pid = health['show'](health['writer'](tape))['MainPID']
    if old_pid != '0' and old_pid == current_pid:
        raise SystemExit(f'standby rejected before transfer, prior writer retained: {refused}')
    try:
        restored = switch_and_check(before, False)
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.CalledProcessError) as error:
        raise SystemExit(f'{sha} failed: {refused}; rollback to {before} also unavailable: {error}')
    raise SystemExit(f'{sha} failed: {refused}; restored {before} at {restored["last"]}')
print(json.dumps({'decide': sha, 'was': str(before), 'previous': previous, 'availability': status}))
'''

# Runs on the desk as root: what each capture is doing and what the new tape holds.
STATUS = r'''
import json, subprocess, sys
from pathlib import Path
host = json.loads(sys.argv[1])
def sh(*argv):
    return subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False).stdout.decode().strip()
out = {'units': {}}
for line in sh('systemctl', 'list-units', '--type=service', '--all', '--no-legend', 'semarb-*').splitlines():
    name = line.split()[0].lstrip('●').strip() or line.split()[1]
    shown = sh('systemctl', 'show', name, '-p', 'ActiveState', '-p', 'NRestarts', '-p', 'MainPID', '-p', 'MemoryCurrent', '-p', 'ActiveEnterTimestamp')
    out['units'][name] = dict(pair.split('=', 1) for pair in shown.splitlines() if '=' in pair)
env = Path(host['desk']['root']) / 'config' / 'capture.env'
if env.exists():
    tape = dict(line.split('=', 1) for line in env.read_text().splitlines())['SEMARB_TAPE']
    out['tape'] = tape
    out['tape_bytes'] = int(sh('du', '-sb', tape).split()[0])
out['cpu_pressure'] = Path('/proc/pressure/cpu').read_text().splitlines()[0]
out['disk'] = sh('df', '-h', host['desk']['root']).splitlines()[-1]
print(json.dumps(out, indent=1))
'''

# Runs on the desk as root: stop another capture by its own stop file and lift the ceiling.
RETIRE = r'''
import json, subprocess, sys, time
from pathlib import Path
host, unit, stop = json.loads(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
def sh(*argv):
    return subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False).stdout.decode().strip()
if sh('systemctl', 'is-active', 'semarb-capture') != 'active':
    raise SystemExit('the new capture is not running; the old one stays')
stop.touch()
deadline = time.monotonic() + 180
while sh('systemctl', 'is-active', unit) == 'active' and time.monotonic() < deadline:
    time.sleep(1)
state = sh('systemctl', 'is-active', unit)
if state == 'active':
    raise SystemExit(f'{unit} did not stop on its stop file')
sh('systemctl', 'disable', unit)
# A unit with no [Install] section is started at boot only by a wants link made by hand.
wanted = Path(host['desk']['units']) / 'multi-user.target.wants' / (unit if unit.endswith('.service') else f'{unit}.service')
if wanted.is_symlink():
    wanted.unlink()
ceiling = Path(host['desk']['units']) / 'semarb-capture.service.d' / 'beside.conf'
ceiling.write_text('')
sh('systemctl', 'daemon-reload')
sh('systemctl', 'set-property', '--runtime', 'semarb-capture', 'MemoryMax=90%', 'CPUWeight=100')
print(json.dumps({'retired': unit, 'state': state, 'capture': sh('systemctl', 'is-active', 'semarb-capture')}))
'''


def stage(host, sha: str) -> dict:
    verdict = json.loads(ci('--release-gate', '--status', sha, '--json'))
    if verdict.get('state') != 'done':
        # A commit lands on a land gate, which compiles incrementally and publishes no binaries.
        # The release gate builds the shipping binaries in their own target, tests those binaries
        # and publishes them; the runner takes it ahead of queued lands. This waits for it.
        run([sys.executable, str(REPO / '.agents' / 'tools' / 'ci.py'), sha, '--release-gate'],
            check=False)
        verdict = json.loads(ci('--release-gate', '--status', sha, '--json'))
    if verdict.get('state') != 'done' or verdict['verdict'].get('exit_code') != 0:
        raise SystemExit(f'no passing release-gate verdict for {sha}')
    published = verdict['verdict']['published_bins']
    digests = {}
    for binary in host['binaries']:
        name = binary['name']
        if name not in published:
            raise SystemExit(f'release gate for {sha} did not publish {name}')
        digests[name] = published[name]['sha256']
    # The gate writes the manifest with this file's own definition of it.
    assemble = inspect.getsource(manifest) + inspect.getsource(release_sources) + ASSEMBLE
    assembled = json.loads(on_gate(host, assemble, json.dumps(host), sha, json.dumps(digests)))
    unpacked = json.loads(on_desk(host, UNPACK, json.dumps(host), sha, assembled['manifest']))
    return {'sha': sha, **assembled, **unpacked}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest='command', required=True)
    for name in ('stage', 'start', 'upgrade', 'desk', 'status', 'retire', 'place'):
        sub = commands.add_parser(name)
        sub.add_argument('host', type=Path)
        if name in ('stage', 'start', 'upgrade', 'desk'):
            sub.add_argument('sha')
        if name in ('upgrade', 'desk'):
            sub.add_argument('--manifest', required=True, help='the manifest digest stage printed')
        if name == 'start':
            sub.add_argument('--manifest', required=True, help='the manifest digest stage printed')
            sub.add_argument('--said', required=True)
            sub.add_argument('--at', required=True)
            sub.add_argument('--given-in', required=True)
            sub.add_argument('--acting', required=True, nargs='+')
            sub.add_argument('--genesis', required=True, help='the new tape directory suffix, a UTC time')
        if name == 'retire':
            sub.add_argument('--unit', required=True)
            sub.add_argument('--stop-file', required=True)
            sub.add_argument('--confirm', action='store_true')
    args = parser.parse_args()
    host = json.loads(args.host.read_bytes())
    if args.command == 'stage':
        sha = run(['git', '-C', str(REPO), 'rev-parse', '--verify', f'{args.sha}^{{commit}}']).strip()
        print(json.dumps(stage(host, sha), indent=1))
    elif args.command == 'start':
        mandate = {'said': args.said, 'at': args.at, 'given_in': args.given_in, 'acting': args.acting}
        print(on_desk(host, START, json.dumps(host), args.sha, args.manifest, json.dumps(mandate), args.genesis).strip())
        print(on_desk(host, PLACE, json.dumps(host)).strip())
    elif args.command == 'upgrade':
        # The desk decides what to restart with this file's own definitions of it.
        script = inspect.getsource(units_to_restart) + inspect.getsource(catalog_plan) + UPGRADE
        print(on_desk(host, script, json.dumps(host), args.sha, args.manifest).strip())
        print(on_desk(host, PLACE, json.dumps(host)).strip())
    elif args.command == 'desk':
        print(on_desk(host, DESK, json.dumps(host), args.sha, args.manifest).strip())
        print(on_desk(host, PLACE, json.dumps(host)).strip())
    elif args.command == 'place':
        print(on_desk(host, PLACE, json.dumps(host)).strip())
    elif args.command == 'status':
        print(on_desk(host, STATUS, json.dumps(host)).strip())
    else:
        if not args.confirm:
            raise SystemExit('read `release.py status` for the new tape first, then pass --confirm')
        print(on_desk(host, RETIRE, json.dumps(host), args.unit, args.stop_file).strip())
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
