"""Supervised point-to-point Gateway link. Never bind a TCP listener on the desk host."""
from __future__ import annotations

import argparse
import ipaddress
import os
from pathlib import PurePosixPath
import shlex
import subprocess

# Executed as the same login that owns the forwarded OpenSSH socket. Do not
# unlink a listener that another session is using or follow a replaced path.
PREPARE = r'''
import os, pathlib, stat, sys
path = pathlib.Path(sys.argv[1])
parent = path.parent
parent.mkdir(exist_ok=True, mode=0o700)
s = parent.lstat()
if not stat.S_ISDIR(s.st_mode) or s.st_uid != os.geteuid() or s.st_mode & 0o077:
    sys.exit('private Gateway directory required')
try:
    old = path.lstat()
except FileNotFoundError:
    sys.exit(0)
if not stat.S_ISSOCK(old.st_mode) or old.st_uid != os.geteuid():
    sys.exit('unexpected Gateway socket owner or type')
with open('/proc/net/unix') as sockets:
    for line in sockets:
        fields = line.split(maxsplit=7)
        if len(fields) == 8 and fields[7].rstrip() == str(path):
            sys.exit('Gateway link already active')
if path.lstat() != old:
    sys.exit('Gateway socket changed')
path.unlink()
'''


def command(cloud, project, zone, instance, remote, host, port):
    path = PurePosixPath(remote)
    if (not path.is_absolute() or '..' in path.parts or ':' in remote or '\n' in remote
            or str(path) != remote or len(path.parts) < 3 or len(remote.encode()) >= 108):
        raise ValueError('expected an absolute private socket path')
    if not ipaddress.IPv4Address(host).is_loopback or not 0 < port <= 65535:
        raise ValueError('expected local Gateway address')
    ssh = [cloud, 'compute', 'ssh', instance, '--project', project, '--zone', zone,
           '--quiet', '--strict-host-key-checking=yes', '--ssh-flag=-oBatchMode=yes',
           '--ssh-flag=-oServerAliveInterval=15', '--ssh-flag=-oServerAliveCountMax=3',
           '--ssh-flag=-oExitOnForwardFailure=yes']
    check = ssh + ['--command', shlex.join(['python3', '-c', PREPARE, remote])]
    link = ssh + ['--ssh-flag=-N', '--ssh-flag=-T', f'--ssh-flag=-R{remote}:{host}:{port}']
    return check, link


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ('cloud', 'project', 'zone', 'instance', 'remote', 'host'):
        parser.add_argument(name)
    parser.add_argument('port', type=int)
    prepare, forward = command(**vars(parser.parse_args()))
    subprocess.run(prepare, check=True, stdin=subprocess.DEVNULL, timeout=60)
    os.execv(forward[0], forward)
