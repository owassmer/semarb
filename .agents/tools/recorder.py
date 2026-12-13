"""Archive a tape's sealed files to object storage and leave a receipt for each.

The recorder is outside the decision path. It reads a tape directory that
capture writes, uploads every sealed file to one bucket prefix, checks the
stored object against the bytes it read, and writes a receipt beside the tape:

    TAPE/archive/<file name>.receipt
    uri=gs://BUCKET/PREFIX/<file name>
    bytes=<length>
    sha256=<lower hex>
    md5=<base64, as the bucket states it>
    generation=<the stored object's generation>

It never deletes or rewrites a tape file. The tape writer is the only process
that removes one, and it does so only after it has matched a receipt's sha256
and byte count against its own sealed receipt for that file.

Which files are sealed: in each store (custody_, ledger_, seg_) every file but
the highest-numbered one, which the writer still has open. A market segment is
uploaded once it is in its compacted columnar form, so the object that is kept
is the file that stays on disk.

The process wakes when the directory changes (inotify), not on a timer.

    recorder.py TAPE gs://BUCKET/PREFIX
"""
from __future__ import annotations

import base64
import ctypes
import ctypes.util
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request

STORES = ('custody_', 'ledger_', 'seg_')
COLUMNAR_MAGIC = b'SACOL001'
METADATA = 'http://metadata.google.internal/computeMetadata/v1'


def sealed(names):
    """Sealed tape files among `names`: all but the open (highest) file of each store."""
    result = []
    for prefix in STORES:
        files = sorted(n for n in names if n.startswith(prefix) and n.endswith('.zst')
                       and n[len(prefix):-4].isdigit())
        result.extend(files[:-1])
    return result


def columnar(path):
    """Whether a market segment has been rewritten into its compacted columnar form."""
    with subprocess.Popen(['zstd', '-dc', str(path)], stdout=subprocess.PIPE,
                          stderr=subprocess.DEVNULL) as proc:
        head = proc.stdout.read(len(COLUMNAR_MAGIC))
        proc.kill()
    return head == COLUMNAR_MAGIC


def digests(path):
    sha, md5, size = hashlib.sha256(), hashlib.md5(), 0
    with path.open('rb') as f:
        while chunk := f.read(1 << 22):
            sha.update(chunk)
            md5.update(chunk)
            size += len(chunk)
    return sha.hexdigest(), base64.b64encode(md5.digest()).decode(), size


def token():
    request = urllib.request.Request(METADATA + '/instance/service-accounts/default/token',
                                     headers={'Metadata-Flavor': 'Google'})
    with urllib.request.urlopen(request) as reply:
        return json.loads(reply.read())['access_token']


class Bucket:
    """One bucket prefix, through the storage JSON API with the instance's own identity."""

    def __init__(self, uri, authorize=token, open_url=urllib.request.urlopen):
        parsed = urllib.parse.urlparse(uri)
        if parsed.scheme != 'gs' or not parsed.netloc:
            raise ValueError('destination must be gs://BUCKET/PREFIX')
        self.bucket, self.prefix = parsed.netloc, parsed.path.strip('/')
        self.authorize, self.open_url = authorize, open_url

    def name(self, file_name):
        return f'{self.prefix}/{file_name}' if self.prefix else file_name

    def store(self, path, md5, size):
        """Upload `path` and return the stored object's metadata as the bucket states it."""
        name = urllib.parse.quote(self.name(path.name), safe='')
        url = (f'https://storage.googleapis.com/upload/storage/v1/b/{self.bucket}/o'
               f'?uploadType=media&name={name}')
        with path.open('rb') as body:
            request = urllib.request.Request(url, data=body, method='POST', headers={
                'Authorization': 'Bearer ' + self.authorize(),
                'Content-Type': 'application/zstd', 'Content-Length': str(size)})
            with self.open_url(request) as reply:
                stored = json.loads(reply.read())
        if stored.get('md5Hash') != md5 or int(stored.get('size', -1)) != size:
            raise RuntimeError(f'stored object differs from {path.name}')
        return stored


FIELDS = ('uri', 'bytes', 'sha256', 'md5', 'generation')


def receipt_path(tape, file_name):
    return tape / 'archive' / (file_name + '.receipt')


def read_receipt(path):
    """A receipt as the tape writer reads it: exactly these fields, one `name=value` per line."""
    rows = [line.partition('=') for line in path.read_text().splitlines()]
    receipt = {name: value for name, _, value in rows}
    if tuple(name for name, _, _ in rows) != FIELDS:
        raise ValueError(f'malformed receipt {path.name}')
    return receipt


def write_receipt(tape, file_name, receipt):
    target = receipt_path(tape, file_name)
    target.parent.mkdir(mode=0o700, exist_ok=True)
    staged = target.with_suffix('.tmp')
    if tuple(receipt) != FIELDS or any('\n' in str(v) for v in receipt.values()):
        raise ValueError('receipt fields')
    with staged.open('w') as out:
        out.write(''.join(f'{name}={value}\n' for name, value in receipt.items()))
        out.flush()
        os.fsync(out.fileno())
    os.replace(staged, target)
    fd = os.open(target.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def archive_once(tape, bucket, is_columnar=columnar):
    """Archive every sealed file that has no receipt for its current bytes. Returns the names."""
    names = set(os.listdir(tape))
    done = []
    for file_name in sealed(names):
        path = tape / file_name
        if file_name.startswith('seg_') and not is_columnar(path):
            continue
        try:
            sha256, md5, size = digests(path)
        except FileNotFoundError:
            continue  # the writer pruned it after an earlier receipt
        target = receipt_path(tape, file_name)
        if target.exists():
            prior = read_receipt(target)
            if prior['sha256'] == sha256 and prior['bytes'] == str(size):
                continue
        stored = bucket.store(path, md5, size)
        write_receipt(tape, file_name, {
            'uri': f'gs://{bucket.bucket}/{bucket.name(file_name)}', 'bytes': size,
            'sha256': sha256, 'md5': md5, 'generation': stored.get('generation')})
        done.append(file_name)
    return done


class Changes:
    """Block until the directory gains or replaces a file (Linux inotify)."""
    CREATE, MOVED_TO, CLOSE_WRITE = 0x100, 0x80, 0x8

    def __init__(self, directory):
        libc = ctypes.CDLL(ctypes.util.find_library('c'), use_errno=True)
        self.fd = libc.inotify_init1(0)
        if self.fd < 0:
            raise OSError(ctypes.get_errno(), 'inotify_init1')
        mask = self.CREATE | self.MOVED_TO | self.CLOSE_WRITE
        if libc.inotify_add_watch(self.fd, os.fsencode(directory), mask) < 0:
            raise OSError(ctypes.get_errno(), 'inotify_add_watch')

    def wait(self):
        data = os.read(self.fd, 65536)
        offset = 0
        while offset < len(data):
            _, _, _, length = struct.unpack_from('iIII', data, offset)
            offset += 16 + length


def run(argv):
    if len(argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    tape, bucket = Path(argv[1]).resolve(strict=True), Bucket(argv[2])
    changes = Changes(tape)
    while True:
        for name in archive_once(tape, bucket):
            print(f'archived {name}', flush=True)
        changes.wait()


if __name__ == '__main__':
    raise SystemExit(run(sys.argv))
