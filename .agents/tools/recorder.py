"""Archive a tape to object storage: its sealed files, its governing bodies and its
retention index, so that the bucket alone holds everything a reader of the tape needs.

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

Which files are sealed: while the writer has the tape open, in each store
(custody_, ledger_, seg_) every file but the highest-numbered one, which it is
still writing; a market segment is uploaded once it is in its compacted columnar
form, so the object that is kept is the file that stays on disk. Once the writer
has let the tape go, every file is as it stays, the last of each store included.
The writer says which it is: it holds an exclusive lock on TAPE/LOCK for as long
as it has the tape open (rust/tape/src/store.rs).

Governing bodies (TAPE/blobs/<aa>/<sha256>) are named by their digest, so each
is stored create-only under BLOBS/<aa>/<sha256> and storing one twice is the
same object. The names already stored are kept in TAPE/archive/blobs.archived.

The retention index (TAPE/retention.zst) says which records a pruned tape
promoted and which segments it sealed; a reader of the archive cannot read a
pruned tape without it. The writer appends to it, so each pass stores the bytes
it read under PREFIX/retention/<sha256>.zst and the receipt for retention.zst
names the latest.

The process wakes when the directory changes (inotify), not on a timer, and ends
once the tape is closed and wholly archived: one recorder runs per tape.

    recorder.py TAPE gs://BUCKET/PREFIX [gs://BUCKET/BLOBS]

BLOBS is PREFIX/blobs unless given: one blob store can serve several tapes.
"""
from __future__ import annotations

import base64
import ctypes
import ctypes.util
import fcntl
import hashlib
import io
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
# A compacted market segment, once decompressed, begins with the length sentinel u32::MAX in little
# endian and then the format tag (rust/tape/src/columnar.rs: COLUMNAR_MAGIC_LEN, COLUMNAR_MAGIC_TAG,
# written in that order). A row-form segment begins with a record's length instead.
COLUMNAR_MAGIC = b'\xff\xff\xff\xff' + b'SACOL001'
METADATA = 'http://metadata.google.internal/computeMetadata/v1'


def closed(tape):
    """Whether the tape's writer has let it go. The writer holds an exclusive lock on TAPE/LOCK
    while it has the tape open, so a lock this process can take says no writer does. A tape no
    writer has opened yet has no LOCK, and is not closed."""
    try:
        fd = os.open(tape / 'LOCK', os.O_RDONLY)
    except FileNotFoundError:
        return False
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        return False
    else:
        fcntl.flock(fd, fcntl.LOCK_UN)
        return True
    finally:
        os.close(fd)


def sealed(names, tape_closed=False):
    """Sealed tape files among `names`: on an open tape all but the open (highest) file of each
    store, on a closed tape every file."""
    result = []
    for prefix in STORES:
        files = sorted(n for n in names if n.startswith(prefix) and n.endswith('.zst')
                       and n[len(prefix):-4].isdigit())
        result.extend(files if tape_closed else files[:-1])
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

    def stored(self, object_name):
        """The metadata of an object the bucket already holds."""
        name = urllib.parse.quote(object_name, safe='')
        request = urllib.request.Request(
            f'https://storage.googleapis.com/storage/v1/b/{self.bucket}/o/{name}',
            headers={'Authorization': 'Bearer ' + self.authorize()})
        with self.open_url(request) as reply:
            return json.loads(reply.read())

    def store(self, path, md5, size, name=None, create_only=False, content=None):
        """Upload `path` (or `content`, bytes already read from it) and return the stored
        object's metadata as the bucket states it. `create_only` is for an object named by
        its content: the bucket refuses a second copy, and the first one is then checked."""
        object_name = self.name(path.name if name is None else name)
        url = (f'https://storage.googleapis.com/upload/storage/v1/b/{self.bucket}/o'
               f"?uploadType=media&name={urllib.parse.quote(object_name, safe='')}"
               + ('&ifGenerationMatch=0' if create_only else ''))
        body = path.open('rb') if content is None else io.BytesIO(content)
        try:
            request = urllib.request.Request(url, data=body, method='POST', headers={
                'Authorization': 'Bearer ' + self.authorize(),
                'Content-Type': 'application/zstd', 'Content-Length': str(size)})
            with self.open_url(request) as reply:
                stored = json.loads(reply.read())
        except urllib.error.HTTPError as refusal:
            if not create_only or refusal.code != 412:
                raise
            stored = self.stored(object_name)
        finally:
            body.close()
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


def store_receipt(tape, bucket, file_name):
    """Put a receipt in the bucket beside what it names. A reader of the bucket alone maps a
    sealed name to its stored object through these, as the tape writer does through its own."""
    path = receipt_path(tape, file_name)
    content = path.read_bytes()
    md5 = base64.b64encode(hashlib.md5(content).digest()).decode()
    bucket.store(path, md5, len(content), name=f'archive/{path.name}', content=content)


def archive_once(tape, bucket, is_columnar=columnar, tape_closed=False):
    """Archive every sealed file that has no receipt for its current bytes. Returns the names.
    On a closed tape nothing will compact a row-form segment any more, so it is archived as it
    stays."""
    names = set(os.listdir(tape))
    done = []
    for file_name in sealed(names, tape_closed):
        path = tape / file_name
        if file_name.startswith('seg_') and not tape_closed and not is_columnar(path):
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
        store_receipt(tape, bucket, file_name)
        done.append(file_name)
    return done


HEX = frozenset('0123456789abcdef')


def blob_files(tape):
    """Every governing body in the tape's blob store, as the tape writer lays them out."""
    root = tape / 'blobs'
    if not root.is_dir():
        return
    for shard in sorted(os.listdir(root)):
        if len(shard) != 2 or not set(shard) <= HEX or not (root / shard).is_dir():
            continue
        for name in sorted(os.listdir(root / shard)):
            if len(name) == 64 and set(name) <= HEX and name[:2] == shard:
                yield root / shard / name


def archived_blobs(tape):
    """The digests an earlier pass stored, and the file later passes add to."""
    index = tape / 'archive' / 'blobs.archived'
    names = set(index.read_text().split()) if index.exists() else set()
    return names, index


def archive_blobs(tape, blobs):
    """Store every governing body the bucket does not hold yet. Returns their digests."""
    known, index = archived_blobs(tape)
    done = []
    for path in blob_files(tape):
        if path.name in known:
            continue
        sha256, md5, size = digests(path)
        if sha256 != path.name:
            raise RuntimeError(f'blob {path.name} does not hash to its name')
        blobs.store(path, md5, size, name=f'{path.name[:2]}/{path.name}', create_only=True)
        index.parent.mkdir(mode=0o700, exist_ok=True)
        with index.open('a') as out:
            out.write(path.name + '\n')
            out.flush()
            os.fsync(out.fileno())
        done.append(path.name)
    return done


def archive_retention(tape, bucket):
    """Store the retention index as it is now, unless these bytes are already the receipt's."""
    path = tape / 'retention.zst'
    if not path.exists():
        return None
    content = path.read_bytes()
    sha256 = hashlib.sha256(content).hexdigest()
    target = receipt_path(tape, path.name)
    if target.exists() and read_receipt(target)['sha256'] == sha256:
        return None
    md5 = base64.b64encode(hashlib.md5(content).digest()).decode()
    name = f'retention/{sha256}.zst'
    stored = bucket.store(path, md5, len(content), name=name, create_only=True, content=content)
    write_receipt(tape, path.name, {
        'uri': f'gs://{bucket.bucket}/{bucket.name(name)}', 'bytes': len(content),
        'sha256': sha256, 'md5': md5, 'generation': stored.get('generation')})
    store_receipt(tape, bucket, path.name)
    return name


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
    if len(argv) not in (3, 4):
        print(__doc__, file=sys.stderr)
        return 2
    tape, bucket = Path(argv[1]).resolve(strict=True), Bucket(argv[2])
    blobs = Bucket(argv[3] if len(argv) == 4 else argv[2].rstrip('/') + '/blobs')
    changes = Changes(tape)
    while True:
        # Read before the pass: what a writer adds after this is the next pass's.
        tape_closed = closed(tape)
        archived = 0
        for name in archive_once(tape, bucket, tape_closed=tape_closed):
            print(f'archived {name}', flush=True)
            archived += 1
        for name in archive_blobs(tape, blobs):
            print(f'archived blob {name}', flush=True)
            archived += 1
        name = archive_retention(tape, bucket)
        if name is not None:
            print(f'archived {name}', flush=True)
            archived += 1
        if tape_closed:
            if archived == 0:
                print(f'{tape.name} is closed and wholly archived', flush=True)
                return 0
            continue
        changes.wait()


if __name__ == '__main__':
    raise SystemExit(run(sys.argv))
