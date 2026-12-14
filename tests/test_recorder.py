"""The recorder uploads sealed tape files, checks the stored object and writes receipts.

It never removes a tape file: only the tape writer prunes, on a receipt it has verified.
"""
import base64
import fcntl
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import tempfile
import urllib.error

import pytest

SPEC = importlib.util.spec_from_file_location(
    'recorder', Path(__file__).resolve().parent.parent / '.agents' / 'tools' / 'recorder.py')
recorder = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(recorder)


class Store:
    """A stand-in for the storage endpoint that keeps what it is sent."""

    def __init__(self, corrupt=False):
        self.objects, self.corrupt, self.generation = {}, corrupt, 0
        self.generations, self.refused = {}, 0

    def metadata(self, name):
        kept = self.objects[name][:-1] if self.corrupt else self.objects[name]
        return {'md5Hash': base64.b64encode(hashlib.md5(kept).digest()).decode(),
                'size': str(len(kept)), 'generation': str(self.generations[name])}

    def __call__(self, request):
        assert request.get_header('Authorization') == 'Bearer t'
        if request.get_method() == 'GET':
            name = request.full_url.rsplit('/o/', 1)[1]
            return io.BytesIO(json.dumps(self.metadata(name)).encode())
        name, _, condition = request.full_url.split('name=')[1].partition('&')
        body = request.data.read()
        assert int(request.get_header('Content-length')) == len(body)
        if condition == 'ifGenerationMatch=0' and name in self.objects:
            self.refused += 1
            raise urllib.error.HTTPError(request.full_url, 412, 'Precondition Failed', {}, None)
        assert condition in ('', 'ifGenerationMatch=0')
        self.objects[name] = body
        self.generation += 1
        self.generations[name] = self.generation
        return io.BytesIO(json.dumps(self.metadata(name)).encode())


def tape(root, files):
    for name, body in files.items():
        (root / name).write_bytes(body)
    return root


def bucket(store):
    return recorder.Bucket('gs://b/ashburn/tapes/t1', authorize=lambda: 't', open_url=store)


def test_sealed_is_every_file_but_the_open_one_of_each_store():
    names = {'custody_00000000.zst', 'ledger_00000000.zst', 'ledger_00000001.zst',
             'seg_00000000.zst', 'seg_00000001.zst', 'seg_00000002.zst', 'retention.zst',
             'seg_00000001.zst.compact.tmp', 'LOCK', 'live'}
    assert recorder.sealed(names) == ['ledger_00000000.zst', 'seg_00000000.zst', 'seg_00000001.zst']
    # Once the writer has let the tape go, the last file of each store is as it stays.
    assert recorder.sealed(names, tape_closed=True) == [
        'custody_00000000.zst', 'ledger_00000000.zst', 'ledger_00000001.zst',
        'seg_00000000.zst', 'seg_00000001.zst', 'seg_00000002.zst']


def test_a_tape_is_closed_when_its_writer_holds_no_lock_and_never_before_one_opened_it():
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        # No writer has opened it: no LOCK, not closed.
        assert recorder.closed(root) is False
        (root / 'LOCK').write_bytes(b'')
        writer = os.open(root / 'LOCK', os.O_RDWR)
        fcntl.flock(writer, fcntl.LOCK_EX | fcntl.LOCK_NB)
        assert recorder.closed(root) is False
        os.close(writer)
        assert recorder.closed(root) is True
        # Asking takes no lock a later writer would find held.
        again = os.open(root / 'LOCK', os.O_RDWR)
        fcntl.flock(again, fcntl.LOCK_EX | fcntl.LOCK_NB)
        os.close(again)


def test_a_closed_tape_is_archived_whole_and_the_recorder_ends(monkeypatch, capsys):
    with tempfile.TemporaryDirectory() as temp:
        root = tape(Path(temp), {
            'ledger_00000000.zst': b'L0', 'ledger_00000001.zst': b'the tail',
            'seg_00000000.zst': b'row form, never compacted', 'custody_00000000.zst': b'C0', 'LOCK': b''})
        store = Store()
        writer = os.open(root / 'LOCK', os.O_RDWR)
        fcntl.flock(writer, fcntl.LOCK_EX | fcntl.LOCK_NB)
        # While the writer holds the tape, the last file of each store stays out.
        assert recorder.archive_once(root, bucket(store), is_columnar=lambda p: False,
                                     tape_closed=recorder.closed(root)) == ['ledger_00000000.zst']
        os.close(writer)
        real = recorder.Bucket
        monkeypatch.setattr(recorder, 'Bucket', lambda uri: real(uri, authorize=lambda: 't', open_url=store))
        monkeypatch.setattr(recorder, 'Changes', lambda directory: None)
        assert recorder.run(['recorder.py', str(root), 'gs://b/ashburn/tapes/t1']) == 0
        for name, body in [('custody_00000000.zst', b'C0'), ('ledger_00000001.zst', b'the tail'),
                           ('seg_00000000.zst', b'row form, never compacted')]:
            assert store.objects[f'ashburn%2Ftapes%2Ft1%2F{name}'] == body
            assert (root / 'archive' / f'{name}.receipt').exists()
        assert capsys.readouterr().out.splitlines()[-1].endswith('is closed and wholly archived')


def test_archives_sealed_files_once_and_again_only_when_their_bytes_change():
    with tempfile.TemporaryDirectory() as temp:
        root = tape(Path(temp), {
            'ledger_00000000.zst': b'L0', 'ledger_00000001.zst': b'open',
            'seg_00000000.zst': b'row form', 'seg_00000001.zst': b'compacted', 'seg_00000002.zst': b'open'})
        store = Store()
        compacted = {'seg_00000001.zst'}
        done = recorder.archive_once(root, bucket(store), is_columnar=lambda p: p.name in compacted)
        assert done == ['ledger_00000000.zst', 'seg_00000001.zst']
        receipts = {f'ashburn%2Ftapes%2Ft1%2Farchive%2F{name}.receipt':
                    (root / 'archive' / f'{name}.receipt').read_bytes() for name in done}
        # Each sealed file is stored, and so is its receipt: the bucket alone maps the name to
        # the object.
        assert store.objects == {'ashburn%2Ftapes%2Ft1%2Fledger_00000000.zst': b'L0',
                                 'ashburn%2Ftapes%2Ft1%2Fseg_00000001.zst': b'compacted',
                                 **receipts}
        receipt = (root / 'archive' / 'ledger_00000000.zst.receipt').read_text()
        assert receipt == ('uri=gs://b/ashburn/tapes/t1/ledger_00000000.zst\nbytes=2\n'
                           f"sha256={hashlib.sha256(b'L0').hexdigest()}\n"
                           f"md5={base64.b64encode(hashlib.md5(b'L0').digest()).decode()}\n"
                           'generation=1\n')
        # Nothing on the tape was touched, and a second pass uploads nothing.
        assert sorted(p.name for p in root.iterdir() if p.is_file()) == [
            'ledger_00000000.zst', 'ledger_00000001.zst', 'seg_00000000.zst', 'seg_00000001.zst',
            'seg_00000002.zst']
        assert recorder.archive_once(root, bucket(store), is_columnar=lambda p: p.name in compacted) == []
        # The row-form segment is archived once it has been compacted, as the file that stays.
        (root / 'seg_00000000.zst').write_bytes(b'now columnar')
        compacted.add('seg_00000000.zst')
        assert recorder.archive_once(root, bucket(store), is_columnar=lambda p: p.name in compacted) == [
            'seg_00000000.zst']
        assert store.objects['ashburn%2Ftapes%2Ft1%2Fseg_00000000.zst'] == b'now columnar'


def test_no_receipt_when_the_stored_object_differs():
    with tempfile.TemporaryDirectory() as temp:
        root = tape(Path(temp), {'ledger_00000000.zst': b'L0', 'ledger_00000001.zst': b'open'})
        with pytest.raises(RuntimeError, match='stored object differs'):
            recorder.archive_once(root, bucket(Store(corrupt=True)))
        assert not (root / 'archive' / 'ledger_00000000.zst.receipt').exists()
        assert (root / 'ledger_00000000.zst').read_bytes() == b'L0'


def test_destination_must_be_a_bucket_prefix():
    with pytest.raises(ValueError):
        recorder.Bucket('/data/archive')


def blob(root, body):
    name = hashlib.sha256(body).hexdigest()
    (root / 'blobs' / name[:2]).mkdir(parents=True, exist_ok=True)
    (root / 'blobs' / name[:2] / name).write_bytes(body)
    return name


def test_governing_bodies_are_stored_once_under_their_digest():
    with tempfile.TemporaryDirectory() as temp:
        root, store = Path(temp), Store()
        blobs = recorder.Bucket('gs://b/ashburn/blobs', authorize=lambda: 't', open_url=store)
        first, second = blob(root, b'rulebook v1'), blob(root, b'rulebook v2')
        (root / 'blobs' / first[:2] / (first + '.tmp')).write_bytes(b'a body still being written')
        assert sorted(recorder.archive_blobs(root, blobs)) == sorted([first, second])
        assert store.objects == {
            f'ashburn%2Fblobs%2F{first[:2]}%2F{first}': b'rulebook v1',
            f'ashburn%2Fblobs%2F{second[:2]}%2F{second}': b'rulebook v2'}
        # A second pass stores nothing, and neither does a recorder that has lost its index:
        # the bucket refuses the second copy and the first is checked against the local bytes.
        assert recorder.archive_blobs(root, blobs) == []
        (root / 'archive' / 'blobs.archived').unlink()
        assert sorted(recorder.archive_blobs(root, blobs)) == sorted([first, second])
        assert store.refused == 2 and store.generation == 2


def test_a_body_that_does_not_hash_to_its_name_is_not_archived():
    with tempfile.TemporaryDirectory() as temp:
        root, store = Path(temp), Store()
        name = blob(root, b'body')
        (root / 'blobs' / name[:2] / name).write_bytes(b'other bytes')
        with pytest.raises(RuntimeError, match='does not hash to its name'):
            recorder.archive_blobs(root, bucket(store))
        assert store.objects == {}


def test_the_retention_index_is_stored_by_content_and_its_receipt_names_the_latest():
    with tempfile.TemporaryDirectory() as temp:
        root, store = Path(temp), Store()
        assert recorder.archive_retention(root, bucket(store)) is None
        (root / 'retention.zst').write_bytes(b'sealed 0')
        first = recorder.archive_retention(root, bucket(store))
        assert first == f"retention/{hashlib.sha256(b'sealed 0').hexdigest()}.zst"
        assert recorder.archive_retention(root, bucket(store)) is None
        (root / 'retention.zst').write_bytes(b'sealed 0, sealed 1')
        second = recorder.archive_retention(root, bucket(store))
        # Both indexes are kept by content, and the bucket's receipt is the latest one.
        assert second != first and len(store.objects) == 3
        assert store.objects['ashburn%2Ftapes%2Ft1%2Farchive%2Fretention.zst.receipt'] == (
            root / 'archive' / 'retention.zst.receipt').read_bytes()
        receipt = recorder.read_receipt(root / 'archive' / 'retention.zst.receipt')
        assert receipt['uri'] == f'gs://b/ashburn/tapes/t1/{second}'
        assert receipt['sha256'] == hashlib.sha256(b'sealed 0, sealed 1').hexdigest()


# The first 16 decompressed bytes of seg_00000000.zst of the operating tape tape-20261214T0345Z
# (probe-2, 2026-12-14): the u32::MAX length sentinel, the tag SACOL001, then the first block.
REAL_COLUMNAR_HEAD = bytes.fromhex('ffffffff5341434f4c30303150000000')


def zstd_file(root, name, content):
    import subprocess
    path = root / name
    path.write_bytes(subprocess.run(['zstd', '-q', '-c'], input=content, stdout=subprocess.PIPE,
                                    check=True).stdout)
    return path


def test_a_compacted_segment_is_read_as_columnar_by_its_real_header():
    """The recorder's test of compaction against the bytes the tape writer actually writes: a
    segment whose header the check misreads is never archived, so never pruned."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        assert recorder.columnar(zstd_file(root, 'seg_00000000.zst', REAL_COLUMNAR_HEAD + b'rest'))
        # A row-form segment begins with its first record's length.
        assert not recorder.columnar(zstd_file(root, 'seg_00000001.zst',
                                               b'\x50\x00\x00\x00' + REAL_COLUMNAR_HEAD[4:]))
        # The bare tag, without the sentinel the writer puts before it, is not the format.
        assert not recorder.columnar(zstd_file(root, 'seg_00000002.zst', b'SACOL001' + b'rest'))
