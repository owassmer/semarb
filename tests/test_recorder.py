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
import sys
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
            if name not in self.objects:
                raise urllib.error.HTTPError(request.full_url, 404, 'Not Found', {}, None)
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


def test_a_closed_tape_is_archived_whole_and_skipped_on_restart(capsys):
    with tempfile.TemporaryDirectory() as temp:
        root = tape(Path(temp), {
            'ledger_00000000.zst': b'L0', 'ledger_00000001.zst': b'the tail',
            'seg_00000000.zst': b'row form, never compacted', 'custody_00000000.zst': b'C0', 'LOCK': b''})
        store = Store()
        writer = os.open(root / 'LOCK', os.O_RDWR)
        fcntl.flock(writer, fcntl.LOCK_EX | fcntl.LOCK_NB)
        # While the writer holds the tape, the last file of each store stays out.
        assert recorder.archive_once(root, bucket(store), tape_closed=recorder.closed(root)) == [
            'ledger_00000000.zst']
        os.close(writer)
        recorder.finish(root, bucket(store), bucket(store))
        for name, body in [('custody_00000000.zst', b'C0'), ('ledger_00000001.zst', b'the tail'),
                           ('seg_00000000.zst', b'row form, never compacted')]:
            assert store.objects[f'ashburn%2Ftapes%2Ft1%2F{name}'] == body
            assert (root / 'archive' / f'{name}.receipt').exists()
        out = capsys.readouterr().out.splitlines()
        assert out[-1] == f'{root.name} is closed and wholly archived'
        # The manifest names every file by its receipt.
        whole = json.loads(store.objects['ashburn%2Ftapes%2Ft1%2Farchive%2Fwhole.json'])
        assert [f['name'] for f in whole['files']] == [
            'custody_00000000.zst', 'ledger_00000000.zst', 'ledger_00000001.zst', 'seg_00000000.zst']
        assert whole['files'][3] == {
            'name': 'seg_00000000.zst', 'uri': 'gs://b/ashburn/tapes/t1/seg_00000000.zst',
            'bytes': len(b'row form, never compacted'),
            'sha256': hashlib.sha256(b'row form, never compacted').hexdigest(),
            'generation': recorder.read_receipt(root / 'archive' / 'seg_00000000.zst.receipt')['generation']}
        # A recorder run again on the closed tape stores nothing and leaves the manifest alone,
        # even one the columnar pass has rewritten since.
        store.objects['ashburn%2Ftapes%2Ft1%2Farchive%2Fwhole.json'] = b'rewritten by the columnar pass'
        generation = store.generation
        recorder.finish(root, bucket(store), bucket(store))
        assert store.generation == generation
        assert store.objects['ashburn%2Ftapes%2Ft1%2Farchive%2Fwhole.json'] == b'rewritten by the columnar pass'
        assert capsys.readouterr().out.splitlines() == [f'{root.name} is closed and wholly archived']


def test_the_manifest_names_segments_the_writer_has_pruned():
    with tempfile.TemporaryDirectory() as temp:
        root = tape(Path(temp), {'seg_00000000.zst': b'S0', 'seg_00000001.zst': b'S1'})
        store = Store()
        assert recorder.archive_once(root, bucket(store), tape_closed=True) == [
            'seg_00000000.zst', 'seg_00000001.zst']
        # The writer prunes a segment on its receipt; the tape still holds it, in the bucket.
        (root / 'seg_00000000.zst').unlink()
        assert recorder.archive_manifest(root, bucket(store)) == 'archive/whole.json'
        whole = json.loads(store.objects['ashburn%2Ftapes%2Ft1%2Farchive%2Fwhole.json'])
        assert [f['name'] for f in whole['files']] == ['seg_00000000.zst', 'seg_00000001.zst']


def test_archives_sealed_files_once_and_again_only_when_their_bytes_change():
    with tempfile.TemporaryDirectory() as temp:
        root = tape(Path(temp), {
            'ledger_00000000.zst': b'L0', 'ledger_00000001.zst': b'open',
            'seg_00000000.zst': b'row form', 'seg_00000001.zst': b'compacted', 'seg_00000002.zst': b'open'})
        store = Store()
        done = recorder.archive_once(root, bucket(store))
        # A sealed market segment is stored as it stands, row form or columnar.
        assert done == ['ledger_00000000.zst', 'seg_00000000.zst', 'seg_00000001.zst']
        receipts = {f'ashburn%2Ftapes%2Ft1%2Farchive%2F{name}.receipt':
                    (root / 'archive' / f'{name}.receipt').read_bytes() for name in done}
        # Each sealed file is stored, and so is its receipt: the bucket alone maps the name to
        # the object.
        assert store.objects == {'ashburn%2Ftapes%2Ft1%2Fledger_00000000.zst': b'L0',
                                 'ashburn%2Ftapes%2Ft1%2Fseg_00000000.zst': b'row form',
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
        assert recorder.archive_once(root, bucket(store)) == []
        # A writer that compacts the segment renames new bytes over it; they are stored again
        # and the receipt names them.
        (root / 'seg_00000000.zst').write_bytes(b'now columnar')
        assert recorder.archive_once(root, bucket(store)) == ['seg_00000000.zst']
        assert store.objects['ashburn%2Ftapes%2Ft1%2Fseg_00000000.zst'] == b'now columnar'
        assert recorder.read_receipt(root / 'archive' / 'seg_00000000.zst.receipt')['sha256'] == (
            hashlib.sha256(b'now columnar').hexdigest())


def test_a_file_renamed_over_during_the_pass_is_stored_as_the_bytes_its_receipt_names(monkeypatch):
    """The writer's compactor renames the columnar file over a segment at any moment. The
    recorder hashes and uploads one descriptor, so the receipt names the bytes the bucket
    holds; the next pass stores the new file."""
    with tempfile.TemporaryDirectory() as temp:
        root = tape(Path(temp), {'seg_00000000.zst': b'row form', 'seg_00000001.zst': b'open'})
        store = Store()
        hashed = recorder.digests

        def rename_after_hashing(f):
            result = hashed(f)
            staged = root / 'seg_00000000.zst.compact.tmp'
            staged.write_bytes(b'columnar, renamed in between')
            os.replace(staged, root / 'seg_00000000.zst')
            return result

        monkeypatch.setattr(recorder, 'digests', rename_after_hashing)
        assert recorder.archive_once(root, bucket(store)) == ['seg_00000000.zst']
        assert store.objects['ashburn%2Ftapes%2Ft1%2Fseg_00000000.zst'] == b'row form'
        assert recorder.read_receipt(root / 'archive' / 'seg_00000000.zst.receipt')['sha256'] == (
            hashlib.sha256(b'row form').hexdigest())
        monkeypatch.setattr(recorder, 'digests', hashed)
        assert recorder.archive_once(root, bucket(store)) == ['seg_00000000.zst']
        assert store.objects['ashburn%2Ftapes%2Ft1%2Fseg_00000000.zst'] == b'columnar, renamed in between'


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


@pytest.mark.skipif(sys.platform != "linux", reason="requires Linux inotify")
def test_live_verification_tracks_replacements_receipts_and_pruning(tmp_path, monkeypatch):
    name = 'seg_00000000.zst'
    root = tape(tmp_path, {name: b'ab', 'seg_00000001.zst': b'open'})
    stored = bucket(Store())
    changes = recorder.Changes(root)
    reads = []
    digest = recorder.digests

    def count(f):
        reads.append(f.name)
        return digest(f)

    monkeypatch.setattr(recorder, 'digests', count)
    assert recorder.archive_once(root, stored, changes=changes) == [name]
    assert recorder.archive_once(root, stored, changes=changes) == []
    # Publishing the receipt wakes the watcher but never rereads the payload.
    assert len(reads) == 1
    reads.clear()
    assert recorder.archive_once(root, stored, changes=changes) == []
    assert not reads
    (root / name).write_bytes(b'cd')
    assert recorder.archive_once(root, stored, changes=changes) == [name]
    (root / 'compact').write_bytes(b'ef')
    (root / 'compact').replace(root / name)
    assert recorder.archive_once(root, stored, changes=changes) == [name]
    recorder.receipt_path(root, name).unlink()
    assert recorder.archive_once(root, stored, changes=changes) == [name]
    assert recorder.archive_once(root, stored, changes=None) == []
    assert len(reads) == 4
    (root / name).unlink()
    assert recorder.archive_once(root, stored, changes=changes) == []
    assert changes.verified == {}
    os.close(changes.fd)


def test_remote_receipt_failure_does_not_authorize_pruning(tmp_path, monkeypatch):
    name = 'seg_00000000.zst'
    root = tape(tmp_path, {name: b'ab'})
    stored = bucket(Store())
    upload = stored.store

    def interrupt(path, *args):
        if path.endswith('.receipt'):
            raise TimeoutError()
        return upload(path, *args)

    monkeypatch.setattr(stored, 'store', interrupt)
    with pytest.raises(TimeoutError):
        recorder.archive_once(root, stored, True)
    assert not recorder.receipt_path(root, name).exists()
    monkeypatch.setattr(stored, 'store', upload)
    assert recorder.archive_once(root, stored, True) == [name]


def test_restart_drains_only_unfinished_predecessors_even_when_live_lock_is_free(tmp_path, monkeypatch):
    store = Store()
    real = recorder.Bucket
    monkeypatch.setattr(recorder, 'Bucket', lambda uri: real(uri, authorize=lambda: 't', open_url=store))
    for name in ('tape-a', 'tape-b', 'tape-c'):
        root = tmp_path / name
        root.mkdir()
        tape(root, {'LOCK': b'', 'seg_00000000.zst': name.encode()})
    prefix = 'gs://b/desk'
    blobs = recorder.Bucket('gs://b/blobs')
    recorder.drain(tmp_path / 'tape-c', prefix, blobs)
    assert {k for k in store.objects if k.endswith('whole.json')} == {
        f'desk%2Ftape-{key}%2Farchive%2Fwhole.json' for key in 'ab'}
    assert not (tmp_path / 'tape-c/archive').exists()
    monkeypatch.setattr(recorder, 'digests', lambda f: pytest.fail('rehashing a completed tape'))
    recorder.drain(tmp_path / 'tape-c', prefix, blobs)


def test_recorded_reader_edition_survives_tape_archive(tmp_path):
    import shutil
    root = tape(tmp_path, {'LOCK': b''})
    edition = Path(__file__).resolve().parents[1] / 'deploy' / 'system-one'
    shutil.copytree(edition, root / 'system-one')
    store = Store()
    recorder.finish(root, bucket(store), bucket(store))
    whole = json.loads(store.objects['ashburn%2Ftapes%2Ft1%2Farchive%2Fwhole.json'])
    archived = {f['name']: f['sha256'] for f in whole['files']}
    assert archived == {f'system-one/{p.name}': hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in edition.iterdir()}
