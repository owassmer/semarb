"""The recorder uploads sealed tape files, checks the stored object and writes receipts.

It never removes a tape file: only the tape writer prunes, on a receipt it has verified.
"""
import base64
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile

import pytest

SPEC = importlib.util.spec_from_file_location(
    'recorder', Path(__file__).resolve().parent.parent / '.agents' / 'tools' / 'recorder.py')
recorder = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(recorder)


class Store:
    """A stand-in for the storage endpoint that keeps what it is sent."""

    def __init__(self, corrupt=False):
        self.objects, self.corrupt, self.generation = {}, corrupt, 0

    def __call__(self, request):
        name = request.full_url.split('name=')[1]
        body = request.data.read()
        assert request.get_header('Authorization') == 'Bearer t'
        assert int(request.get_header('Content-length')) == len(body)
        self.objects[name] = body
        self.generation += 1
        kept = body[:-1] if self.corrupt else body
        reply = {'md5Hash': base64.b64encode(hashlib.md5(kept).digest()).decode(),
                 'size': str(len(kept)), 'generation': str(self.generation)}
        return io.BytesIO(json.dumps(reply).encode())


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


def test_archives_sealed_files_once_and_again_only_when_their_bytes_change():
    with tempfile.TemporaryDirectory() as temp:
        root = tape(Path(temp), {
            'ledger_00000000.zst': b'L0', 'ledger_00000001.zst': b'open',
            'seg_00000000.zst': b'row form', 'seg_00000001.zst': b'compacted', 'seg_00000002.zst': b'open'})
        store = Store()
        compacted = {'seg_00000001.zst'}
        done = recorder.archive_once(root, bucket(store), is_columnar=lambda p: p.name in compacted)
        assert done == ['ledger_00000000.zst', 'seg_00000001.zst']
        assert store.objects == {'ashburn%2Ftapes%2Ft1%2Fledger_00000000.zst': b'L0',
                                 'ashburn%2Ftapes%2Ft1%2Fseg_00000001.zst': b'compacted'}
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
