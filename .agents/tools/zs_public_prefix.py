"""Snapshot a self-collected public observation experiment without stopping or
re-encoding its live tape. Run only in the public experiment directory; never
on an account-bearing recorder. A torn or growing prefix is not a result.
"""
from pathlib import Path
from hashlib import sha256
import json
import shutil
import sys
import tarfile
from urllib.parse import urlsplit


def sha(b):return sha256(b).hexdigest()


def snapshot(destination):
    destination.mkdir()
    ledger=Path('gets.jsonl'); logs=ledger.read_bytes()
    if not logs.endswith(b'\n'):raise ValueError('partial source receipt')
    seen={0};files={ledger,Path('plan.json'),Path('zs_observe.py'),Path('zs_observe_verify.py')}
    for line in logs.splitlines():
        r=json.loads(line); url=urlsplit(r['url']); path=Path(r['path'])
        if (url.scheme!='https' or url.netloc not in ('api.kraken.com','external-api.kalshi.com')
            or path!=Path('receipts')/f"{r['sent']}.json" or sha(path.read_bytes())!=r['sha256'] or r['seq'] in seen):
            raise ValueError('non-public or mismatched receipt')
        seen.add(r['seq']);files.add(path)
    issues=sorted(Path('.').glob('issue-*.json'))
    if not issues:raise ValueError('no issue')
    for file in issues:
        for row in json.loads(file.read_bytes())['roles'].values():
            if 'error' in row:continue
            if row['seq'] in seen:raise ValueError('duplicate issue')
            seen.add(row['seq'])
    if max(seen)+1!=len(seen):raise ValueError('sequence discontinuity')
    files.update(issues);files.update(Path('.').glob('grades-*.json'))
    files.update(Path('tape').glob('*.zst'));files.update(Path('tape/blobs').glob('*/*'))
    for file in files:
        if file.is_symlink() or not file.is_file():raise ValueError('nonregular public file')
        target=destination/file;target.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(file,target)
        if file.is_relative_to('tape/blobs') and sha(target.read_bytes())!=file.name:raise ValueError('blob')
    if ledger.read_bytes()!=logs or any(file.read_bytes()!=(destination/file).read_bytes() for file in files):
        raise ValueError('concurrent append; discard snapshot')
    manifest=destination/'identity.json'
    manifest.write_text(json.dumps(dict(exclusive=len(seen),issues=len(issues),
        issuer=sha(Path('observation-issuer').read_bytes()),receiver=sha(Path('receiver').read_bytes())),sort_keys=True))
    with (destination/'SHA256SUMS').open('x') as sums:
        for file in sorted([Path('identity.json'),*files]):print(sha((destination/file).read_bytes()),file,sep='  ',file=sums)
    archive=destination.with_suffix('.tgz')
    with tarfile.open(archive,'x:gz') as tar:tar.add(destination,arcname=destination.name)
    print(archive,len(seen),len(issues),sha(archive.read_bytes()))


if __name__=='__main__':snapshot(Path(sys.argv[1]))
