"""Pin league game books by local game date and ordered team identifiers."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import sys
import time
import urllib.request

from zs_game_scenarios import checked, canonical


def fixture(root, meta, game):
    name = f'box-{game}.json'
    doc = checked(root/name, meta['receipts'][name])
    comp, = doc['header']['competitions']
    assert doc['header']['id'] == game and comp['status']['type']['completed']
    ids = {a['homeAway']: a['team']['abbreviation'] for a in comp['competitors']}
    # ESPN and league team namespaces differ. Validate teams again from PDF.
    aliases = dict(GS='GSW', NY='NYK', SA='SAS', NO='NOP', UTAH='UTA', WSH='WAS')
    slug = ''.join(aliases.get(ids[x], ids[x]) for x in ('away','home'))
    day = meta['games'][game]['day'].replace('-','')
    return f'https://statsdmz.nba.com/pdfs/{day}/{day}_{slug}_book.pdf'


def pin(folder, game, url):
    path = folder/(game+'.pdf')
    receipt = path.with_suffix('.receipt')
    if not receipt.exists():
        for n in range(4):
            try:
                start = time.time_ns()
                with urllib.request.urlopen(urllib.request.Request(url, headers={'User-Agent':'SemArb research'}),timeout=25) as r:
                    data = r.read()
                end = time.time_ns()
                if not data.startswith(b'%PDF-'):
                    raise ValueError('non-PDF')
                path.write_bytes(data)
                receipt.write_bytes(canonical(dict(url=url, sent=start, received=end, bytes=len(data),sha256=sha256(data).hexdigest())))
                time.sleep(.45)
                break
            except (ValueError, OSError) as exc:
                if getattr(exc,'code',None) in (403,404) or n==3:
                    print('failed',game,url,exc,flush=True)
                    return None
                time.sleep(2**n)
    ref = json.loads(receipt.read_bytes())
    assert ref['url']==url and sha256(path.read_bytes()).hexdigest()==ref['sha256']
    return ref


def main(root, folder):
    folder.mkdir(exist_ok=True)
    meta = json.loads((root/'manifest.json').read_bytes())
    games = [k for k,v in meta['games'].items() if v['day'] < meta['target']]
    with ThreadPoolExecutor(3) as pool:
        refs = dict(zip(games, pool.map(lambda k: pin(folder,k,fixture(root,meta,k)),games), strict=True))
    print('received',sum(bool(v) for v in refs.values()),'of',len(games))
    if not all(refs.values()):
        raise ValueError('incomplete league census')
    (folder/'manifest.json').write_bytes(canonical(refs))


if __name__ == '__main__':
    main(*map(Path,sys.argv[1:]))
