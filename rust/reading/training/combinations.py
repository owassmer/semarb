"""Assemble a blind multi-issuer replay from public GET bodies, excluding prices,
parent outcomes and statuses from declarations. CLI: combinations.py RAW OUT.
Each response has its own SHA, retrieval times and URL. Never treat a missing
legOutcome, a provisional flag, an RFQ quantity or a request deletion as cash.
"""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
from urllib.parse import parse_qs, urlsplit
import gzip
import json
import sys


def digest(b):
    return sha256(b).hexdigest()


def emit(stream, *fields):
    print(json.dumps(fields, ensure_ascii=False, separators=(',', ':')), file=stream)


def utc_ns(stamp):
    whole, sep, frac = stamp.removesuffix('Z').partition('.')
    if not stamp.endswith('Z') or (sep and (not frac.isdigit() or len(frac)>9)):
        raise ValueError(('UTC instant required',stamp))
    instant = datetime.fromisoformat(whole+'+00:00')
    delta = instant - datetime(1970,1,1,tzinfo=timezone.utc)
    return (delta.days * 86400 + delta.seconds)*10**9 + int(frac.ljust(9,'0'))


def pages(folder, field):
    """Verify the complete offset or cursor traversal, not just file count."""
    cursor = ''
    offset = total = None
    traversal = None
    ids = set()
    paths = sorted(folder.glob('*.json.gz'))
    if not paths:
        raise ValueError(('missing responses', folder))
    for index, path in enumerate(paths):
        receipt = json.loads(path.with_suffix('').with_suffix('.receipt').read_bytes())
        raw = gzip.decompress(path.read_bytes())
        if (len(raw) != receipt['bytes'] or digest(raw) != receipt['sha256']
                or receipt['received'] < receipt['start']):
            raise ValueError(('changed receipt', path))
        url = urlsplit(receipt['url'])
        if url.scheme != 'https' or url.hostname not in ('external-api.kalshi.com', 'api.gemini.com'):
            raise ValueError(('unexpected public source', path))
        q = parse_qs(url.query)
        if field in ('combos','markets'):
            identity=(url.hostname,url.path,{k:v for k,v in q.items() if k not in ('cursor','offset','tickers')})
            if index and identity!=traversal:
                raise ValueError(('changed traversal',path))
            traversal=identity
        page = json.loads(raw)
        if field == 'combos':
            p = page['pagination']
            if index == 0:
                offset, total = 0, p['total']
            if p['total'] != total or p['offset'] != offset or q['offset'] != [str(offset)]:
                raise ValueError(('unstable offset population', path))
            offset += len(page[field])
        elif field == 'markets':
            if 'tickers' in q:
                expected = set(q['tickers'][0].split(','))
                if {x['ticker'] for x in page[field]} != expected or page.get('cursor'):
                    raise ValueError(('incomplete instrument join', path))
            elif q.get('cursor', ['']) != [cursor] or (index and not cursor):
                raise ValueError(('broken cursor', path))
            cursor = page['cursor']
        for i, row in enumerate(page[field]):
            key = row['contract']['contractId'] if field == 'combos' else row['ticker'] if field == 'markets' else row['id']
            if key in ids:
                raise ValueError(('duplicated identity', folder, key))
            ids.add(key)
            yield row, [receipt['sha256'], i, receipt['received']], q
    if cursor or offset != total:
        raise ValueError(('nonterminal traversal', folder))


def collected(root, name, field):
    path, = root.glob(name + '.gz')
    body = path.read_bytes()
    pos = 0
    cursor = ''
    for line in path.with_suffix('.idx.jsonl').read_text().splitlines():
        page = json.loads(line)
        if page['offset'] != pos or page['status'] != 200 or parse_qs(urlsplit(page['url']).query).get('cursor', ['']) != [cursor]:
            raise ValueError('invalid collection page lineage')
        raw = gzip.decompress(body[pos:pos+page['length']])
        pos += page['length']
        doc = json.loads(raw)
        cursor = doc.get('cursor', '')
        if (digest(raw) != page['sha256'] or len(raw) != page['raw_bytes'] or len(doc[field]) != page['records'] or cursor != page['next']):
            raise ValueError('invalid source page')
        for i, row in enumerate(doc[field]):
            yield row, [page['sha256'], i]
    if pos != len(body) or cursor:
        raise ValueError('partial collection')


def collection_roots(root):
    path = root.parent / 'definition/raw'
    series = {x['ticker']:(x,loc) for x,loc in collected(path,'*-w05-*0001','series')}
    links = {}
    for x,loc in collected(path,'*-w06-*0001','multivariate_contracts'):
        description, anchor = series[x['series_ticker']]
        key = x['collection_ticker']
        if key in links:
            raise ValueError('repeated collection')
        links[key] = [description['contract_terms_url'],loc,anchor,x['allowed_leg_misses']]
    return links


def gem_value(c, extra, cite):
    name = c['instrumentSymbol']
    if c['contractStatus'] != 'Settled':
        if c['contractStatus'] not in ('Under Review','Active','Closed'):
            raise ValueError(('unclassified state',c['contractStatus']))
        if c.get('resolutionSide') is not None:
            raise ValueError('nonfinal component with result')
        return [None,None,c['contractStatus'],None,cite]
    if c.get('resolutionSide') in ('yes','no'):
        positive = c['resolutionSide'] == 'yes'
        return [str(int(positive)),str(int(not positive)),c['contractStatus'],c['resolvedAt'],cite]
    # Authoritative paid-side data can be absent from the nested combo view.
    # Retrieve the actual event, check both contract IDs and keep both citations.
    record,source = extra[name]
    if record['status'] != 'settled' or record['id'].rsplit('-',1)[1] != c['contractId']:
        raise ValueError('foreign supplemental record')
    return [record['yesPayoutPerContract'],record['noPayoutPerContract'],c['contractStatus'],record['resolvedAt'],[cite,source]]


def prepare(root,out):
    out.mkdir(exist_ok=False)
    links = collection_roots(root)
    with (out/'training.jsonl').open('x') as f:
        for line in Path(__file__).with_name('combination-tags.jsonl').read_text().splitlines():
            tag=json.loads(line)
            files=[p for p in (root/tag['name'],root.parent/'definition'/tag['name']) if p.exists()]
            path,=files
            b=path.read_bytes()
            if digest(b)!=tag['sha256']:
                raise ValueError('replaced training layer')
            print(json.dumps(b.decode()),file=f)
    # Pinned settlement-value and binary-side publications. Changing either
    # invalidates the archive adapter's side projection.
    complement = (root/'kalshi-settlement.md').read_bytes()
    if digest(complement)!='ba97b7f9c3a59473854c2ea5824670bc630779b55dfc78de9312935bab2eab16':
        raise ValueError('unlinked scalar complement')
    binary=digest((root/'gem-terminal.md').read_bytes())
    if binary!='0e5ed8ac00b6802ac1cc335a981949eb62e70e1434b6a80d579c6ac3cc3e6b81':
        raise ValueError('unlinked outcome orientation')
    data = {}
    for path in [*root.glob('*.md'),*root.parent.joinpath('definition').glob('*.md')]:
        raw = path.read_bytes()
        if raw.startswith(b'URL: '):
            url = raw.decode().splitlines()[0].split()[1]
            if url in data and data[url] != raw:
                raise ValueError(('competing layers',url))
            data[url] = raw
    extra = {x['instrumentSymbol']:(x,a) for x,a,_ in pages(root/'supplement','contracts')}
    counts = Counter();sources = set();members = {};seen = set()
    with (out/'declarations.jsonl').open('x') as issues, (out/'labels.jsonl').open('x') as truth:
        for cohort in ('k0715','flex','k0730'):
            venue='Kalshi'
            local={}
            for leg,cite,_ in pages(root/('legs'+cohort.removeprefix('k')),'markets'):
                yes=leg.get('settlement_value_dollars')
                if (leg['status']=='finalized') != (yes is not None):
                    raise ValueError(('incomplete final',leg['ticker']))
                if leg.get('notional_value_dollars') != '1.0000':
                    raise ValueError('non-unit notional')
                # Only an explicit settlement-value source licenses complementing
                # the stated YES side. Pass the raw YES amount for kernel lowering.
                local[leg['ticker']]=[leg['event_ticker'],yes,None,leg['status'],leg.get('settlement_ts'),[cite,digest(complement),1209,1356],'unit-complement']
            members[cohort]=local
            for x,cite,q in pages(root/cohort,'markets'):
                if x['status']!='finalized' or x['notional_value_dollars']!='1.0000':
                    raise ValueError('nonfinal or unscaled')
                url,collection,series,misses=links[x['mve_collection_ticker']]
                if misses!=x['allowed_leg_misses']:
                    raise ValueError('collection/contract allowance conflict')
                selected=[[leg['market_ticker'],leg['event_ticker'],leg['side']] for leg in x['mve_selected_legs']]
                if any(local[k][0]!=ev for k,ev,_ in selected):
                    raise ValueError('crossed event identity')
                sources.add(url)
                emit(issues,cohort,venue,x['ticker'],url,misses,selected,cite,[collection,series],x['mve_collection_ticker'])
                emit(truth,cohort,x['ticker'],x['settlement_value_dollars'],x['settlement_ts'],x.get('is_provisional'),x['volume_fp'],cite,None)
                counts[cohort]+=1
        for cohort in ('settled','active','void'):
            venue='Gemini';local={};members[cohort]=local
            for row,cite,q in pages(root/cohort,'combos'):
                x=row['contract'];sym=x['instrumentSymbol']
                if sym in seen:
                    raise ValueError(('repeated event across cuts',sym))
                seen.add(sym)
                # The issuer attaches the terms as an inline Markdown link.
                urls = []
                for target in x.get('description','').split('](')[1:]:
                    url, end, _ = target.partition(')')
                    ref = urlsplit(url)
                    if not end or ref.scheme != 'https' or not ref.hostname:
                        raise ValueError(('invalid authority link',sym,target))
                    urls.append(url)
                if not urls:
                    rec,loc=extra[sym]
                    issued=datetime.fromisoformat(rec['createdAt'])
                    if rec.get('termsAndConditionsUrl') or not (datetime(2026,5,26,tzinfo=timezone.utc)<=issued<datetime(2026,8,18,tzinfo=timezone.utc)):
                        raise ValueError(('unlinked declaration outside dated filing',sym,issued))
                    # A dated candidate, not a direct issuer link; keep separately.
                    url='https://www.cftc.gov/filings/ptc/ptc0522263989.pdf';link=['dated filing',loc]
                else:
                    url,=urls;link=['issuer URL',cite]
                sources.add(url); selected=[]; assessments=[]
                for index,l in enumerate(sorted(row['legs'],key=lambda r:r['legIndex'])):
                    e=l['contract'];name=e['instrumentSymbol']
                    if index!=l['legIndex'] or str(l['comboId'])!=x['contractId'] or l['contractId']!=e['contractId']:
                        raise ValueError(('component identity',sym,index,l['comboId'],x['contractId']))
                    selected.append([name,e['eventTicker'],l['requiredOutcome'].lower()])
                    value=[e['eventTicker'],*gem_value(e,extra,[*cite,index,binary,1217,1436])]
                    if local.setdefault(name,value)[:-1]!=value[:-1]:
                        raise ValueError(('competing component determinations',name))
                    # This is a statement about one use of the constituent,
                    # not its transferable cash. Withhold even its timestamp.
                    assessments.append([name,l.get('legOutcome'),l.get('resolvedAt')])
                emit(issues,cohort,venue,sym,url,None,selected,cite,link,None)
                value=gem_value(x,extra,cite)
                emit(truth,cohort,sym,value[0],value[3],None,None,cite,assessments)
                counts[cohort]+=1
    with (out/'components.jsonl').open('x') as f:
        for cohort,entries in members.items():
            for key,value in sorted(entries.items()):
                event,yes,no,state,stamp,citation,*basis=value
                if basis:
                    received = citation[0][2]
                elif isinstance(citation[0],list):
                    received = max(item[2] for item in citation)
                else:
                    received = citation[2]
                emit(f,cohort,key,event,yes,no,state,stamp,citation,
                     basis[0] if basis else 'named-sides',
                     utc_ns(stamp) if stamp else None, received)
    with (out/'governing.jsonl').open('x') as f:
        for url in sorted(sources):
            raw=data[url]; emit(f,url,digest(raw),raw.decode())
    print(dict(counts),len(sources),'authorities')


if __name__=='__main__':
    prepare(*map(Path,sys.argv[1:]))
