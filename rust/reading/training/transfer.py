"""Prepare a cross-issuer test of the native predicate compiler. No fitted labels or
operator names are exported. Every observed or excluded contract is addressable.

Usage: transfer.py ARCHIVE LAYERS CME_PARQUET OUT_DIR
The exchange's scheduled increments and declared units are public evidence. The unit
of a displayed strike is checked against its raw symbol and the whole strike ladder,
never inferred from a payout. Rejected or incomplete observations stay in the ledger.
"""
from collections import Counter, defaultdict
from decimal import Decimal
import csv
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def scale(ladder, increment):
    # Identify the most frequently realized lattice spacing. Off-grid additions remain
    # observable. Require that all explicit symbol strikes corroborate the conversion.
    ordered = sorted({x for x, _ in ladder})
    counts = Counter(b-a for a,b in zip(ordered,ordered[1:]))
    if not counts:
        raise ValueError('no strike separation')
    modes = [gap for gap,n in counts.items() if n == max(counts.values())]
    step, = modes
    multiplier = increment / step
    if any(raw*multiplier != named for raw,named in ladder):
        raise ValueError('increment and named strikes disagree')
    return multiplier


def economic(layers, source, out):
    # Read only declaration identities and locators, never graph annotations. Each
    # referenced event is in a separate product block of the public specification.
    specs = {}
    for split in ('train','test'):
        for line in (HERE/f'multi-{split}.jsonl').read_text().splitlines():
            r = json.loads(line)
            if r['issuer'] != 'CME':
                continue
            name = r['identity']
            file = layers/r['page']
            if digest(file) != r['packed_sha256']:
                raise ValueError('changed source')
            body = file.read_text()
            lo,hi = r['locator']['chars']
            block = body[:lo].rsplit('CME Globex Code:',1)[1]
            if block.strip().splitlines()[0] != name:
                raise ValueError('definition scope changed')
            terms = block.rsplit('Strike Price Listing Rule:',1)[1].split('Event:',1)[0].strip()
            specs[name] = (dict(issuer=r['issuer'],key=name,text=body[lo:hi],locator=r['locator'],
                               sha256=r['packed_sha256'],split=split), terms)
    if not specs:
        raise ValueError('empty authority set')
    # Export the source facts only. The warehouse's comparator, normalized outcome and
    # monthly-max payout unit are deliberately not read, even for grading.
    csvfile = out/'observations.csv'
    literal = lambda s: "'"+str(s).replace("'", "''")+"'"
    domain = ','.join(map(literal,specs))
    sql = f'''copy (select family,id,event,lo,value_checked,fix_ts,settled_for,option_class,final_px,
                     value_flags,final_flags from read_parquet({literal(source)}) where family in ({domain})
                     order by family,id) to {literal(csvfile)} (header)'''
    subprocess.run([shutil.which('duckdb') or '/opt/homebrew/bin/duckdb',':memory:', '-c',sql],check=True)
    with csvfile.open() as src:
        records = list(csv.DictReader(src))
    ladders = defaultdict(list)
    for r in records:
        instrument, token = r['id'].split()
        if instrument != r['event'] or token[0]!=r['option_class']:
            raise ValueError(f'unbound symbol {r}')
        ladders[r['family']].append((Decimal(r['lo']),Decimal(token[1:])))
    multipliers = {}
    for name,(declaration,terms) in specs.items():
        # Percent quotes are percentage points; raw symbol numerals are basis points.
        # Count quantities instead have named integer strikes. Both dimensions are
        # stated by the template, not deduced from a settlement value.
        if '%' in declaration['text']:
            if any(raw*100!=named for raw,named in ladders[name]):
                raise ValueError('percent scale mismatch')
            multipliers[name]=Decimal(1)
        else:
            increment = Decimal(terms.split(' strikes at ')[1].split(' increment')[0].replace(',',''))
            multipliers[name]=scale(ladders[name], increment)
    doc = digest(source)
    for i,r in enumerate(records):
        key=r['family']
        row=dict(issuer='CME',id=r['id'],key=key,sha256=doc,row=i,source=source.name,
                 strike=str(Decimal(r['lo'])*multipliers[key]),raw_strike=r['lo'],
                 scale=str(multipliers[key]),measurement=r['value_checked'],
                 affirmative={'C':True,'P':False}[r['option_class']],
                 value_flags=r['value_flags'],final_flags=r['final_flags'],cut=r['fix_ts'])
        if not r['value_checked'] or not r['final_px']:
            row['reason']='no paired settlement in source projection'
        elif Decimal(r['final_px']) not in (0,1):
            row['reason']='nonbinary amount'
        else:
            row['observed']=Decimal(r['final_px'])==1
        yield specs[key][0],row


def descriptions(root):
    directory=root/'gemini_recent'
    pages=sorted((directory/'objects').glob('*.json.gz'))
    state=json.loads((directory/'STATE.json').read_bytes())
    if not state['done'] or sorted(state['have'])!=[p.stem for p in pages]:
        raise ValueError('nonterminal description archive')
    for page in pages:
        sha=digest(page)
        for i,event in enumerate(json.loads(gzip.decompress(page.read_bytes()),parse_float=str)['data']):
            for j,c in enumerate(event['contracts']):
                key=c['instrumentSymbol']
                row=dict(issuer='Gemini',key=key,id=key,source=page.name,sha256=sha,row=[i,j])
                fields=c['description']['content']
                if len(fields)!=1 or fields[0]['nodeType']!='text':
                    raise ValueError('compound rich text layer')
                raw=fields[0]['value']
                # A resolution and its explicit alternative are the first two sentences.
                # Segment by sentence punctuation, retaining the rest of the document.
                first,sep,tail=raw.partition('. ')
                second,sep2,rest=tail.partition('. ')
                text=first+sep+second+sep2.rstrip()
                declaration=dict(issuer='Gemini',key=key,text=text,whole=raw,sha256=sha,
                                 locator=[i,j],terms=c['termsAndConditionsUrl'])
                if c.get('isCombo'):
                    row['reason']='requires joint component observations'
                elif c['status']!='settled' or c['resolutionSide'] not in ('yes','no'):
                    row['reason']='no final binary outcome'
                else:
                    row.update(measurement=str(c['settlementValue']),strike=str(c['strike']['value']),
                               true_label='Yes',false_label='No',affirmative=True,observed=c['resolutionSide']=='yes')
                yield declaration,row


def build(archive,layers,source,out):
    out.mkdir(exist_ok=False)
    declarations={}
    counts=Counter()
    with (out/'observations.jsonl').open('x') as stream:
        for generator in (economic(layers,source,out),descriptions(archive)):
            for declaration,row in generator:
                if declarations.setdefault((row['issuer'],row['key']),declaration)!=declaration:
                    raise ValueError('competing governing versions')
                counts[row['issuer'],row.get('reason','paired')]+=1
                print(json.dumps(row),file=stream)
    with (out/'declarations.jsonl').open('x') as stream:
        for rule in declarations.values():
            print(json.dumps(rule),file=stream)
    print(counts)


if __name__=='__main__':
    build(*map(Path,sys.argv[1:]))
