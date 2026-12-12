"""Evaluate predicates by their extension on all three scalar order cells.

ordering.py prepare REGULATORY_DIR OUT_DIR
ordering.py score OUT_DIR VERDICTS

The annotated text is an issuer's sample question. The three measurement values
and the contrast templates are interventions, not historical settlement labels.
The primary denominator counts each distinct question once. Additional reports
keep every source and identify forms outside a two-scalar ordering experiment.
"""
import hashlib
import gzip
from intervene import intervene
import json
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent


def records(file):
    with file.open() as stream:
        yield from map(json.loads, stream)


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def prepare(regulatory, directory):
    training = [r for split in ('train','multi-train') for r in records(HERE/f'{split}.jsonl')]
    generated = intervene(training, json.loads((HERE/'interventions.json').read_text()))
    exposed = {r['text'] for split in ('test','development','multi-test')
               for r in records(HERE/f'{split}.jsonl')}
    exposed.update(r['text'] for r in training + generated)
    manifest = list(records(HERE/'ordering.jsonl'))
    directory.mkdir(exist_ok=False)
    population = Counter()
    documents = {}
    truth = {}
    seen = set()
    for item in manifest:
        file = regulatory/item['file']
        if file.name in seen:
            raise ValueError(f'duplicate source: {file}')
        seen.add(file.name)
        raw = file.read_bytes()
        if digest(raw) != item['sha256']:
            raise ValueError(f'source version differs: {file}')
        layer = subprocess.check_output(['pdftotext','-layout','-','-'],input=gzip.decompress(raw))
        start,end = item['chars']
        text = layer.decode()[start:end]
        if digest(layer) != item['layer'] or text != item['text']:
            raise ValueError(f'text layer differs: {file}')
        if item['truth'] is None:
            population['non-scalar or multi-attribute']+=1
            continue
        if text in exposed:
            population['previously exposed text']+=1
            continue
        if text in documents:
            if truth[documents[text]['key']] != item['truth']:
                raise ValueError('contradictory annotations')
            population['duplicate question text']+=1
            continue
        documents[text] = dict(key=file.name,issuer='ForecastEx',text=text,
                               sha256=item['sha256'],chars=item['chars'],layer=item['layer'])
        truth[file.name] = item['truth']
        population['natural']+=1
    with (directory/'declarations.jsonl').open('x') as declarations, (directory/'observations.jsonl').open('x') as observations:
        for body,source in documents.items():
            forms = [(body,truth[source['key']],'natural')]
            # Contrast set: change only a unique annotated strict verb. These
            # are gold test interventions, never a runtime reading rule.
            tokens = body.split()
            if tokens.count('exceed')==1 and truth[source['key']]=='001':
                before, after = body.split('exceed')
                for verb, bits in [('meet or exceed','011'),('fall below','100'),('equal','010')]:
                    proposal=before+verb+after
                    if proposal in exposed or proposal in documents:
                        raise ValueError('intervention overlaps another text')
                    forms.append((proposal,bits,verb))
            for text,bits,intervention in forms:
                key=source['key']+':'+intervention
                print(json.dumps(dict(source,key=key,text=text,scenario=intervention)),file=declarations)
                if len(bits)!=3 or set(bits)-set('01'):
                    raise ValueError('invalid order-cell annotation')
                for idx,flag in enumerate(bits):
                    print(json.dumps(dict(key=key,id=key+':'+str(idx),issuer=source['issuer'],
                            measurement=str(idx),strike='1',affirmative=True,observed=flag=='1',
                            row=idx,sha256=source['sha256'],scenario=intervention)),file=observations)
    print(population)


def score(directory, output):
    tests=list(records(directory/'observations.jsonl'))
    expected={r['id']:r for r in tests}
    if len(expected)!=len(tests):
        raise ValueError('duplicate observation ID')
    cases=defaultdict(list)
    for row in records(output):
        if 'verdict' not in row:
            continue
        sample=expected.pop(row['id'])
        if (sample['key'] != row['key'] or sample['sha256']!=row['source']
                or sample['row']!=row['row'] or sample['issuer']!=row['issuer']):
            raise ValueError('wrong source or test condition')
        cases[row['key']].append(row['verdict'])
    if expected or not cases:
        raise ValueError('incomplete test')
    counts=defaultdict(Counter)
    families=defaultdict(list)
    for k,answers in cases.items():
        if len(answers)!=3:
            raise ValueError('missing cell')
        family,variant=k.rsplit(':',1)
        outcome='correct' if set(answers)=={'agreement'} else ','.join(sorted(set(answers)-{'agreement'}))
        counts[variant][outcome]+=1
        families[family].append(outcome)
    contrasts=[a for a in families.values() if len(a)>1]
    print(json.dumps(dict(by_variant=counts,contrast_sets=len(contrasts),
                          all_four=sum(len(a)==4 and set(a)=={'correct'} for a in contrasts)),indent=2))
    if any(set(a)!={'correct'} for a in families.values()):
        raise SystemExit(1)


if __name__=='__main__':
    {'prepare':prepare,'score':score}[sys.argv[1]](*map(Path,sys.argv[2:]))
