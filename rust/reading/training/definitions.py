"""Prepare the archived text-only link challenge, or grade a sealed native result.

Example generation and grading are offline. Raw authorities, queries and declarations
are distinct from the annotations, which never go in a replay request. A query's
publication calendar is given. No magnitude, polarity or range projection is given.
"""
from collections import Counter, defaultdict
import csv
from datetime import datetime
from fractions import Fraction
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def records(path):
    with path.open() as stream:
        yield from map(json.loads, stream)


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def span(body, i, text):
    if body[i:i+len(text)] != text:
        raise ValueError((text, i, body[i-12:i+20]))
    a = len(body[:i].encode())
    return [a, a + len(text.encode())]


def layers():
    for r in records(HERE/'multi-train.jsonl'):
        if r['identity'] in ('FF','CPIC','CPIY','ECFD','ECCPI'):
            yield r['identity'],r['page'],r['packed_sha256'],r['locator'],r['text']
    for r in records(HERE/'ordering.jsonl'):
        if r['file']=='FFRANGETermsandConditions.pdf.gz':
            yield 'FFRANGE','forecastex/objects/regulatory/'+r['file'],r['sha256'],r,r['text']


def operative(data):
    for key,file,digest,locator,question in layers():
        path=data/('xvenue/settle_full' if file.endswith('.gz') else 'reading/evidence')/file
        raw=path.read_bytes()
        if sha(raw)!=digest:
            raise ValueError(f'replaced authority {file}')
        if file.endswith('.gz'):
            pdf=gzip.decompress(raw)
            raw=subprocess.check_output(['pdftotext','-layout','-','-'],input=pdf)
            if sha(raw)!=locator['layer']:
                raise ValueError('different rendering')
            links=subprocess.check_output(['pdfinfo','-url','-'],input=pdf).decode().splitlines()[1:]
            links=sorted(set(s.split()[-1] for s in links if s.strip()))
        else:
            links=[]
        first,last=locator['chars']
        body=raw.decode()
        if body[first:last]!=question:
            raise ValueError('different question')
        # CME product sections in one publication, ForecastEx one PDF per declaration.
        start=0 if file.endswith('.gz') else body.rindex('Product Name:',0,first)
        stop=len(body) if file.endswith('.gz') else body.index('Product Name',last)
        section=body[start:stop]
        yield key,dict(key=key,registry='published text layer',source=file+'#'+str(start),
            root=digest,sha256=sha(section.encode()),text=section,links=links,
            question=span(section,first-start,question)),question


def training(root,questions,terms):
    # Teach the reduction port by intervening on the known CME operator.
    # No ForecastEx range definition is in the operator supervision.
    base=questions['ECFD']
    for clause in [base, 'It measures the lower bound of the published interval.',
                   'The reported index is the lower bound of the interval.',
                   'Apply the lower bound when determining the central bank range.']:
        for op,label in [('lower bound',1),('midpoint',2),('upper bound',3)]:
            body=clause.replace('lower bound',op)
            yield dict(task='operation',query='',text=body,marks=[span(body,body.index(op),op.split()[0])+[label]])
    for body in [terms[k]['text'] for k in ('ECCPI','CPIC','CPIY')]+[
                 'The committee may lower the target.', 'The result was higher than expected.',
                 'No estimate for the range is available.', 'It is above the stated threshold.']:
        yield dict(task='operation',query='',text=body,marks=[])
    for sample in records(HERE/'link-anchors.jsonl'):
        raw=(root/sample['file']).read_bytes()
        body=raw.decode()
        if body.splitlines()[0]!='URL: '+sample['url'] or sha(raw)!=sample['sha256']:
            raise ValueError('changed source '+sample['file'])
        labeled=dict(sample['spans'])
        if 'ECFD' in labeled:
            labeled['FF']=labeled['ECFD']
        # Cross each query with other publications, including same-unit negative
        # controls. Only source-linked positions are positive.
        for key in ('FF','ECFD','CPIY','CPIC','ECCPI'):
            marks=[span(body,i,text)+[role] for i,text,role in labeled.get(key,[])]
            yield dict(task='argument',query=questions[key],text=body,marks=marks)
            # Counterfactuals on the training authorities only. A different
            # verb must change sign even in an otherwise identical context.
            if key=='ECCPI' and marks:
                a,b,role=marks[0]
                old,new=('increased','decreased') if role==1 else ('decreased','increased')
                cut=a-len(old)-1
                if raw[cut:a]!=old.encode()+b' ':
                    raise ValueError('polarity intervention outside annotation')
                changed=raw[:cut]+new.encode()+raw[a-1:]
                yield dict(task='argument',query=questions[key],text=changed.decode(),
                           marks=[[a,b,3-role]],scenario='polarity')
                begin=raw.rindex(b'The Consumer Price Index for All Urban',0,a)
                for content,k in [(raw,role),(changed,3-role)]:
                    piece=content[begin:b].decode()+' percent on a seasonally adjusted basis.'
                    yield dict(task='argument',query=questions[key],text=piece,
                               marks=[[a-begin,b-begin,k]],scenario='subclause')
            if key=='CPIC' and marks:
                a,b,role=marks[0]
                for ending in ('over the year','over the past year','over the past 12 months'):
                    start=raw.rindex(b'The all items',0,a)
                    text=raw[start:b].decode()+' percent '+ending+'.'
                    yield dict(task='argument',query=questions[key],text=text,
                               marks=[[a-start,b-start,role]],scenario='period')
            # Do not drop the subject. A dissent can name exactly the same
            # quantities as the decision, in exactly the same units.
            if len(marks)==2:
                start=raw.rindex(b'Committee decided',0,marks[0][0]);stop=marks[-1][1]
                piece=raw[start:stop].decode()+' percent.'
                yield dict(task='argument',query=questions[key],text=piece,
                    marks=[[a-start,b-start,k] for a,b,k in marks],scenario='subclause')
                for subject in ['A dissenter preferred','The minority would have preferred']:
                    yield dict(task='argument',query=questions[key],text=piece.replace(
                        'Committee decided',subject),marks=[],scenario='dissent')


def prices(data,day):
    path=data/'xvenue/settle_full/forecastex/objects/prices'/('daily_prices_'+day+'.csv.gz')
    blob=path.read_bytes()
    for i,r in enumerate(csv.DictReader(io.StringIO(gzip.decompress(blob).decode()))):
        if r['date'].replace('-','')!=day:
            raise ValueError('price calendar mismatch')
        parts=r['event_contract'].split('_')
        if parts[0]=='FF' and r['expiration_date'][:10]==r['date']:
            yield dict(key='FF',date=r['date'],id=r['event_contract']+':'+r['subtype'],
                       strike=parts[2],row=i,sha256=sha(blob),affirmative={'YES':True,'NO':False}[r['subtype']],
                       observed={'0.00':False,'1.00':True}[r['settlement_price']],
                       reference_day=datetime.strptime(parts[1],'%m%d%y').strftime('%Y%m%d'))


def events(data,root,old):
    for base in [root/'announcements',old/'fed']:
        for path in sorted(base.glob('*.md')):
            yield from prices(data,path.stem)
    for sub in ['fed','bls/transfer']:
        for row in records(old/sub/'observations.jsonl'):
            if row['key']!='FF':
                yield row


def prepare(data,out):
    root=data/'reading/d4/definition'
    old=data/'reading/d4/generalization-v8'
    out.mkdir(exist_ok=False)
    terms,query={},{}
    for key,doc,q in operative(data):
        terms[key],query[key]=doc,q
    # The same literal question with a counterfactual governing amendment. No
    # changed source is ever graded as a historical publication.
    for replacement,tag in [('lower bound','A'),('upper bound','B')]:
        doc=terms['FF']
        if doc['text'].count('midpoint')!=1:
            raise ValueError('intervention address')
        text=doc['text'].replace('midpoint',replacement)
        terms[tag]=dict(doc,key=tag,text=text,sha256=sha(text.encode()),registry='intervention')
    with (out/'terms.jsonl').open('x') as stream:
        for doc in terms.values():
            print(json.dumps(doc),file=stream)
    with (out/'training.jsonl').open('x') as stream:
        for row in training(root,query,terms):
            print(json.dumps(row),file=stream)
    raw=(root/'openmarket.md').read_bytes()
    (out/'table.json').write_text(json.dumps(dict(text=raw.decode(),source=raw.decode().splitlines()[0][5:],
                                                 sha256=sha(raw),registry='public table layer')))
    strikes=defaultdict(set);days=defaultdict(set);issuance=defaultdict(list)
    for r in events(data,root,old):
        key=r['key'];day=r['date'].replace('-','')
        strikes[key,day].add(r['strike'])
        if 'reference_day' in r:
            days[day].add(r['reference_day'])
        issuance[key,day].append({k:r[k] for k in ('id','source','row','sha256','strike') if k in r})
    for key,day in list(strikes):
        if key=='FF':
            for k in ('A','B','FFRANGE'):
                strikes[k,day]=strikes[key,day]
                issuance[k,day]=issuance[key,day]
    announcements,bls={},{}
    for base in [root/'announcements',old/'fed']:
        for path in base.glob('*.md'):
            announcements[path.stem]=path
    for path in (old/'bls').glob('*.md'):
        bls[path.stem.replace('-','')]=path
    if set(announcements)&set(bls):
        raise ValueError('distinct calendars require explicit per-issuer association')
    with (out/'requests.jsonl').open('x') as stream:
        for (key,day),values in sorted(strikes.items()):
            raw=(announcements|bls)[day].read_bytes()
            body=raw.decode()
            if len(days[day])>1:
                raise ValueError('multiple stated effective days')
            literals=sorted(issuance[key,day],key=lambda r:r['id'])
            print(json.dumps(dict(key=key,id=key+':'+day,source=body.splitlines()[0][5:],
                registry='public release layer',sha256=sha(raw),text=body,strikes=sorted(values),
                printed=sorted(map(int,days[day])),date=int(day),issuance=literals)),file=stream)
    print(len(terms),'scopes,',len(strikes),'requests')


def number(q):
    def magnitude(words):
        return sum(x<<(64*i) for i,x in enumerate(words))
    negative,n,d=q
    return Fraction(-magnitude(n) if negative else magnitude(n),magnitude(d))


def score(data,out,verdicts):
    root=data/'reading/d4/definition'
    old=data/'reading/d4/generalization-v8'
    requests={r['id']:r for r in records(out/'requests.jsonl')}
    expected={x['id']:(r['key'],x['sha256'],x['row'],x['strike'])
              for r in requests.values() if r['key'] not in ('A','B','FFRANGE') for x in r['issuance']}
    if not expected:
        raise ValueError('no original claims')
    results={}; counts=Counter();contrasts=Counter();failures=0
    for row in records(verdicts):
        key=row['id'];r=row['result'];request=requests.pop(key)
        if 'error' in r or len(r['hypotheses'])!=1:
            print(key,r.get('error','competing'),Counter(o[0] for o in r.get('operations',[])),len(r.get('selected',[])))
            failures+=1
            continue
        h=r['hypotheses'][0]
        if sha(json.dumps(r['decision'],ensure_ascii=False,separators=(',',':')).encode())!=r['decision_id']:
            raise ValueError('decision mismatch')
        if [x['strike'] for x in h['strikes']]!=request['strikes']:
            raise ValueError('altered ladder')
        results[key]=number(h['value']),{v['strike']:v for v in h['strikes']}
        if key.startswith('FF:'):
            if len(h['tables'])!=1 or number(h['tables'][0]['effective']['value'])!=number(h['value']):
                raise ValueError(('independent named column differs',key,h['tables'],h['value']))
            contrasts['table levels matched']+=1
    if requests:
        raise ValueError('missing predictions')
    seen=set()
    for x in events(data,root,old):
        if x['id'] in seen:
            raise ValueError('duplicate event side')
        seen.add(x['id'])
        if expected.pop(x['id'])!=(x['key'],x['sha256'],x['row'],x['strike']):
            raise ValueError('changed settlement source or declaration')
        day=x['date'].replace('-','');key=x['key'];name=key+':'+day
        if name not in results:
            counts[key,'unbound']+=1;failures+=1
            continue
        value,ladder=results[name];v=ladder[x['strike']]
        if 'measurement' in x and x['measurement'] and Fraction(x['measurement'])!=value:
            counts[key,'wrong measurement']+=1;failures+=1
        if 'reason' in x:
            counts[key,x['reason']]+=1;failures+=1
        elif (v['activated']==x['affirmative'])==x['observed']:
            counts[key,'agreement']+=1
        else:
            counts[key,'disagreement']+=1;failures+=1
        if 'translations' in v:
            for j in range(3):
                for k in range(j):
                    if not any(states[j]!=states[k] for delta,equal,states in v['translations']):
                        raise ValueError('unseparated hypotheses')
            contrasts['separated']+=1
        if key=='FF':
            if v['by_meeting_day']!=v['activated']:
                contrasts['day vs effective date flip']+=1
        if key=='FF' and all(k+':'+day in results for k in ('A','B','FFRANGE')):
            lower,upper,held=[results[k+':'+day][0] for k in ('A','B','FFRANGE')]
            if not (lower<value<upper==held and lower+upper==2*value):
                raise ValueError((day,lower,value,upper,held))
            contrasts['same question changed definition']+=1
    print(len(seen),'sides',counts,contrasts)
    if failures or not seen or expected:
        raise SystemExit(1)


if __name__=='__main__':
    {'prepare':prepare,'score':score}[sys.argv[1]](*map(Path,sys.argv[2:]))
