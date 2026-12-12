"""Audit positive and separating controls against the original public receipts."""
from collections import Counter
import json
from pathlib import Path
import sys

from combinations import digest, pages, utc_ns

HERE = Path(__file__).resolve().parent
FIXTURES = HERE.parent / 'tests/fixtures/combination'


def rows(path):
    with path.open() as stream:
        yield from map(json.loads, stream)


def audit(root):
    counts = Counter()
    for tag, text in zip(rows(HERE/'combination-tags.jsonl'),
                         rows(FIXTURES/'training.jsonl'), strict=True):
        path, = (p for p in (root/tag['name'], root.parent/'definition'/tag['name']) if p.is_file())
        if path.read_bytes() != text.encode() or digest(text.encode()) != tag['sha256']:
            raise ValueError(path)
        counts['document'] += 1
    for file in ('authority.jsonl','combination-scopes.jsonl'):
        for e in rows(HERE/file):
            path = root/e['file']
            raw = path.read_bytes()
            if 'url' in e and raw.splitlines()[0].decode() != 'URL: ' + e['url']:
                raise ValueError(('origin',path))
            target = e['text'].encode()
            first = e['offset']
            if raw[first:first+len(target)] != target:
                raise ValueError(('changed passage',path,first))
            counts['passage'] += 1
    for test in rows(FIXTURES/'dated.jsonl'):
        if (root/test['file']).read_bytes() != test['body'].encode():
            raise ValueError(test['file'])
        counts['dated layer'] += 1
        counts['date roles'] += len(test['labels'])
    for filename,body in rows(FIXTURES/'sequences.jsonl'):
        if (root/filename).read_bytes() != body.encode():
            raise ValueError(filename)
        counts['sequence'] += 1
    # Regenerate the full set of premature closures under the linked
    # all-components criterion, independent of the compiler or its outputs.
    earlier = json.loads((FIXTURES/'held.json').read_bytes())[1]
    if earlier.encode() != (root/'gemini-original.md').read_bytes():
        raise ValueError('old contract terms changed')
    url = earlier.splitlines()[0].split()[1]
    expected = {r[0]: r for r in rows(FIXTURES/'historical.jsonl')}
    for row,loc,_ in pages(root/'settled','combos'):
        contract = row['contract']
        if url not in contract['description']:
            continue
        parent = contract['resolvedAt']
        legs = []
        for leg in sorted(row['legs'], key=lambda x:x['legIndex']):
            child = leg['contract']
            outcome = child['resolutionSide']
            if outcome not in ('yes','no'):
                raise ValueError(('not binary',child['instrumentSymbol']))
            legs.append([child['instrumentSymbol'],leg['requiredOutcome'].lower(),
                         str(int(outcome=='yes')),str(int(outcome=='no')),child['resolvedAt'],
                         leg.get('legOutcome'),leg.get('resolvedAt')])
        counts['earlier criterion'] += 1
        if max(utc_ns(x[4]) for x in legs) <= utc_ns(parent):
            continue
        name = contract['instrumentSymbol']
        if contract['resolutionSide'] != 'no' or expected.pop(name) != [name,loc,'0',parent,legs]:
            raise ValueError(('altered control',name))
        counts['earlier closure'] += 1
    if expected:
        raise ValueError(('missing receipts',sorted(expected)))
    print(counts)


if __name__ == '__main__':
    audit(Path(sys.argv[1]))
