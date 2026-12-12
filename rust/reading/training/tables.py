"""Pin source tables for table_replay. Each page records the schema of the extracted
publication, not the semantics of a product. Reconcile against the pull's terminal inventory.
"""
from collections import Counter
import hashlib
import gzip
import json
from pathlib import Path
import sys


def index(root, destination):
    state = json.loads((root/'STATE.json').read_bytes())
    paths = sorted((root/'rows').glob('*.json.gz'))
    if not paths or state['done'] is not True or Counter(state['have']) != Counter(
            f.name.removesuffix('.json.gz')+'.pdf' for f in paths):
        raise ValueError('incomplete publication inventory')
    schema = dict(body='display_name', measurement='exp_value', affirmative='buyer',
                  negative='seller', kind='type', binary='Binary')
    with destination.open('x') as out:
        for path in paths:
            raw = path.read_bytes()
            sha = hashlib.sha256(raw).hexdigest()
            page = json.loads(gzip.decompress(raw))
            column = page['columns'].index(schema['measurement'])
            # Determine the exponent extent of this immutable page; never parse via float.
            powers = {0}
            for record in page['rows']:
                _, sep, exponent = record[column].lower().partition('e')
                if sep and exponent.lstrip('+-').isdecimal():
                    powers.add(abs(int(exponent)))
            fields = dict(schema, max_exponent=max(powers))
            print(json.dumps(dict(path=str(path.resolve()),sha256=sha,schema=fields)),file=out)
        print(json.dumps(dict(total=len(paths))),file=out)
    print(len(paths),'source files')


if __name__ == '__main__':
    index(*map(Path,sys.argv[1:]))
