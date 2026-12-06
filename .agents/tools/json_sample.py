"""Show the shape of a JSON file (plain or .gz): for an array, its length, a count by one field, and whole items.

Usage: json_sample.py FILE [--by FIELD] [--where FIELD=VALUE] [--items N]

Read-only, from Python's own JSON parser. Items are printed whole, one per line.
"""

from __future__ import annotations

import collections
import gzip
import json
import sys
from pathlib import Path


def main() -> None:
    path = Path(sys.argv[1])
    options = sys.argv[2:]
    value = lambda flag, default=None: options[options.index(flag) + 1] if flag in options else default
    raw = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    data = json.loads(raw)
    if not isinstance(data, list):
        print(json.dumps(data, sort_keys=True)[:6000])
        return
    print(f"{path}: {len(data)} items")
    by = value("--by")
    if by:
        for key, count in collections.Counter(str(item.get(by)) for item in data).most_common():
            print(f"  {by}={key}: {count}")
    where = value("--where")
    if where:
        field, _, wanted = where.partition("=")
        data = [item for item in data if str(item.get(field)) == wanted]
        print(f"{len(data)} items with {where}")
    for item in data[: int(value("--items", "2"))]:
        print(json.dumps(item, sort_keys=True))


if __name__ == "__main__":
    main()
