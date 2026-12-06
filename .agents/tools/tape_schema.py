"""Print the tables of a SQLite tape with their columns and row counts, read-only.

Usage: tape_schema.py TAPE [TAPE ...]
"""

from __future__ import annotations

import sqlite3
import sys
from pathlib import Path


def main() -> None:
    for name in sys.argv[1:]:
        path = Path(name).resolve()
        con = sqlite3.connect(f"file:{path}?mode=ro", uri=True, timeout=60)
        print(f"## {name} ({path.stat().st_size / 1e6:,.1f} MB)")
        tables = [row[0] for row in con.execute(
            "select name from sqlite_master where type='table' and name not like 'sqlite_%' order by name")]
        for table in tables:
            columns = [row[1] for row in con.execute(f"pragma table_info({table})")]
            (count,) = con.execute(f"select count(*) from {table}").fetchone()
            print(f"{table}\t{count:,} rows\t{', '.join(columns)}")
        con.close()
        print()


if __name__ == "__main__":
    main()
