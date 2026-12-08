# rows/

What each recorded message is, compiled from each publisher's own documents.

- [`schema_sources.json`](schema_sources.json): every channel the desk records, and every row.
  - **A channel** is a flow (its origin, and the channel, which is the endpoint). It also states the grammar its units are written in (the codec reader that makes their tree) and how a unit tells which row it is.
  - **A row** names the publisher's schema its shape is compiled from.
- [`wire_schemas.json`](wire_schemas.json): schemas for publishers that state their messages in a reference page or in prose rather than in a machine-readable schema. Each one cites its archived document.
- [`compile_schemas.py`](compile_schemas.py): the compiler. With `--mode pure`, each row's shape comes from the publisher's schema alone, with no departure and no meaning. Its output is deterministic.
- [`compiled/pure.json`](compiled/pure.json): the catalog the compiler writes.
  - It is read by `codec::rows_description::LoadedCatalog` and held in force by `exact::evidence::in_force` ([`rust/codec/tests/catalog.rs`](../rust/codec/tests/catalog.rs)).
  - The recorder is constructed from it: a plan entry whose origin and channel it does not hold does not load.
- [`evidence/`](evidence/README.md): the publishers' documents, and the frames the codec's tests read.

```bash
.venv/bin/python rows/compile_schemas.py --mode pure --out rows/compiled/pure.json
```
