# rows/evidence/

- [`sources/`](sources/manifest.json): each publisher document whole, as fetched, named `<sha256>.<ext>`.
  - `manifest.json` lists each document's key, origin, issuer, URL, fetch time, status, content type and size.
  - A row's passages cite `[start, stop)` byte spans of these exact bytes.
- [`fixtures/`](fixtures/): frames the codec's tests read.
