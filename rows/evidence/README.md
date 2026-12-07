# Primary Evidence Corpus (`rows/evidence/`)

Holds the raw primary-source bytes and real captured wire frames referenced by the single canonical row tables in [`../establishes.json`](../establishes.json) and [`../world.json`](../world.json):

- **[`sources/`](sources/manifest.json)** — `49` exact whole fetched issuer documents named `<sha256>.<ext>` (API specs, WebSocket/SBE/TWS docs, fee schedules, CFTC filings, DCM rulebooks, ForecastEx S3 CSVs, CME FTP product file). Every `Passage` in `../establishes.json` and `../world.json` cites a verified `[start, stop)` byte span into these exact bytes.
- **[`fixtures/`](fixtures/)** — `75` real captured wire frames across Kalshi, Polymarket US, IBKR, ForecastEx, CME, and Coinbase, verified by [`../verify_rows.py`](../verify_rows.py) and Rust `codec`/`desk` fixture test suites.
