# SemArb Canonical Rows (`rows/`)

Single source of truth for venue, issuer, protocol, fee, determiner, and wire-evidence rows, aligned **1:1** with the machine-checked Lean 4 world specification in [`lean/SemArb/World/`](../lean/SemArb/World/):

- **[`establishes.json`](establishes.json)** — `59` canonical `SemArb.World.Establishes` rows (`lean/SemArb/World/Evidence.lean`), supporting both legacy imported `.jsonl.zst` channels and native `desk record` `.tape` channels:
  - Zero stored `force` (derived strictly via `forceOf(attr, origin, mechanism)`);
  - Non-empty verified `Passage` byte spans into [`evidence/sources/`](evidence/sources/manifest.json);
  - Exact `MatchClause`, `ProvenanceStratum`, `CoverageProtocol` (deriving `canEstablishWhole`), `EntityKeyBinding` (typed `Kind`), `InstantBinding` (`stepNs > 0`), `FieldBinding` with `FieldPresence` (`required` / `optionalNoDefault` / source-licensed `absentMeansEmptyCollection`), non-empty guarded `OutputSpec`, `RevisionRule`, `OpenPremise`, and Rule 5.3(n)(vii) `lineageClasses`.
- **[`world.json`](world.json)** — Canonical `SemArb.World.Schema` + `Amount` + `History` rows:
  - `12` `PartySpec`s, `5` `AssetSpec`s, `7` `ClockSpec`s, `6` `MarginGroupSpec`s, `7` `ProtocolSpec`s, `29` `Provision`s (exact rational `AmountExpr` fee/funding laws, rate allowances, balance precision, PMUS Rule 5.3(n)(vii) purposive `refrain`, ForecastEx Rule 401(c)–(d) opposing-buy extinguishment, and Kalshi/PMUS/ForecastEx determiner & fallback powers), and `21` `WriterAttribution` entries.
- **[`evidence/sources/`](evidence/sources/manifest.json)** — `49` whole primary issuer documents (`10.98 MB`), each archived verbatim as `<sha256>.<ext>` with exact URL and fetch UTC timestamp.
- **[`evidence/fixtures/`](evidence/fixtures/)** — `75` real captured wire frames spanning all `59` `Establishes` rows (consumed by both `verify_rows.py` and Rust `codec`/`desk` fixture suites).
- **[`verify_rows.py`](verify_rows.py)** — Zero-dependency Python 3 stdlib verifier validating all `49` issuer documents, `70` passage byte spans, 1:1 Lean schema conformance, typed entity-key referential integrity, derived `forceOf` (`4` relayed publisher rows derive `reportive`), MECE unique classification across `75/75` fixtures on both legacy and native channels, and exact `fractions.Fraction` evaluation of every fee/funding `AmountExpr` against `lean/SemArb/SpecTests.lean` and primary fee schedules.

## Verification

```bash
python3 rows/verify_rows.py
```
