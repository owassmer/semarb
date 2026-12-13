# Clause induction and replay

`induction::Parser` takes an immutable cited passage, a GLiNER2.5 checkpoint, the ordered `spans.json` prompt and a trained clause head. It consumes no ticker, venue strike field, price, result or settlement timestamp. It scores all labeled spans and directed argument edges (including the start and end of each dependent mention), using one encoder pass for a passage. `with_roster` also takes the issuer’s set of names, never numeric measurements or results. The chart stores raw logits. `program::CompiledClause` retains that chart beside the type-correct hypotheses and diagnostics. Those hypotheses are experimental, not a probability law or a source of capital constraints.

The graph annotations are manual supervision on retained texts. Each line records the source SHA-256, a zero-based row and field or a nested locator (including a PDF text-layer digest where applicable), exact text, `[role, start, end)` nodes (Unicode character offsets), and `[parent_node, argument_role, child_node]` edges. A node's first word is its attachment anchor. Run `audit.py` against the archive to check provenance and event overlap. `train.jsonl` and `multi-train.jsonl` supply supervision. The model also learns the text between adjacent graph constituents from those same training examples. The transfer split groups by document, nested event, or separately published product section. CME entered v8 entirely out of training; after inspecting failures I moved ECCPI and ECFD to training. The remaining CME events are same-document regression controls. The first 10 examples were moved to `development.jsonl` after inspecting errors. `test.jsonl` is disjoint by text and source page from both, and by Kalshi event; some constructions repeat between partitions. Results from repeated model iterations on it are regression measurements, not independent evidence of transfer to unseen constructions.

Run from `rust/`. `ARCHIVE` is the root containing `kalshi_settled/` and `pmus_closed/`. `CHECKPOINT` is the local `fastino/gliner2.5-base-v1` snapshot. The training environment needs the published `gliner2`, PyTorch and `safetensors`; `drive.py` runs offline. For the Rust checks, pass `--features metal` and set `BURN_DEVICE=metal` only on a Metal-capable host. Use `BURN_DEVICE=flex` for CPU parity.

```sh
python reading/training/audit.py "$ARCHIVE" "$ARCHIVE/kalshi_settled/p000031.json.gz" "$ARCHIVE/kalshi_settled/p004467.json.gz"
python reading/reference/drive.py train-clause "$REFERENCE_PYTHON" "$CHECKPOINT" "$OUT"
cargo run --locked --release -p reading --example clause_check -- "$CHECKPOINT" "$OUT"
cargo run --locked --release -p reading --example clause_replay -- "$CHECKPOINT" "$OUT" "$OUT/replay.jsonl" "$ARCHIVE/kalshi_settled/p000031.json.gz" "$ARCHIVE/kalshi_settled/p004467.json.gz"
python reading/training/windows.py "$ARCHIVE/pmus_closed" "$BREAKS_CSV" "$RECEIPTS" "$OUT/windows.jsonl"
ARCHIVE="$ARCHIVE" RECEIPTS="$RECEIPTS" python reading/training/test_windows.py
cargo run --locked --release -p reading --example window_check -- "$CHECKPOINT" "$OUT" "$OUT/windows.jsonl"
```

`clause_check` holds the native token IDs, logits and complete typed graphs to the separately produced tensors. It also reverses the batch and compares batch and singleton results. `clause_replay` records each candidate graph and every refusal for the supplied Kalshi pages. It distinguishes an unverified scalar probe, a single dated statistic, and a comparison of distinct timestamped publications. In the latter case, it records competing target disclosures separately, even where activation is unchanged. A stated local clock that contradicts the published instant is a binding failure, never silently reinterpreted. It never infers the converse, counts a false guard as a paid NO, or supplies an earlier fixing from the listing's closing data. `window_check` uses the two published endpoints as the values of their respective source-addressed measurements, not as invented arrays of historical ticks. It compares the activated label against the named side and a SHA-256-pinned response from the issuer's settlement endpoint, and fails on disagreement. The mapping for this challenge is from [the issuer's UP_DOWN schema](https://docs.polymarket.us/api-reference/market/overview); a missing opening target inferred from other publications is not a direct target observation. The separate positional inversion control uses market 1406666. The challenge set consists of known disagreements, not a representative performance estimate. Both replay tools preserve failure evidence and return a nonzero exit status on incomplete checks.

A clause-local graph is not a full settlement relation. Source identity, external definitions, amendments, discretion, cross-claim dependencies and calibrated effect laws require their own evidence. None of these diagnostics is a live reader or a D4 promotion gate.

## Generalization by operator and operand

Each order annotation encodes the condition below, at and above the strike (in that order). The operator training term contrasts nodes sharing the same argument ports. The actual training text and the intervention policies are hashed separately. The latter change only the annotated operator and translate following offsets; they are offline examples, never evidence that an issuer wrote the changed sentence. Never put an observed payout on an intervention.

The transfer cohort in ordering.jsonl records 236 ForecastEx questions first reviewed after the 44-graph regression suite. The preparation step verifies the regulatory PDF and extracted text digests, removes already used and duplicate question texts, and emits all three order cells per applicable question. An additional contrast set varies the relation on held-out subjects. Score a contrast set correct only when all three cells agree for all four wordings. The treatment and control share the same text split. Use the issuer's extracted regulatory directory as REGULATORY_DIR.

    python reading/training/test_intervene.py
    python reading/training/ordering.py prepare "$REGULATORY_DIR" "$OUT/ordering"
    cargo run --release --locked -p reading --example transfer -- "$CHECKPOINT" "$OUT" "$OUT/ordering/declarations.jsonl" "$OUT/ordering/observations.jsonl" "$OUT/ordering/verdicts.jsonl"
    python reading/training/ordering.py score "$OUT/ordering" "$OUT/ordering/verdicts.jsonl"

The result is operator transfer under supplied scalar measurements. Qualification, economic coordinate identity, source precedence and actual cash require the archive tests as well. Each new fit must rerun the archive tests so improvements on contrast questions cannot hide regressions on issuer language.

## Cross-issuer replay

Run these commands from rust/ with a fresh output directory. Use the same head throughout. The audit requires pdftotext and the pinned text layer of the [CME specifications](https://www.cmegroup.com/content/dam/cmegroup/markets/prediction-markets/files/event-contract-specifications.pdf) with its source URL manifest under data/reading/evidence. The observation builder uses the DuckDB CLI and the event-contract warehouse export of GLBX.MDP3 definition and statistics records.

```sh
python reading/training/tables.py "$ARCHIVE/cdna" "$OUT/table-pages.jsonl"
cargo run --release --locked -p reading --example table_replay -- "$CHECKPOINT" "$OUT" reading/training/multi-train.jsonl "$OUT/table-pages.jsonl" "$OUT/tables.jsonl"
python reading/training/transfer.py "$ARCHIVE" "$LAYERS" "$CME_PARQUET" "$OUT/panel"
cargo run --release --locked -p reading --example transfer -- "$CHECKPOINT" "$OUT" "$OUT/panel/declarations.jsonl" "$OUT/panel/observations.jsonl" "$OUT/panel/verdicts.jsonl"
```

Table replay learns symbolic notation from the trained parser's source-linked propositions, transports their exact ordering cells and records a verdict for every row or physical line. A published side amount must be positive with the opposing amount zero to identify direction. Mixed outcomes, zero/zero and nonnumeric measurements are separate diagnostics. The transfer panel binds declaration parameters independently of measurements. It records nominal predicate tests at the supplied fix (and both affirmative and negative resolutions when stated). The panel retains the source projection's missing pairs, price flags and unbound combinations. Its score is a retrospective nominal-direction check. Controls for rules with review, corrections and differing contracted units require their own dated governing evidence. An incomplete replay exits nonzero.

## Named measurements and joint support

The measurement frame exposes the operator and its cited arguments: series, window, clock, unit, subject, scope, and source where present. A participant difference consumes two scoped quantities. The arithmetic is an exact subtraction, not the absolute value supplied on a spread. The subject control joins the published roster to a separate scoreboard, independently of who won. The unit, event and period are assumptions of the supplied observation set. Scoreboards taken after an event are retrospective evidence, not observations available at issuance. OneFootball requires a supplied alias crosswalk and is a corroborating source, not an issuer-listed settlement authority.

```sh
python reading/training/subjects.py "$SCOREBOARD" "$UNIT" "$OUT/subjects.jsonl" "$EVENT"
python reading/training/boxscore.py "$BOX_MD" "$EVENT_2" "$ALIASES" "$OUT/secondary.jsonl"
cargo run --locked --release -p reading --example subject_check -- "$CHECKPOINT" "$OUT" "$OUT/subjects.jsonl"
```

The diagnostic seed graph uses a learned null. Conditional on the seed mentions, the attachment forest ignores the sign of the argument logits and represents every type-compatible assignment. Enumeration checks rooting, cycles and local arguments. The offline client serializes only the residual joint choice. Named factors share a choice across repeated uses, preserving conditional distributions rather than multiplying model scores. The support check is not an LP feasibility or calibration certificate. For a pinned public example:

```sh
cargo run --locked --release -p judge --features induction --example joint_teacher -- \
  "$CHECKPOINT" "$OUT" reading/tests/fixtures/doge_teacher.jsonl \
  decision-models/baseten-groundhog-latest decision-models/baseten-groundhog-26b-latest \
  qz50x1e reading/tests/fixtures/teacher
```

Use `dry` in place of the last argument to inspect requests. An empty memo directory means the teacher client calls the endpoint with BASETEN_API_KEY. The recorded answer concerns operand orientation only. The two published strikes in the bundle are bound **after** the answer. Changing the operative text, evidence or model version invalidates the memo.

## Archive replay and feedback

`INVENTORY` holds the reconciled page and repeat-page manifests. The runner consumes the full frozen list including repeated observations, not one preferred record per identity. It rechecks every page digest and count. Revisions are reconciled separately across repeated IDs. Each residual is recoverable from its stream, page digest and zero-based row in a half-open interval. A terminal summary is required; never use a partial prefix as a population.

```sh
python reading/training/universe.py "$INVENTORY" "$ARCHIVE/pmus_closed" "$OUT/pages.jsonl"
python reading/training/revisions.py "$INVENTORY" "$OUT/revisions.jsonl"
cargo run --locked --release -p reading --example archive_replay -- \
  "$CHECKPOINT" "$OUT" reading/training/train.jsonl "$OUT/pages.jsonl" "$OUT/archive"
python reading/training/feedback.py "$OUT/pages.jsonl" "$OUT/archive" "$OUT/feedback"
```

The archive pass measures **graph reuse**. Only the texts of the seed examples reach the parser. Substitution transports all compatible graphs to fresh source coordinates and recompiles literals. It never runs a new neural pass on each unmatched row. It exits nonzero on residuals. The timing measures successful transport, not the complete packet-to-repricing path. The feedback process checks disjoint row coverage, emits competing assignments and refutations (not independent labels for each edge), and checks calendar conflicts against the IANA zone database. The separating cases are selected on disagreement; their counts are not estimates of a general error probability.

## Source-conditioned measurements and factored decisions

For scalar order questions the reader learns lexical operator extent from the source graph training partition and its interventions. It scores whole typed attachments including negative endpoint scores. `Chart::order_questions` exposes the best scored derivations per operator and direction; the point prediction uses the learned terminal and the full derivation score against null. These are hypotheses, not constraints. The general clause decoder still has a separate learned-null mention proposal. An unfilled operator variable is not evidence for any one of its possible settings.

`measurement::link` fits a sparse relation between the question and numeric mentions in published text, with separate supervision for the operation in the governing document. It keeps the argument chart and joins paired arguments before choosing a prediction. The temporal test uses first-release text layers from the Federal Reserve and BLS. Training offsets, publication URLs and SHA-256s are in link-anchors.jsonl. The two earlier FOMC releases also appear in the historical replay. Counterfactual mutations of the definition and challenge strikes for FFRANGE are never historical settlements. The replay supplies the operative question address, publication calendar, authority documents and declared strike inputs. It tests the resulting nominal predicate, not all event contingencies or when cash was available. Effective dates read from an archived table must not be used as receipt timestamps.

Run from rust/ with DATA pointing to the retained data/ tree containing xvenue/settle_full and reading/{evidence,d4/{definition,generalization-v8}}. The preparation step verifies the pinned training and declaration layers and freezes requests without payout labels. Save to new paths. The separate grader returns nonzero on any unresolved side, including missing receipts. Check exact signed amounts as well as activations; a wrong amount can give the right side.

    python reading/training/definitions.py prepare "$DATA" "$PANEL"
    cargo run --locked --release -p reading --example definitions -- "$CHECKPOINT" "$HEAD" "$PANEL" "$RESULT"
    python reading/training/verify_factors.py "$RESULT"
    python reading/training/definitions.py score "$DATA" "$PANEL" "$RESULT"
    cargo test --locked --release -p desk --test reader_projection

Each coordinate owns one sorted threshold index with incidences grouped by the exact three-cell truth profile. The hot update branches on the ranks before and after a change and visits only changed occurrences. The cold replay tests every update against direct recomputation and expands the factor to decision:v1 for comparison to the original exact expression at every candidate. The independent verifier reconstructs every assignment and activated effect from the incidence representation, including ties and reversals. Timing is an in-process microbenchmark over successive candidate values in digest order; these transitions are not a live market path. The size comparison counts canonical UTF-8 bytes for activations with source identities, not heap usage or the source archive.

The projection has one row per whole assignment and one cited guard per parameter occurrence. Assignment IDs do not depend on insertion order. False means inactive, not No. The desk control checks the pinned DOGE digest, all four activation rows, missing and conflicting identities, and an atom with non-ASCII characters. The projection is not a custody or order-submission interface.

## Combinations: graph induction, terms in force, and two-clock replay

Run from rust/ on the retained public archive. RAW is data/reading/d4/combinations, next to definition/raw (the series and collection page indexes). PANEL, RESULT and SCORE must be fresh paths. The compiler and tests work without the neural encoder.

    python reading/training/combination_evidence.py "$RAW"
    python reading/training/combinations.py "$RAW" "$PANEL"
    cargo test --release --locked -p reading --no-default-features --lib combination::tests
    cargo run --release --locked -p reading --no-default-features --example combination_replay -- "$PANEL/training.jsonl" "$PANEL" "$RESULT"
    python reading/training/verify_combinations.py "$PANEL" "$RESULT" "$SCORE"

The native sparse head learns semantic sites from the byte intervals in combination-tags.jsonl. Each deadlines tuple gives the predicate and reference starts, half-open modifier span, multiplier, days per unit and business-calendar flag. Predicate attachment and duration substitution are separate. A zero-day bound means *by that date*, not midnight. The calendar for business-day arithmetic must be supplied by the obligation. authority.jsonl contains marked date arguments and negatives, including printed notice date, effective date, corrected award, a later credit, a regulatory receipt and the earliest permitted listing date. An earliest listing date can rule out a version; only the mandate can establish it.

combination-graphs.jsonl holds supervised term graphs, paired by source digest, with edges [semantic role, output port, operation, operands...]. The shared ! output annotates the relation rather than defining a term. The grammar factors the graphs at aligned roles. When a role has multiple expansions, it learns separating context from the incident ports. It joins the resulting fragments by argument identity and checks the resulting graph in exact::circuit. The numerical evaluator is the kernel's check function for both full and partial observations. The training graphs and annotations are manual supervision, not an inferred probability law. The sparse model still makes point decisions on sites. Arbitrary nested scopes, open-vocabulary constructions and calibration across unrelated rule families require broader evidence.

The extra fragment in combination-scopes.jsonl comes from the netting provision of ForecastEx ZFFCP. Its two activation flags say when a prohibition applies and when a successor becomes subject to the netting rules. Neither computes an offset. The tests move the clause between documents and change only the transition, the duration or the evidence cut. ZFFCP and all examples examined while refining the reader are regression controls. The separate authority control checks the 15 older Gemini early closures against both the [original text](https://www.cftc.gov/filings/ptc/ptc0522263989.pdf) and the [later filing](https://www.cftc.gov/filings/ptc/ptc08172617527.pdf). Replacing the old terms with the new ones is a counterfactual, not a change to historical labels.

The assembler verifies public receipt digests, offsets, cursor termination, orientations and the links from a collection to its governing series. declarations.jsonl carries [cohort, venue, parent, text URL, permitted misses, oriented legs, receipt, authority link, collection]. components.jsonl carries [cohort, market, event, yes, no, status, issuer stamp, citation, side basis, issuer ns, receipt ns]. When the second side requires a separate basis, only a cited unit-complement licenses subtraction. Historical URL snapshots are retrospective; indirect dated candidates are distinguished from issuer links. Issuer grades on individual uses of a leg stay with the withheld parent outcomes in labels.jsonl.

For each declaration, the ordinary eligible scenario fixes review, discretionary intervention and additional impossibility flags to false and permission to true. No private balances, parent outcomes, parent-side grades or parent determination times enter the scenario. The run compares each earliest sufficient award to the full numerical result and records the first branch separately from the terminal branch. Equal stamps enter together. The second clock is when the component GET bodies supporting an award had actually arrived in this archive, not when the desk could trade. Neither issuer determination nor a public GET is a keeper cash release. Instance::support_at uses a single exclusive evidence cut for mandates and constituents, retaining competing versions and correction boundaries.

The grader separately measures terminal amount, timeliness on issuer stamps, availability of the archived bodies and transfer by governing layer. It preserves the union of all amount and clock discrepancies and exits nonzero on any. The latency quantiles time the already compiled terminal projection and port binding only. Verify determinism with two fresh result paths and compare the full predictions_sha256 digests in the reports.

### Conditional obligations and economic counterexamples

From rust/, the offline measurement commands are:

    cargo test --locked --release -p reading --no-default-features --test formula
    cargo test --locked --release -p desk --test governing_graph
    cargo run --locked --release -p reading --no-default-features --example formula_replay -- reading/training/formula.jsonl "$TRACE" declared "$ARCHIVE"/*.terms

Use a new trace path for each run. Inputs are UTF-8, before worked examples; the archive preserves the original HTML, retrieval receipts and rendered spans separately. The ten retained SEC control layers and original URL/digest pairs are in tests/fixtures/formula. The versioned grammar learns token/child sequences and typed stack operations from postorder trees [byte start, exclusive end, nonterminal, operation tokens, prior children]. These alignments are supervision, not external evidence of a payout. Repeated holes consume their own arguments. Site annotations independently address the governing block, list, dates, markers, asset rows and observation scope. No ticker, issuer, accession or specific amount selects a program.

The trace is a conditional maturity diagnostic. The illustrative mode (replace declared with illustration) may specialize to a stated minimum, printed ratio or zero prior arrears; assumptions appear in each row. Never feed those specializations into a live decision. The diagnostic holds all but one coordinate fixed, checks boundaries and two interior points of each affine interval, and exits nonzero for gaps or conflicts. Delivery in kind requires a native unit and is tested through Terms::history, not graded as a dollar award. A payment date is not a keeper release. A compiled illustration is neither complete corpus closure nor a recorded settlement.

Terms::history binds per-name levels to their own bases, separates the observation and payment schedules, and takes a supplied trading-day calendar and disruption exclusions for monitoring. Its scope is the scheduled ordinary path; amended calendars, substitutions, agent determinations and authority must be established separately. Graph::audit searches for contradictory amounts, missing or spurious activation under supplied joint constraints. Graph::separate and alternatives::separate compare the whole dated vector in a common economic coordinate system. Supply identical IDs only for corresponding obligations and observations. They return a common exact-rational history replayed through exact::amount, or no witness on the given piecewise-affine domain. Nonlinear, varying-divisor and variable-rounding cells are errors if not otherwise decided. An empty domain is an error. Existence of a model conditional on assumptions does not establish the assumptions. No separation outcome changes certified support.

Dated controls include a call threshold supplied separately on every observation row, an interest-only terminal date, and a printed absolute price whose rounded value changes the delivery asset. Joint chart readings share each local definition choice across all its uses; different relative measurements carry their own numerator and denominator identities. Dates corroborate ordinal call-window conditions. Terminal examples exclude or include final income according to their own columns. The 56653C4E2 pair compares the preliminary percentage and priced native strikes over the same 108 coordinates. Coverage checks factor out identical survival predicates before comparing local alternatives, then still require the joint history to satisfy survival. Blank spacer columns are lexical layout, not economic operators. Cell addresses and table projections still refer to the unmodified document.

The desk can consume a positive text implication independently of a binary determination. The conditional graph exposes an inactive guard as absence, distinct from a zero award. governing::at additionally requires completed acquisition and filed references, retaining cut, records and source versions. The ordinal parser learns the lexical comparison and conditional frame from anchored train.jsonl and multi-train.jsonl nodes. An unsupported clause does not get a product just because its numeric metadata resembles a threshold. The resulting restrictions are inferred; no issuer authority, calibration, funding or credit follows from a parse.

Use governing::Public per physical run. Pass refresh the changed agreements and the affected source keys **returned by the corpus change**, so a new governing edge also reaches its previously independent target. The projection never scans unrelated claims. refresh_with accepts any public graph compiler on the same closure; a failure retires the preceding reading and leaves reverse links for invalidation. For conditional fixed awards on a shared scalar, ladder derives each three-cell truth profile from its expression and borrows the indexed occurrences until refresh. For the direct-document intervention run the public_effects example with an archive directory containing series.json and events.json in the API list envelopes, markets.json, and issuer PDFs with adjacent .receipt files (URL, byte count, SHA-256 and received nanoseconds). This tests declaration incidence and stale-graph retirement on the explicit direct references only.

## Execution-guided induction

`formula::synthesis` learns a conditional program from declarations and separate labeled histories. No parser fit is required. `Training::induce` takes the union of the observed dated awards as its output inventory. Use `add` with an explicit inventory when there are additional obligations. Every trial must label the **whole** output vector: absence is inactivity, a zero payment is an award, and missing labels are not trials. Keep corrections and changed authorities on their actual evidence cuts; `refine` adds an independent label, `revoke` removes a source before refitting. Models must be rebuilt on the applicable prefix before scoring a subsequent decision.

The teacher solves for grounded piecewise-affine expressions. It searches coordinate cuts, exact ties, affine envelopes and translated bases; coefficients must be expressible using the layer's numerical sites and the search language. It cannot identify an affine slope from a single point. A hypothesis is conditional on the supplied measurements and clocks, not a discovery of their legal applicability. Equal-valued sites in a unit share a candidate and retain all their citations. The compressed dictionary factors repeated operator trees; a sparse support index ranks structures and linear binding heads score argument sites. Neither rank nor number of derivations is a probability.

`rank_questions` compares whole award vectors on feasible counterexamples. Supply an economic value function for that cut. The example below measures a payout difference only, not expected trading profit. Never feed a generated history back as an answer without independent evidence. A negative search is not an issuer guarantee. `Model::chart` retains tied argument extents; `complete` checks a proposal against independently supplied obligations *before* occupying only the uncovered regions. `in_scope` checks applicable original citations and `Inquiry::consensus` requires unconditional agreement among the surviving programs before a single graph can pass to `governing::Public::refresh_with`. None of this can reduce hard solvency support.

From rust/, the paired disclosure diagnostic uses one explicitly stipulated nominal USD payment at the illustrated maturity. To exercise it:

    cargo build --release --locked -p reading --no-default-features --example induce
    python reading/training/induce.py target/release/examples/induce train.jsonl test.jsonl new-output [grammar.jsonl] [--grammar-source other.terms]

Each input row contains `layer` (relative to the invocation directory), `digest` (the layer SHA-256), and `trials`, e.g. `[{"history":{"return":"-2/5"},"amount":"1000"}]`. Use rational strings, null for inactive and an empty array for an ungraded disclosure. Keep the answer table outside the declaration layer. The reader receives layer references and input histories. The optional grammar uses the conditional minimum, indicative ratio and no-arrears illustration assumptions of formula_replay.

This paired diagnostic is retrospective. Before opening test inputs, the wrapper writes `binding.json` with the run time and hashes of the reader, training file, fitted student and optional grammar copy. For composition it checks every teaching span against the retained disclosure and compares source receipts and the run binding with the earliest evaluation request. Supply the archive siblings `.receipt`, `.html`, `.layer`, `.terms` and `.grade` for each split disclosure. Unsplit `.layer` inputs may be ungraded. Repeat `--grammar-source` for each additional teaching disclosure outside the two input sets.

Student and evaluation disclosures must be disjoint. The report records any grammar overlap, including ungraded filings, by source bytes, layer, URL or SEC accession. A prospective claim requires independent evidence binding the complete reader and all supervision before the first evaluation request. Report student and composition separately. Each graded table contributes once to `whole`, `wrong`, `tied` or `no_candidate`. Keep `without_labels` alongside that denominator. Split by filing organization and construction as well as document.
