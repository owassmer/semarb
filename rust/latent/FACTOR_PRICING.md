# Continuous factors and observed execution

`latent::factor` is a statistical observation model. It does not change hard support, establish a governing branch, set a fee, certify a portfolio or grant order authority. A numerical price here is a forecast in units of the nominal binary YES claim. A later market print is a price observation, not evidence that a particular request or a desk quote executed.

## What is estimated

`LatentState::price_request(view, origin, rfq_id, integration)` reads an open request at the same exclusive cut as the state. Each selected market joins the full book by registry and market identity. The selected side is applied **after** fitting the YES marginal. A leg already fixed on the wire uses that grade, not a fresh midpoint. Absent and explicit zero permitted misses differ. Missing sides, duplicated markets, nonbinary fixed grades, disputed evidence, absent or stale books and missing bound drivers do not receive an invented point price. The binary hypothesis is not the governing settlement law on graded, void or discretionary branches.

Each observed market has a running history of signed changes of its midpoint in aligned receipt-time buckets. Let d be the vector of those changes on completed buckets and w the spread. Its loading vector starts at d / sqrt(w² + ||d||²). An explicitly bound set of r upstream streams contributes signed, unit-norm change vectors divided by sqrt(r); the current bucket is a momentum feature. Bindings name the publisher, quantity and stream, not a ticker heuristic. These are exposure hypotheses, not settlement-source assertions. A common factor is an independent continuous shock for a shared innovation coordinate, not an assumption that legs with the same event title are identical.

The public next-midpoint learner estimates p from the observed midpoint as a log-odds offset plus a fitted residual. For independent standard normals Z and independent idiosyncratic noise εᵢ, the modeled YES event is

    (εᵢ + βᵢ · Z) / sqrt(1 + ||βᵢ||²) ≤ Φ⁻¹(pᵢ).

Thus the population marginal is pᵢ and two legs have latent covariance proportional to βᵢ · βⱼ. Given Z, private shocks integrate out analytically. At each antithetic Gaussian draw compute the probability of at most m missed selections from the first m+1 coefficients of ∏ᵢ (hitᵢ + (1-hitᵢ) z). This costs O(number of loadings + n(m+1)) per draw, not 2ⁿ rows. Shared shocks induce dependence; residual independence given those shocks remains testable, **not** an identity for all portfolios. The numerical standard error describes the integration, not forecast uncertainty or coverage. `log_probability` retains a finite rare-event score even if exponentiation underflows. No numerical forecast narrows Γ.

## Targets, cuts and controls

At each two-sided unit book, train against the next distinct midpoint, whether a public trade arrives before that move, the conditional price of the first such print, and the next midpoint after it. Size changes do not create fresh no-trade labels. A lost book, replacement snapshot or excessive gap breaks the exposure. Forecast errors are measured using the prediction before its label; an online AdaGrad step evaluates the gradient on the stored input, never on the future book.

The replay command separately predicts the next **observed same-parent market price**. Start at most one outstanding trial per scoped parent, deduplicate request and trade identities and retain the original leg list and book cuts. The first print inside the simulated observation delay censors the trial rather than allowing selection of a later price. A timeout means no matching observed print in the specified horizon; it is not an unfilled desk order. Recency and price alignment use recorded observation clocks, not actual wire latency of a submitted quote. Check exchange event times independently before making claims about chronology.

`WorkingOrders` uses the intervention stream only. A working order needs a known zero cumulative fill at observation, followed by a consistent terminal count. Counts already partly filled at first sight, amendments, missing counts, unpaired terminal receipts and conflicting quantities are not negative examples. Two conditional heads model any fill, then completion given some execution. A partial cancellation is positive for the first and negative for the second. Account identifiers only join receipts. Cash and authorization are not features. The adaptive binary reference uses a Jeffreys half-count in each class and discounts accumulated observations by 0.95 per label.

## Fixing surfaces and interventions

A contract price is not a prerequisite for a measurement forecast. `factor::surface::Series` projects a strict time prefix onto a positive-weight observation schedule. In the continuous driftless model each future increment contributes to every later sample, so its variance is multiplied by the square of the remaining normalized weight. Samples already reached use only levels observed by that sample. A single projected scalar feeds all the regions defined on it. Sweeping their ordered boundaries yields the whole distribution of the number of missed selections under that law. Two disjoint intervals on one measurement cannot both win just because each one separately has nonzero probability.

`Filter::price_from_sources` binds actual RFQ legs to these fixings. The key is publisher, quantity, stream and sampling schedule, not a contract name. Signed changes in completed receipt buckets supply cross-fixing shocks. The unit residual noise belongs to a fixing, not a leg. The model integrates over that residual by the interval sweep, convolves the conditional miss counts, and averages over antithetic common shocks. Its uncoupled control removes cross-fixing dependence only. Neither this calculation nor an apparent zero in a numerical tail is a certificate about the venue's rounding, fallback, or discretionary payments. Receipt-time observations can differ from the native fixing path. A historical plan compiled from later issuer records is a retrospective comparison conditional on that reconstruction, not a live information cut.

`ResponseModel` estimates the joint law of terminal order status and a public grade. Order termination updates the unmarked base, not the payout head. A delayed public grade updates only the corresponding conditional residual at the stored inputs. The independent comparator uses exactly the same base and public grade law. Both are coarse statistical reads, not a path model sufficient to fund an action.

`desk::settlement::response::issued` instead lifts each surviving public vertex by an explicitly precommitted conditional measure over **whole** execution paths. Empty leg sequences are explicit no-fills; the empty basket is the hold action. Reweighting the paths cannot change the settlement marginal. Survival of a settlement test is not evidence for a transferred execution kernel. The archived two-unit analog includes only orders in the terminal-order fixture: the canceled-order history is truncated, and a fill can have no corresponding order there. It must not be treated as the population of submissions or as measured acceptance of a proposed quote. Censored horizons are not funding release times.

## Reproduce (read-only)

From the checkout, build `cargo build --manifest-path rust/Cargo.toml --release --locked -p desk --bin zstar`. With that binary on PATH:

```text
zstar factors TAPE .agents/tools/zs_factor_1912.json NEW_DIRECTORY
python3 .agents/tools/zs_order_history.py NEW_ORDER_ARCHIVE.json
zstar executions NEW_ORDER_ARCHIVE.json
python3 .agents/tools/zs_check_response.py /path/to/zstar NEW_ORDER_ARCHIVE.json
```

The sample plan specifies a research population, time and integration resolution, not limits on leg count or a list of supported assets. `TAPE` for that plan is the sealed `ashburn_20261211T1912Z_sealed` recording, read in place. The directory contains the input plan, forecast/print pairs and final report with all rejected and overlapping requests, aggregate errors and fitted parameter/optimizer bits. A run without a completed report is not a result. The sample is a historical channel projection, not the complete economic tape. The archival order study reconstructs the ordering of action and terminal observations from keeper timestamps, predicting all tied creations before revealing terminal labels. It reports orphan fills separately and refuses disagreement with matched fill totals. Neither study is a live or causal policy experiment.

Each study exports the fitted heads as ordered integer bit patterns in `weights_and_adagrad_bits`. Keep these as 64-bit integers. `Filter::warm`, `Execution::warm` and `LatentState::warm` load a past prior including the adaptive optimizer. Bind the artifact, window, source associations and its first eligible sequence independently. Different tapes do not share a sequence axis. A warm start imports no book, pending exposure, active order or score history; exact restart inside a run requires replay.

The 3 December keeper control and the bounded Ashburn source-only replay use different inputs. From a checkout with `zstar` on PATH:

```text
python3 .agents/tools/zs_intervention_sources.py sources 2026-12-03
python3 .agents/tools/zs_intervention_panel.py sources 2026-12-03 panel.json
zstar intervention panel.json > orders-scored.json
python3 .agents/tools/zs_intervention_check.py panel.json orders-scored.json
python3 .agents/tools/zs_fixing_bindings.py .agents/tools/zs_factor_1912.json anchors
zstar factors TAPE anchors/plan.json source-run
python3 .agents/tools/zs_surface_labels.py prepare source-run cohort
python3 .agents/tools/zs_surface_labels.py fetch cohort/names.json labels
python3 .agents/tools/zs_surface_labels.py score cohort labels
```

The source checker uses the sum of all pairwise sample covariances, rather than the Rust suffix-weight formula. The order panel uses the exchange creation timestamp minus a one-second embargo on **completed** underlying bars. It does not have the historical wire receipt of every bar or decision. The signed terminal allocation to a fill includes its claim value at finality and the posted principal and fee. The sum over fills must match the keeper cash postings including netting; attributing it to subsets does **not** show that one could have traded only those subsets. Settlement timestamps are not proof of reusable capital. The source-only run writes `source.jsonl` alongside the original book forecasts. Score the first source price per parent and separately the first simultaneous price from both methods. A thousand combinations on two common fixings are not a thousand independent observations.

The issuer and replay read one immutable policy in `responses`. Its baskets specify ordered legs, quantities, side, limit, time in force, and conditional paths. A marketable limit uses opposite depth through arrival; a passive GTC needs its own `rest_until_ns` strictly between the declared arrival and cash horizons for public execution evidence. Its evidence is unique opposing regular volume strictly through the price after arrival, not a touch or a fill. Both require separate precommitted transfer assumptions. An unregistered historical hypothesis cannot authorize execution. `zs_response_design.py` only fits conditional paths for explicitly marked `outcomes="recorded"` on an eligible single order, preserving historical maker/taker roles. It does not choose orders or estimate intervention probabilities. A complete plan goes directly to the issuer. `zs_observe.py` collects public records, `zs_public_prefix.py` snapshots the prefix, and `zs_observe_verify.py` checks publication generations. `zs_forward_surface.py` runs independently of derivative-book success; `zs_surface_audit.py` checks it from the raw receipts. Keep the original plans, deadlines and failed roles; never replay a missed issue as a new forecast.

For independent controls, run `python3 .agents/tools/zs_factor_ablation.py NEW_DIRECTORY 2177857` (the second argument is the end of the exploratory prefix). Build the offline observer `.agents/tools/zs_factor_clocks.rs` against the release `tape` and `serde_json` libraries, then run `python3 .agents/tools/zs_verify_factor_clocks.py PATH_TO_OBSERVER TAPE NEW_DIRECTORY`. This checks raw SBE event, send and receipt times, transaction identities and values. The replay delay is a filter on **receipt** time, not proof of an exchange-time lead or a measured fill latency.
