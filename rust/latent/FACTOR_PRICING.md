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

For independent controls, run `python3 .agents/tools/zs_factor_ablation.py NEW_DIRECTORY 2177857` (the second argument is the end of the exploratory prefix). Build the offline observer `.agents/tools/zs_factor_clocks.rs` against the release `tape` and `serde_json` libraries, then run `python3 .agents/tools/zs_verify_factor_clocks.py PATH_TO_OBSERVER TAPE NEW_DIRECTORY`. This checks raw SBE event, send and receipt times, transaction identities and values. The replay delay is a filter on **receipt** time, not proof of an exchange-time lead or a measured fill latency.
