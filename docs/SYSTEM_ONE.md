# System One: the intended realization

This document states what System One is in SemArb, what it is for, and how it is realized, at the
full extent its purpose reaches. It details the reader of [NORTH_STAR_AND_REALITY.md](NORTH_STAR_AND_REALITY.md)
§2 and aligns with locked [ACCEPTANCE.md](ACCEPTANCE.md) Track D. It carries s1-lab's mathematical
results into SemArb's own canonical representation, and it holds Owen's rulings of 9 December 2026.
Live status lives in the north star ledger (§3 and §6), and mutable engineering vehicles live in
[ROADMAP.md](ROADMAP.md) — never as permanent constraints here.

## 1. What it is for

Markets price claims by their surface and pay them by their governing text and authority. A claim's
surface is what a trader sees: its title, its ticker, the question as posed ("CPI above 3.7%",
"BTC up in 15 minutes", "Fed cuts in December"). Its payout is what its governing corpus fixes:
rulebooks, contract terms, settlement sources and methodologies, statutes, regulatory or judicial
filings, corporate-action notices, deadlines and fallbacks, review powers, void and dispute rules,
rounding, time zones, and ordered revisions.

So two claims with one surface can pay differently in the worlds their governing authorities treat
differently. Two claims with different surfaces can pay identically, or one can imply the other, or
several can together partition the world. Surface pricing violates every one of these relations
wherever nobody has read every text. System One reads every text. That is the idea SemArb came
from, out of s1-lab, and it is System One's main use: **semantic arbitrage**, trading the
difference between what meaning implies and what markets charge.

The relations it serves are open-ended. Each form named here is one point of the set, never its
boundary:

- **Divergence between claims that look equal, with the worlds where they part named.**
  - Kalshi's CPI contract falls back to a 13/12 formula where ForecastEx's goes to review and pays
    fractions, as ForecastEx did for October 2025 ($0.09 Yes and $0.91 No on the 3.1 strike).
  - Two venues' 15-minute crypto contracts may average BRTI over windows a second apart.
  - Preliminary against revised data; official close against settlement price; an AP call against
    certification; one weather station against an area; overtime counted or not; a postponement
    voiding a contract or rolling it; differing barrier/exercise/assignment or corporate-action
    conventions across options, futures, perpetuals, and structured notes.
- **Equivalence hidden behind different surfaces**, across venues and asset classes: an event
  contract against an options vertical, a bracket set against a multi-outcome market, one venue's
  question against another's worded differently.
- **Implication**, so that a price inversion is a certified trade.
- **Partitions** assembled across venues, so that a sum below a dollar is certified, and a set that
  only looks exhaustive is refused. Of the 148 Kalshi baskets that showed $29,969 of apparent edge on
  5 December, 143 admit every leg paying $0 by their own terms.
- **Void, dispute and undefined outcomes**, priced as the completion sets they are. A void that
  pays $0.50 is not a "no".
- **Timing**: when each claim's cash is owed (and any intermediate cash flows, funding, or margin
  triggers), which sets capital recovery and with it the compound growth rate.
- **Text as events (tick-zero speed).** Every amendment, clarification, methodology change, ruling,
  and new listing changes some claim's payout. Incremental clause updates compile, reprice, and
  enter live decision scopes in **microseconds to sub-millisecond** (and full novel multi-clause
  listings in **low single-digit milliseconds at p99.9**) from wire receipt, with zero head-of-line
  blocking of hot-path execution.
- **Flow**: any requested combination or RFQ priced immediately by the joint meaning of its legs.

**Full extent.** The scope is:
- **Reading & unification universe:** every claim in the unrestricted observable global universe
  (for semantic unification and cross-venue price discovery) feeding **every legally executable
  claim**: prediction and event contracts, options, futures, perpetuals, structured, credit, rates,
  and over-the-counter claims, on every venue and in every asset class, as each appears;
- **Artifact universe:** every governing and transitively referenced authority — structured or
  unstructured — in every language and every published medium (text, PDF, tables, scanned/visual,
  HTML/web with immutable timestamped capture, structured data, audio/video);
- every primary source that settles or bears on a claim;
- every moment, at tick zero.

A venue, a category, a pair of contracts, or an example is one instance of the mechanism. The
mechanism is what is built.

## 2. System One's part, and what it produces

System One is the component that reads governing and authoritative artifacts. It compiles and
decomposes every artifact to its least transitive dependency closure by pull and push, and gives
permutation-invariant typed probabilistic judgments with the verbatim passages behind them.

Its product is one object, **the joint settlement relation over a shared world**:
- **per claim**: cash as a function of the world, graded and set-valued wherever the text is. It
  uses three-valued / graded completion sets, so "undefined", "review/discretion", and "void" are
  kept strictly apart from "no";
- **across claims**: one world, whose coordinates are unified across every claim, venue, observable
  feed, and primary source;
- **weights**: credal weights, sets of probability laws, only where the governing corpus itself
  leaves the answer open (plus empirically calibrated wall-failure mass in $K$).

This is the north star's Layer 2 seam: the cash completions $\mathcal C: \Omega \rightrightarrows \mathbb R^n$
with the admissible laws $(\Gamma, K)$. It is also the object s1-lab's semantic-arbitrage proofs
start from, "a supplied settlement relation".

It feeds two consumers:
- **the latent state**, as one of its feeds. Reading, prediction, reasoning, discovery, and value
  happen there, in the desk's own causally isolated representation of every claim, source, and
  relation;
- **the exact core**, which reads each claim's cash completion in `exact::payout`'s general form
  and certifies. That form is: settlement bases in order of precedence, conditions on world facts,
  arbitrary payoff expressions over the settled quantity (and path/intermediate states where
  applicable), and exact cash-timing schedules.

**Deterministic venue mechanics are declarative data evaluated by verified code.** Fees, margin
schedules, order protocols, schemas, and structured fields a venue states exactly enter as
versioned, content-addressed declarative data evaluated by one general formally verified kernel
(checked against every real fill and reply, never scattered across hardcoded venue branches).
System One reads meaning: wherever governing text or unstructured authority determines what a claim
pays, and wherever meanings across authorities must be compared.

## 3. How it compiles: zero text generation, deterministic single-pass speed

1. **The corpus, closed transitively both ways.** A claim's corpus is its declaration, rulebook,
   and terms, plus every definition, source methodology, statute, regulatory/judicial filing,
   amendment, and clarification they transitively reference to arbitrary depth. Pulling follows
   references immediately upon declaration or publication to the least dependency closure (zero
   permanent unfetched or unread states, zero polling staleness). Pushing carries a changed or
   withdrawn source to exactly the readings that depend on it, with exact $O(|\Delta D|)$ output
   deltas and strict arrival-order invariance. Content-addressed archived artifacts (with immutable
   timestamped captures for mutable external URLs) are the only inputs.
2. **Spans & lossless hierarchical routing.** Owned, hardware-accelerated native zero-decode models
   mark all payoff-relevant spans and relations in each artifact — entities, quantities,
   comparators, units, dates, durations, periods, conditions, parties, aggregates, quantifiers,
   defined terms, references, headings, tables, and lists — without arbitrary fixed label caps.
   Their manifests union upward without loss into a semantic hierarchy routing multi-million-token
   corpora in logarithmic time (**microsecond-scale p99.9 index traversal**), with zero
   context-window refusal or silent truncation.
3. **Zero-decode canonical partitions (architecturally order-invariant).** The rule structure and
   its governing sources determine which judgments the compiler needs. It follows cited definitions
   and sources, resolves what they establish, and composes the operations whose inputs are
   determined. Each unresolved dependency supplies a question from the cited verbatim spans, their
   bindings, and the condition that makes it relevant. A native local decision model answers these
   typed questions in **one zero-decode forward pass** (zero autoregressive text generation, zero
   batch-waiting delays, zero retry loops). A new contract binds the parameters its own text and
   governing layers supply to the same mechanism.
   - **Its options are the canonical partition of what can be the case:** disjoint (each option
     carries the clause that keeps it apart from the others), together exhaustive, and stated
     positively. Attributes that constrain one another are one choice over their consistent joint
     states; attributes that are orthogonal are separate questions (`EffectMECE`, avoiding the
     sum-versus-product obstruction).
   - **Its state gives the verbatim passages, bindings, and conditions** needed by that dependency
     at the usable cut. The compiler pulls every governing layer that bears on it.
   - **Exact architectural permutation invariance/equivariance:** Option and clause scoring is
     architecturally invariant/equivariant to presentation order in a **single forward pass**,
     guaranteeing order-independent readings without combinatorial $k!$ evaluation blowup.
   - **The whole distribution is kept.** Collapse to one option is strictly penalized by every
     proper score (`EffectMECE`), so calibrated probability distributions (including trained
     abstention where text is genuinely open) flow forward intact.

   The compiler derives relations of **arbitrary arity** wherever the compiled world and rules
   settle them. An open question about the joint support of $k$ contingent predicates uses the
   canonical partition over non-empty subsets of their $2^k$ joint truth cells (for $k=2$, the
   7-way partition of subsets of `{both, A alone, B alone, neither}`). Predicates can occur
   anywhere in the rules, including inside a condition or an aggregate. Coupled alternatives retain
   one joint law and stay coupled through every downstream use.
4. **Compositional clause structure.** A native single-pass compositional structure head over the
   encoder's span representations compiles every clause — across every existing and newly appearing
   contract form — into its exact operator graph (comparators, arithmetic, calendar operations,
   aggregates, quantifiers, path/barrier operators, fallback/override/review/void branches) in
   **microseconds to sub-millisecond per clause at p99.9**, with zero hand-written venue or phrase
   matching tables.
5. **The provenance-stratified credal hypergraph.** Its vertices are coordinate equivalence classes
   strictly over verbatim spans (zero invented symbols). Its edges are typed assertions, each
   carrying:
   - its provenance stratum (strict upward-only non-interference): factual record, corpus
     declaration, definitional equality, normative consequence, or query hypothesis;
   - idempotent factual accumulation strictly separated from normative rule conflicts and overrides;
   - its operator, from one small composable signature;
   - its calibrated credal weight.

   Competing readings coexist intact without convexifying them away. They collapse without loss
   wherever they agree on every admissible world. Where they disagree, the exact core decides, or
   returns the separating world as a witness.
6. **Incremental.** New, amended, or withdrawn text adds or retracts only its own edges in
   $O(|\Delta D|)$ time, updating strictly the affected readings and decision scopes in
   microseconds to sub-millisecond per clause.

*(Historical prototype baseline note — not a speed or hardware ceiling: early unoptimized s1-lab
CPU laptop benchmarks measured ~80 ms/chunk for GLiNER2.5, 0.33 ms/clause at 91.3% out-of-domain
role accuracy for the initial clause head, and lossless routing over a 1.35M-token archive where a
1M-token frontier reader refused the corpus. Production SemArb compiles native accelerated local
models strictly to the microsecond/sub-ms p99.9 floors locked in `ACCEPTANCE.md`.)*

## 4. How the desk turns it into trades

- **Discovery (total and lossless).** Coordinate unification puts every claim reading one
  underlying fact into one class: every claim on BLS series CUUR0000SA0 for one month, every claim
  on BRTI's average over one window, every claim on one authority's call of one race. The latent
  space's geometry then finds relations of any arity and across domains, including ones no
  coordinate names. Discovery is **total and lossless** across all economically material structural
  ($\Gamma$) and statistical/credal ($K$) couplings, with zero arbitrary pruning or component-size
  caps.
- **Walls and mass.** A joint reading identifies which joint world cells are empty. An empty cell
  is a wall, imposing an exact linear restriction on prices (e.g., for $k=2$: both-true empty gives
  $P(A) + P(B) \le 1$; A-alone empty gives $P(A) \le P(B)$; B-alone empty gives $P(B) \le P(A)$;
  neither empty gives $P(A) + P(B) \ge 1$; generalizing directly to arbitrary arity). Prices that
  cross a wall established and enforced by the venue itself belong to $\Gamma$ (certified
  arbitrage). A wall resting on an inferred reading enters **$K$** as a calibrated credal
  restriction (never silently promoted into $\Gamma$): a trade across it is a risk-budgeted edge
  whose losing world is the wall's failure, priced at that reader version's empirically measured
  soundness for that wall kind (refutations of committed walls against the price-implied mass of
  forbidden cells). Thin mass misread as a hard wall is the error that costs money (in
  scenario-ledger it accounted for 28 of bison-1's 31 false bounds on its coordinator's reading).
  System One publishes calibrated distributions whole; whether a wall is acted on is the exact
  core's funding and joint-growth decision. Mass inside open cells (dependence within Fréchet
  bounds) is learned by $Z^*$ and measured continuously on settled outcomes and price paths.
- **100% coverage.** Discovery compiles and queries **100% of active, scheduled, closed, and
  reachable settled contracts** across every venue and asset class — never a sample. Any open
  dependency that can change a funded decision immediately triggers exact-core VoI inquiry.
- **Relations, priced.** Within a coupled scope, compiled payouts establish exact relations:
  identical everywhere; identical except in named worlds; implication; partition; affine; or
  nonlinear/path-dependent. The exact core prices each one:
  - certified surplus, where the minimum global and path-wise payout over every admissible world in
    $\Gamma$, less exact executable book and fee/financing cost, is positive;
  - a risk-budgeted edge, where diverging worlds carry calibrated weights in $K$ and reading
    failure is itself priced explicitly as a losing world;
  - a refusal, where an apparent arbitrage's own governing terms admit a losing world.

  Identical claims share every restriction on the common pricing law, tightening each band;
  positive depth at a crossed bid and ask across identical claims is a certified round trip.
- **Hedging.** s1-lab's U1 results give the robust hedge: one fill plan at the dual value works
  under every admissible pricing law.
- **Inquiry.** Where an open reading would change a decision, funded Value of Information chooses
  the next read: another passage, a transitively referenced source, or a venue inquiry. Greedy
  inquiry is provably within a logarithmic factor of the optimal adaptive policy (s1-lab), and
  every funded inquiry competes in the same continuation-value currency as trades.
- **Tick-zero speed on text.** Incremental repricing on amendments, clarifications, rulings, and
  new listings in microseconds to low single-digit milliseconds of wire arrival is the semantic form
  of being first to every move.
- **Funding and growth** run through the exact core, which funds every policy through every
  execution prefix and intermediate margin state in every admissible continuation.

### Separating a graded rank product without a table of outcomes

An ordered statistic and a count of binary successes are different operators. For example, the
[COMBOFLEX payout criterion](https://assets.kalshi.com/contract_terms/COMBOFLEX.pdf) retains the
largest $k=n-m$ selected-side settlement values, multiplies them **without intermediate rounding**,
then rounds down to a quantum $\delta=1/10000$. The other side receives the balance. With three
components, one allowed miss and each selected side settling at $0.70$, the nominal product is
$0.49$. The binary subhedge $1-\sum_i(1-y_i)/2$ pays $0.55$. The latter is invalid on this support.

**Scope.** The following is a mathematical separation result for the nominal expression on the
full box $y\in[0,1]^n$, with $1\le k\le n$. It needs no statistical independence. A smaller support
can improve the bounds. Neither the box nor a nominal-only reading discharges exceptional branches,
correction windows, prohibitions, actual funding or release times. For instance,
[FOOTBALLSTATS](https://assets.kalshi.com/contract_terms/FOOTBALLSTATS.pdf) allows an exchange
Fair Price different from the product on nonbinary components; the product is a fallback.
[MENTIONCOMBO](https://assets.kalshi.com/contract_terms/MENTIONCOMBO.pdf) has the same heading
in the retrieved text but specifies a product rounded down to a cent. The applicability of each
version must come from its own evidence at the decision cut.

Write $f(y)$ for the product of the $k$ largest entries. For nonnegative slopes $w$ sorted in
nonincreasing order, put $W_r=\sum_{i\le r} w_i$ and $S_r=W_n-W_r$. Rearrangement allows $y$ to
be sorted in the same order when minimizing $f-w\cdot y$. For a fixed slope the greatest feasible
intercept of an affine minorant is

$$b(w)=\min_{0\le r<k}\min_{0\le t\le1}\{t^{k-r}-W_r-t S_r\}.$$

Indeed, fix $t=y_k$, raise the tail to $t$, and minimize the resulting multi-affine expression
on $[t,1]^{k-1}$. A minimum is attained at a vertex. Sorting that vertex gives $r$ ones followed
by $t$. This also covers ties and zero values.

**One-shot floor.** For $f_\delta=\delta\lfloor f/\delta\rfloor$, $\delta=1/M$, $M$ a positive
integer, the sharp intercept is

$$b_\delta(w)=\min_{0\le r<k,\ 0\le j<M}
 \{j\delta-W_r-S_r((j+1)\delta)^{1/(k-r)}\}.$$

Within bin $j$, maximize $w\cdot y$ as $f$ approaches $u=(j+1)\delta$ from below. Monotonicity
and continuity let us take the supremum on $f=u$ (raise components toward one to reach it;
scale down to approach from below). On that boundary define $z_i=-\log y_i$ for the top $k$.
Then $0\le z_1\le\cdots\le z_k$ and $\sum z_i=-\log u$. Put the remaining entries at $y_k$.
The objective is convex in $z$. Writing it in nonnegative successive differences of $z$ leaves
one weighted sum constraint, a simplex: at a vertex the first $r$ coordinates vanish and all
remaining coordinates agree. Thus $w\cdot y=W_r+S_r u^{1/(k-r)}$ at the maximizing vertex.
For $u=1$ the simplex is a single point. The isolated bin $f=1$ cannot lower the intercept.
The infimum need not be attained; treating the right edge of a bin as a paid value loses one tick.

With $h=k-r>1$, convexity in $u$ reduces the search to the two grid points bracketing
$(S_r/h)^{h/(h-1)}$ clipped to $[\delta,1]$; for $h=1$ check the endpoints. Compare
$h^h u^{h-1}$ with $S_r^h$ to locate the bracket. For a proposed rational intercept $b$, test
$A=j\delta-W_r-b\ge0$ and $A^h\ge S_r^h(j+1)\delta$ at those points. No floating-point roots
are needed. This takes a sort and $O(k\log M)$ integer-power comparisons, not constant bit cost.
Taking the supremum over slopes gives the closed convex envelope: a negative slope can be
replaced by zero since minimizing the residual sets that component to zero by monotonicity.

For $n=3,k=2,w_i=7/15$, the unrounded intercept is $-0.49$, and the rounded intercept is
$-0.4901$ (the bin immediately below $0.49$). At three $0.70$ inputs this yields $0.4899$,
whereas the top-two sum minus one gives $0.40$. A nominal upper bound is obtained separately:
for nonnegative $w$, the least intercept of a majorant for either product is the maximum of zero
and one minus the sum of the $k$ smallest weights. The unrounded product is the maximum of the
$k$-subset products; each minus a linear form attains a maximum at a box vertex. Flooring cannot
raise the maximum and preserves every vertex.

## 5. How it learns

The reader's weights are the desk's own. They initialize from the strongest ownable decision models
and span/structure encoders available at any moment (currently `bison-1`, `groundhog-1`, and
`GLiNER2.5` as initial bootstraps — never permanent ceilings) and train continuously on what each
reading turned out to be worth:
- Every settlement, ruling, and exact-core `Refuted(ω*)` counterexample that confirms or refutes a
  reading is direct supervision.
- Behavioral value equivalence is the target: two readings coincide exactly when every funded
  decision sees the same economics.
- Every stronger ownable lineage that appears becomes the next starting point.

That is why the reader runs **natively and locally on owned hardware-accelerated weights**: owned
weights compound with every decision, eliminate third-party API latency and outage risk, and obey
microsecond-to-sub-millisecond hot-path envelopes.

## 6. Invariants

- **Prefill distributions and three-valued/graded completions.** Uncertainty stays as calibrated
  weights over canonical partitions, and void/undefined/review/graded completions stay strictly
  separated from "no".
- **Deterministic derived state.** System One's output is a strictly deterministic function of the
  content-addressed archived corpus and the reader's version (weights' digests, code). It is
  recomputable at will; any repeat divergence fails verification.
- **Declarative mechanics in verified code.** Venue fees, margin schedules, protocols, and
  structured schemas execute as declarative data inside formally verified Rust.
- **100%-universe validation (zero sampling).** Every reader version is validated across **100% of
  reachable active, scheduled, closed, and settled contracts** spanning every connected venue and
  asset class — never a random sample. It must reproduce **100% of deterministically governed
  recorded settlements**; every single discrepancy is audited explicitly as either a verified
  world-discretion/erroneous-settlement event (admitted in the review/discretion completion) or a
  blocking compiler defect that prevents promotion to live valuation.
- **Zero pipeline-ignorance states.** Any reading depending on an unfetched or unread reference
  triggers immediate acquisition so only genuine world openness remains as credal weight.
- **Single canonical realization.** One reader, one credal hypergraph, one law per fact. `Z*` and
  the decision engine read the graph's cells directly.
- **Proof where it carries weight.** s1-lab's Lean covers the canonical realization meta-law,
  observable-algebra and effect results (Gaps 1–4), the credal hypergraph (Gap 5,
  `S1/CredalEGraph.lean`), and semantic-arbitrage results U1–U3, while SemArb's Lean 4 proofs cover
  100% of the pure exact kernel and lowering invariants. Natural-language correspondence across any
  governing document in any language or medium is verified empirically across 100% of reachable
  settlement histories, as s1-lab's own proofs require.

## 7. Realization

- **Native hardware-accelerated local models:** Span/structure extraction, compositional clause
  compilation, and permutation-equivariant zero-decode partition scoring run deterministically as
  owned native local models on hardware-accelerated compute (never bottlenecked on unoptimized CPU
  stubs or third-party HTTP APIs in live execution). Each port is verified against its reference
  weights, trained natively on SemArb's full multi-venue corpus, and continuously distilled/co-trained
  on live outcomes.
- **Bootstrap/teacher scaffold only:** Any remote endpoint (e.g., Baseten `groundhog-1`/`bison-1`)
  serves strictly as an optional offline teacher, calibration check, or temporary bootstrap scaffold
  — never as a permanent live hot-path dependency or latency excuse.
- **Ownership:** One lead carries each vertical slice across System One, `Z*`, the exact core,
  archives, and custody so every mechanism integrates end to end.
- **s1-lab provenance:** s1-lab is where the mathematical foundations were proved and first measured.
  SemArb owns and builds 100% native code and trained weights (Owen, 9 December). s1-lab documents
  remain mathematical references: `formal/lean/SEMANTIC_ARBITRAGE.md`,
  `formal/lean/GAP1_CANONICAL_JUDGMENT.md`, `formal/lean/S1/CredalEGraph.lean`, and s1-lab agy
  session replies 206, 220, 232, and 233.
