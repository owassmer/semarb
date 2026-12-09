# System One: the intended realization

This document states what System One is in SemArb, what it is for, and how it is realized, at the
full extent its purpose reaches. It details the reader of [NORTH_STAR_AND_REALITY.md](NORTH_STAR_AND_REALITY.md)
§2. It carries s1-lab's results into SemArb's own representation, and it holds Owen's rulings of
9 December 2026. Status lives in the ledger (§3 and §6 of the north star) and in the team's
orchestration record, not here.

## 1. What it is for

Markets price claims by their surface and pay them by their text. A claim's surface is what a
trader sees: its title, its ticker, the question as posed ("CPI above 3.7%", "BTC up in 15
minutes", "Fed cuts in December"). Its payout is what its governing text fixes: the rulebook, the
contract terms, the settlement source and its methodology, deadlines and fallbacks, review powers,
void and dispute rules, rounding, time zones, revisions.

So two claims with one surface can pay differently in the worlds their texts treat differently.
Two claims with different surfaces can pay identically, or one can imply the other, or several can
together partition the world. Surface pricing violates every one of these relations wherever nobody
has read every text. System One reads every text. That is the idea SemArb came from, out of
s1-lab, and it is System One's main use: **semantic arbitrage**, trading the difference between
what meaning implies and what markets charge.

The relations it serves are open-ended. Each form named here is one point of the set, never its
boundary:

- **Divergence between claims that look equal, with the worlds where they part named.**
  - Kalshi's CPI contract falls back to a 13/12 formula where ForecastEx's goes to review and pays
    fractions, as ForecastEx did for October 2025 ($0.09 Yes and $0.91 No on the 3.1 strike).
  - Two venues' 15-minute crypto contracts may average BRTI over windows a second apart.
  - Preliminary against revised data; official close against settlement price; an AP call against
    certification; one weather station against an area; overtime counted or not; a postponement
    voiding a contract or rolling it.
- **Equivalence hidden behind different surfaces**, across venues and asset classes: an event
  contract against an options vertical, a bracket set against a multi-outcome market, one venue's
  question against another's worded differently.
- **Implication**, so that a price inversion is a certified trade.
- **Partitions** assembled across venues, so that a sum below a dollar is certified, and a set that
  only looks exhaustive is refused. Of the 148 Kalshi baskets that showed $29,969 of apparent edge on
  5 December, 143 admit every leg paying $0 by their own terms.
- **Void, dispute and undefined outcomes**, priced as the completion sets they are. A void that
  pays $0.50 is not a "no".
- **Timing**: when each claim's cash is owed, which sets capital recovery and with it the growth
  rate.
- **Text as events.** Every amendment, clarification, methodology change, ruling and new listing
  changes some claim's payout. The desk reprices within milliseconds of the text arriving, and
  prices a new listing in its first minute.
- **Flow**: a requested combination priced by the joint meaning of its legs.

**No narrowing.** The extent is:
- every legally reachable claim: prediction and event contracts, options, futures, perpetuals,
  structured and over-the-counter claims, on every venue and in every asset class, as each appears;
- every governing and authoritative text, in every language and medium;
- every source that settles a claim;
- every moment.

A venue, a category, a pair of contracts or an example is one instance of the mechanism. The
mechanism is what is built.

## 2. System One's part, and what it produces

System One is the component that reads governing text. It compiles and decomposes the text,
closing over its sources by pull and push, and gives typed probabilistic judgments with the
passages behind them.

Its product is one object, **the joint settlement relation over a shared world**:
- **per claim**: cash as a function of the world, graded and set-valued wherever the text is. It
  uses three-valued completion sets, so "undefined" is kept apart from "no" and a void stays a void;
- **across claims**: one world, whose coordinates are unified across every claim, venue and source;
- **weights**: credal weights, sets of probability laws, only where the text itself leaves the
  answer open.

This is the north star's Layer 2 seam: the cash completions C: Ω ⇒ ℝⁿ with the admissible laws
(Γ, K). It is also the object s1-lab's semantic-arbitrage proofs start from, "a supplied settlement
relation".

It feeds two consumers:
- **the latent state**, as one of its feeds. Reading, prediction, reasoning, discovery and value
  happen there, in the desk's own representation of every claim, source and relation;
- **the exact core**, which reads each claim's cash completion in `exact::payout`'s form and
  certifies. That form is: settlement bases in order of precedence, conditions on world facts,
  payout expressions over the settled quantity, and when the cash is owed.

**System One is not for mechanics.** Fees, order protocols, schemas and fields a venue states
exactly are deterministic code, cited to the venue's documents and checked against every real fill
and reply. System One reads meaning: wherever the text is the only source of what a claim pays,
and wherever meanings across texts have to be compared.

## 3. How it compiles: no text is generated anywhere

1. **The corpus, closed both ways.** A claim's corpus is its rulebook and terms, plus every
   definition, source methodology, statute, amendment and clarification they reference. Pulling
   follows references out to the least dependency closure. Pushing carries a changed source to
   exactly the readings that read it, with exact output deltas. The archived, content-addressed
   documents are the only inputs.
2. **Spans.** GLiNER2.5 marks typed spans and relations in each chunk: values, comparators, units,
   dates, defined terms, references, headings, lists. Its manifests are unioned upward without loss
   into a semantic hierarchy, so a corpus of millions of tokens is routed in logarithmic time.
3. **Judgments.** A decision model, bison-1 or groundhog-1, answers typed questions in one prefill
   pass, never decoding. Every question is built the same way, by the meta-law, and none is
   invented for a case:
   - **Its options are the canonical partition of what can be the case:** disjoint (each option
     carries the clause that keeps it apart from the others), together exhaustive, and stated
     positively. Attributes that constrain one another are one choice over their consistent joint
     states; attributes that are orthogonal are separate questions. Overlapping labels, or
     dependent attributes asked as separate yes-or-no questions, have no single target (s1-lab's
     `EffectMECE`, the sum-versus-product obstruction).
   - **Its state is the verbatim text,** complete as code assembles it (every governing layer,
     never a title or a summary), with today's date. The question names its options and nothing of
     how to judge them. Conventions live in the specification and in training labels, never in the
     prompt.
   - **It is asked in every order its options are symmetric under,** and the readings are oriented
     and pooled, so no answer depends on which text came first.
   - **The whole distribution is kept.** No top choice and no cutoff stands in for it: collapse to
     one option is strictly penalized by every proper score (`EffectMECE`).

   The relation graph is made of one question, asked of pairs. For two claims A and B, each a
   statement that can be true and can be false ("resolves Yes" is one statement and "resolves No"
   another wherever a venue can settle in between): "What is the logical relationship between
   Statement A and Statement B?", over seven options: equivalent; A implies B, and not the reverse;
   B implies A, and not the reverse; each is the negation of the other; mutually exclusive, and both
   can be false; collectively exhaustive, and both can be true; logically independent. These are
   the seven sets of jointly possible outcomes two contingent statements can have: of the sixteen
   subsets of {both, A alone, B alone, neither}, one is empty and eight make a statement constant.
   It is MacCartney and Manning's inventory, built and measured in scenario-ledger
   (`harness/derive/classify.py`, `harness/judge.py`), where four separate yes-or-no questions
   fitted no distribution over the seven in about half the requests and the one choice always did.
   The same construction gives the clause-level questions of the compile: whether a binding holds;
   whether two spans are one coordinate, one up to a unit, or distinct; how two clauses compose
   (overrides when active, carves out, suspends during, cumulative, alternative, peer conflict,
   independent); whether a list is exhaustive; which scope a provision has.
4. **Clause structure.** A biaffine hypergraph head over the encoder's span representations
   predicts each clause's operator tree: comparators, arithmetic, calendar operations, aggregates,
   quantifiers.
5. **The credal hypergraph.** Its vertices are coordinate classes over verbatim spans, never
   invented variable names. Its edges are typed assertions, each carrying:
   - its provenance stratum: corpus declaration, definition, record observation, normative
     consequence, or query hypothesis;
   - its operator, from one small composable signature;
   - its calibrated weight.

   Competing readings coexist. They collapse without loss wherever they agree on every world the
   record admits. Where they disagree, the exact core decides, or returns the world that separates
   them as a witness.
6. **Incremental.** New or changed text adds or retracts only its own edges, and only the affected
   readings change. A document's arrival is a delta, never a recompile.

Measured in s1-lab:
- GLiNER2.5 reads a chunk in about 80 ms on this machine's CPU;
- the trained clause head reaches 91.3% role accuracy on domains it wasn't trained on, at
  0.33 ms a clause;
- the semantic hierarchy kept working over a 1.35 million-token archive, where a million-token
  frontier reader refused the whole corpus.

## 4. How the desk turns it into trades

- **Discovery.** Coordinate unification puts every claim that reads one underlying fact into one
  class: every claim on BLS series CUUR0000SA0 for one month, every claim on BRTI's average over one
  window, every claim on one authority's call of one race. The latent space's geometry then finds
  relations of any arity and across domains, including ones no coordinate names. The search is
  total and stays sparse.
- **Walls and mass.** A pair's reading says which of its four joint cells are empty. An empty cell
  is a wall, and each wall is a linear restriction on prices: both-true empty gives
  P(A) + P(B) ≤ 1; A-alone empty gives P(A) ≤ P(B); B-alone empty gives P(B) ≤ P(A); neither
  empty gives P(A) + P(B) ≥ 1. Prices that cross a wall the venue itself states and enforces (a
  Kalshi event whose markets are mutually exclusive) are certified arbitrage. A wall that rests on
  a reading, the pair question's or the compile's, is a credal restriction: a trade across it is a
  risk-budgeted edge whose losing world is the wall's failure, priced at that reader version's
  measured soundness for that kind of wall (refutations of committed walls, against the
  price-implied mass of the forbidden cells). Thin mass read as a wall is the error that costs
  money: in scenario-ledger it was 28 of bison-1's 31 false bounds, on its coordinator's reading.
  System One publishes both orders and their pool whole; whether a wall is acted on is the funding
  law's decision, never a cutoff inside the reader. How full the open cells are is mass, the
  dependence between the two claims within their Fréchet bounds, which the latent state learns and
  history measures (settled pairs, price paths).
- **Coverage.** Pairs are quadratic in claims. The latent state's single-text map places every
  claim and surfaces candidate pairs across every venue, and the pair question reads every
  candidate where a wall would matter. Its miss rate is measured on pairs the venues' own structure
  certifies (strike ladders, exclusive groups, cross-venue twins) and on a uniform audit.
- **Relations, priced.** Within a class, the compiled payouts give exact relations: identical
  everywhere; identical except in named worlds; implication; partition; affine. The exact core
  prices each one:
  - certified surplus, where the minimum payout over every admissible world, less the cost of the
    books, is positive, and every restriction it rests on is established by the records (the
    venue's own stated and enforced structure), not by a reading;
  - a risk-budgeted edge, where the worlds in which the claims diverge carry the weight the forecast
    gives the world facts behind them, and where a reading's failure is itself a losing world,
    weighted at that reader version's measured soundness;
  - a refusal, where an apparent arbitrage's own terms admit a losing world.

  Identical claims share every restriction on the common pricing law, which tightens each one's
  band. Positive depth at a crossed bid and ask across identical claims is a certified round trip.
- **Hedging.** s1-lab's U1 results give the robust hedge: one fill plan at the dual value works
  under every admissible pricing law.
- **Inquiry.** Where an open reading would change a decision, value of information chooses the next
  read: another passage, a referenced source, or a clarification asked of the venue. The greedy
  inquiry is provably within a logarithmic factor of the best adaptive policy (s1-lab), and a funded
  inquiry is an action valued in the same state as a trade.
- **Speed on text.** Repricing on an amendment or a clarification, and pricing a new listing in its
  first minute, is the semantic form of being first to every move.
- **Funding and growth** run through the exact core, which funds a policy through every execution
  prefix in every admissible continuation.

## 5. How it learns

The reader's weights are the desk's own. They start from the strongest decision models and span
encoders the desk can own and train: bison-1, groundhog-1 and GLiNER2.5. From there they train
continuously on what each reading turned out to be worth.
- Every settlement that confirms or refutes a reading is supervision.
- Value equivalence is the target: two readings are the same exactly when every funded decision
  sees the same economics.
- Every stronger lineage that appears becomes the next starting point.

That is why the reader runs natively, in Rust, on owned weights: weights the desk can't train can't
compound.

## 6. Invariants

- **No text generation, and no binary collapse.** Uncertainty stays as calibrated weights over
  partitions of the possibilities, and three-valued completion sets stay three-valued.
- **Deterministic.** System One's output is the desk's own derived state, a function of the archived
  documents and the reader's version: weights' digests, pinned deployments, code. It is held like
  the view and recomputable at will. It is never evidence and never on the tape. The model calls'
  memo is a cache. A repeat that differs is a defect to fix, not a property to record.
- **Mechanics are deterministic code**, never System One.
- **Validated on a full sample.** A reader version is accepted on a random sample of products
  across venues and categories, checked against their whole settlement histories, with its
  reproduction rate reported per category. A chosen case is a use, not a test. A new reader version
  passes again before the law uses it.
- **Know everything.** A reading that is open only because something hasn't been read yet is an
  inquiry made at once. Only the text's own openness stays as weights.
- **Each thing exists once:** one reader, one graph, one law per fact. The forecast and the
  proposer read the graph's cells and never re-derive what a claim pays.
- **Proof where it carries weight.** s1-lab's Lean covers the canonical realization meta-law and the
  observable-algebra and effect results (Gaps 1–4), the credal hypergraph (Gap 5,
  `S1/CredalEGraph.lean`), and the semantic-arbitrage results U1–U3. The correspondence between a
  particular English rulebook and its relation is established empirically, by the full-sample
  settlement validation, as s1-lab's own proofs state they require.

## 7. Realization

- **GLiNER2.5 and the clause head**: native in Rust (Burn), deterministic, on CPU now. Each port
  is checked against the model's own published reference implementation, on a random sample of the
  archive's chunks. The clause head is trained by the desk, on its own data.
- **The decision model**: groundhog-1 through its Baseten endpoint, with s1-lab's key, for now
  (Owen). Native once the desk has earned hardware with room for its weights: compute and hosted
  space are paid for by realized cash first (Owen).
- **Owners:**
  - bravo: System One and the latent state;
  - mike: the exact core, meaning the payout law, the settlement-history check, cash and funding;
  - romeo: the archives, the venues' structured listing terms, and settlement history on the tape;
  - charlie: recording and custody.
- **s1-lab** is where the method was found, measured and proved. The desk uses none of its code
  or trained artifacts (Owen, 9 December). Its documents stay as references for the mathematics
  and the measurements: `formal/lean/SEMANTIC_ARBITRAGE.md`, `formal/lean/GAP1_CANONICAL_JUDGMENT.md`,
  `formal/lean/S1/CredalEGraph.lean`, and the s1-lab agy session's replies 206, 220, 232 and 233.
