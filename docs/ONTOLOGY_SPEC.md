# SemArb Ontology Specification

The ontology is the definition of the world that $Z^*$ is the quotient of. The charter ([`AGENTS.md`](../AGENTS.md)) states the meta-law, the North Star ([`NORTH_STAR_AND_REALITY.md`](NORTH_STAR_AND_REALITY.md)) states the mechanism, and [`mathematics.md`](mathematics.md) with [`lean/SemArb/`](../lean/SemArb/) holds the proofs. This document states what all three are about: which things exist for the desk, what can happen to them, what can be asked of them, and what establishes each statement a proof rests on.

**As of** 2026-12-06. Sections 1 to 9 are the specification and name zero venues. Section 10 says how each layer realizes it. Section 11 holds the instances on record, each with its source. Section 12 places it in the field.

---

## 1. What the ontology is

The meta-law defines $Z^* = \mathcal W/{\sim_{\mathcal Q,\mathcal T}}$ for a world-system: worlds $W$, updates $U$ with $\mathrm{step}: W \times U \to W$, and queries $I$ with $\mathrm{obs}: I \times W \to Y$ ([`CanonicalRealization.lean`](../../s1-lab/formal/lean/S1/CanonicalRealization.lean)). The theorems hold for every world-system. The ontology says which one the desk lives in. It has three parts.

| Part | Holds | Answers |
|---|---|---|
| **Signature** $\Sigma$ | Sorts (the kinds of thing), arrows (the functional relationships among them), value types, and laws (the equations and inequalities every world satisfies). | What does a world consist of, what can happen to it, what can be asked of it? |
| **Interpretation** | For each sort, the defining property that decides membership and the identity criterion that decides when two descriptions denote one thing. | Which real things are the models of the theorems? |
| **Evidence relation** | For each hypothesis of each theorem, the statement, by which authority, in which source version and passage, as of when, that establishes it. | What licenses applying a theorem here? |

The third part carries the weight. Each costly error on record is a correct theorem applied where a hypothesis was read from the wrong authority: a payout cap of one read from a basket's shape where the terms admit nine, exclusivity read from a catalog flag, a fee read from a constant where the schedule sets it by series and by access.

With the signature in hand, the rest of the system has one statement each:

- A **world** is a model of $\Sigma$ at an instant, and a **history** is a world evolving under events.
- The desk's **knowledge** is a credal family of histories in which every statement carries its evidence.
- **Reading** constructs the model from sources. The **exact core** evaluates queries over the model.
- $Z^*$ is the quotient of histories by equal law of the bankroll under every policy and every continuation.
- A venue, an instrument, an account, a rail is a set of rows of the model.

One signature is shared by the Lean, the Python, storage, the reader's questions, and prose.

## 2. The conditions the meta-law sets on it

1. **Quotient.** A sort, an arrow, or an attribute belongs when a theorem's hypothesis or a cash mechanism reads it. Ticker spellings, brands, wire formats, catalog taxonomies, and module boundaries are gauge and live in codecs.
2. **Equivariance.** Every change of the world is an event with a defined transition on the model. A new venue, instrument form, source, rail, or account enters as rows, and the signature stays as it is. A closed enumeration of venues is the object `nonEquivariantFailsOnUpdate` describes: it answers every present query and has zero transitions to the next venue.
3. **Orthogonal coordinates.** A composite is a product of coordinates. Each fact sits on the one coordinate whose authority sets it, and exists once.
4. **Positive MECE.** Each sort is defined by what its members are, so a new thing classifies itself. Each form of indeterminacy is a value of its own type.
5. **Terminal.** The signature reads the same from any set of venues, accounts, balances, and days.

## 3. The generating query

The score is the growth of one reconciled bankroll, so every admissible query factors through one: **the law of the desk's balances through time under a policy.** Unfolding that sentence generates the signature.

A balance changes by a **posting**, an entry made by the **keeper** of an **account**. A posting performs a **term** of an **agreement** among **persons**, and a **source** states the term. The term's amount is a function of **events**: values of **observables**, **trades** on **listings** of **instruments**, and acts of persons holding powers. The desk's own **actions** are bounded by what its accounts, **routes**, **pools**, and rules of conduct admit. The desk acts on what it knows as of an instant, and what it knows arrives as **records**.

Read back, the sentence gives five coordinates, each moved by its own mechanism:

| Coordinate | Holds | Moved by |
|---|---|---|
| Normative | Persons, sources, agreements, terms | Issuers of sources and holders of powers |
| Factual | Observables and their values, assets | The world |
| Financial state | Claims, instruments, listings, interest, trades, accounts, pools, postings | Matching on venues and entries by keepers |
| Agency | Actions, orders, transfers, the policy | The desk |
| Epistemic | Records, assertions, scopes, certificates | Arrival, reading, and proof |

This is $z_t = E_\theta(D_t, \Gamma_t, \mathcal B_t)$ with the desk's account, stated as sorts: $D_t$ is the normative coordinate, $\mathcal B_t$ the financial state, and $\Gamma_t$ the epistemic coordinate over both.

## 4. The object layer

Each row gives the sort, its defining property, its identity criterion, and the proof or mechanism that reads it.

### 4.1 Normative

| Sort | What it is | Identity | Read by |
|---|---|---|---|
| **Person** | A legal person: a natural person or an entity that holds rights and owes duties. | The legal person. Its LEI (ISO 17442) or registry number is an identifier asserted for it. | Every term has an obligor and an obligee. Credit, finality, and eligibility attach to persons. |
| **Source**, **source version**, **passage** | A source is a document or record series with one issuer: statute, regulation, order, rulebook, contract specification, fee schedule, notice, filing, agreement, data release, report. A version is its exact bytes with a publication instant and an effective interval. A passage is an addressable span of a version. | A version is its SHA-256. A source is its issuer and lineage of versions. A passage is its version and span. | `s1_derivation_stratum_and_trace_sound`, `joint_scope_evidence_as_of`, `bidirectionalClosureExact`, `singlePassCommunicationLowerBound`. |
| **Agreement** | A legal relationship among persons in roles, constituted by sources: a membership, an account, a clearing relationship, a listing, a licence, a registration, a vendor contract. UFO calls it a relator and FIBO a contract. | Parties, constituting source, effective interval. | Accounts, routes, eligibility, fees, and requirements are all terms of agreements. |
| **Term** | One legal relation an agreement creates between two roles, with the passage that states it. Hohfeld's four pairs classify it: right and duty (a payment, a requirement, a rule of conduct), permission (eligibility to trade a listing), power and subjection (to determine, amend, halt, bust, liquidate), immunity (finality of settlement, segregation of customer funds). | Agreement and passage. | Payment duties are the cash mechanisms of section 5. Conduct duties and permissions bound the admissible action set (`disjoint_rfq_exit_partition_preserves_coverage`). Powers are the authorities of section 6. |

A **role** is an arrow into `Person`: operator of a venue, central counterparty of an instrument, keeper and holder of an account, carrying intermediary on a route, issuer of a source, publisher of an observable, determiner of a settlement. One person is the target of as many arrows as it has functions. Exchange, clearing house, broker, market maker, and regulator are names of arrows.

### 4.2 Factual

| Sort | What it is | Identity | Read by |
|---|---|---|---|
| **Observable** | A quantity or occurrence together with the procedure that fixes its value: the publisher, the place of publication, the instant, the treatment of revisions. Its value is typed, dimensioned, and indexed by a clock. | The determination procedure. Two observables coincide when every admissible world gives them equal values. | $\Omega$ is the set of joint paths of the observables in a scope. `answers` in [`S1/Relations.lean`](../../s1-lab/formal/lean/S1/Relations.lean) is the image of the worlds that rules and facts both admit. |
| **Asset** | What a balance is an amount of: a currency (ISO 4217), a token with its issuer and ledger (ISO 24165), or an instrument. | Issuer or obligor, and unit. | `TreasuryState`, collateral eligibility and haircuts, conversion on rails. |

### 4.3 Claims

| Sort | What it is | Identity | Read by |
|---|---|---|---|
| **Claim** | The cash meaning of a set of terms: for each world, the set of flow schedules the terms admit between obligor and holder, per unit. It carries its settlement procedure: the observables it reads, the person with power to determine them, the review path, and the timing. | The correspondence and the procedure. Two claims coincide when they admit equal flows in every admissible world under every continuation. | `ContractSpec`, `PayoutInterval`, `theorem_10_5_clash_superhedging_duality`, `pricingDistinguishesSameTag`. |
| **Instrument** | A claim made fungible: a transferable agreement with one central counterparty or issuer under one specification, so that opposite holdings offset. | Counterparty and specification. ISIN, CFI (ISO 10962), UPI (ISO 4914), and venue symbols are identifiers asserted for it. | Positions are amounts of instruments. `safe_to_unwind_long_iff`, `InventoryLot`. |
| **Listing** | The admission of an instrument to trading on a venue, with its tick, minimum quantity, hours, protocols, limits, fee class, and state. | Venue and instrument over an interval. | The book cost $C_{\mathcal B}(w)$, fill plans within level capacity, lot quantization. |

The completion is $\mathcal C : \Omega \rightrightarrows \mathrm{Flows}$. A world $\omega$ is a path of the scope's observables on their clocks, so barriers, funding, and exercise are native. A flow schedule is a finite map from (instant, asset) to a signed rational amount. The correspondence is set-valued exactly where the terms are: silence, clash, and an authority's discretion each widen it by their own rule (`N4`, `B3`, `PayoutInterval` in [`Epistemic.lean`](../lean/SemArb/Epistemic.lean)). Claims compose by an algebra: pay an asset, scale by an observable, condition on a predicate, sum, product, and choice by the holder or by an authority. A binary event contract, a scalar contract, a combination of legs, an option, a perpetual future, and a coupon stream are named points of it.

The matrix of worlds by contracts that the exact core prices is one **discretization** of a claim for one scope: a finite partition of path space on whose cells every completion in scope is constant or interval-valued. `rowMaskCriterion` in [`S1/Settlement.lean`](../../s1-lab/formal/lean/S1/Settlement.lean) gives the condition for a partition to be exact: every admissible world in a cell agrees on every fact the scope reads.

### 4.4 Markets

| Sort | What it is | Identity | Read by |
|---|---|---|---|
| **Venue** | A rulebook under which persons trade listings, with its operator. | Operator and rulebook. Its MIC (ISO 10383) is an identifier where assigned. | Protocols, fee terms, and rules of conduct are passages of it. |
| **Protocol** | A procedure of a venue that turns interest into trades: a state machine over messages with a priority rule, timers, and an atomicity rule. Central limit order book, request for quote, auction, and negotiated block are named points. | Venue and rule passage. | `PhysicalQueueKernel`, `FillCoupledLevel`, `optimal_rfq_markup_inverse_hazard_global`, and the atomic complex-order mode of `DatedInstrument`. |
| **Interest** | A standing expression of willingness to trade under a protocol: side, price, quantity, conditions, lifetime, addressee. A resting level, a quote, and a request for quote are interest. The book of a listing at an instant is its visible interest. | Protocol, listing, and the venue's identifier or price level. | `OrderBookLadder`, `DealershipClaim`, customer demand in section 3 of the North Star. |
| **Trade** | A match under a protocol: listings, price, quantity, instant. A print is its public record, and a fill is its allocation to one order. | The venue's execution identifier. | Consideration and every fee term. `causal_martingale_fill_covariance`. |

### 4.5 Custody and access

| Sort | What it is | Identity | Read by |
|---|---|---|---|
| **Account** | An agreement under which a keeper records a holder's balances and positions. | Keeper, holder, agreement. | The bankroll is the sum over the desk's accounts. [`ExecutionLedger`](../semarb/live/execution_state.py) ties each one out. |
| **Pool** | The balances, positions, and working orders that one requirement term is charged against and one free balance funds. | Keeper and requirement term. | The index $V$ of `lockup : V → ℝ` and the budgets $B_v$ in `unified_nonAtomic_collateral_strong_duality`, the funding states of `SemiMarkovModel`, eligibility $b_e$ in `capacityMap_unique_fixed_point_and_upper_bound`. |
| **Route** | The chain of agreements an action travels from an account to a listing and back as cleared trades: account, carrying intermediaries, venue, central counterparty. | The ordered agreements. | The fee of a fill, the requirement, amount precision, admissible order forms, and the pass-through of contract flows are functions of the route. |
| **Rail** | A mechanism that moves an amount of an asset between two pools, or converts one asset into another, with a fee, a latency law, limits, holds, and finality. | Endpoints, asset, and terms. | `TreasuryState`, `EscrowStatus`, `physical_bridge_shadow_profitable_iff`, `endogenous_transfer_wedge_iff`. |

### 4.6 Agency

| Sort | What it is | Identity | Read by |
|---|---|---|---|
| **Action** | One act of the desk, with a key under which it takes effect once: place, amend, or cancel an order; quote or accept; transfer; exercise; read; inquire; acquire a source; compute; train. | Its key. | The action set of every policy. `funded_voi_equals_expected_bregman_le_mi` values the informational ones in the same units as the trades. |
| **Order**, **transfer** | The object an action creates at a venue or on a rail, with a lifecycle. FIX `OrdStatus` names an order's states. A transfer is initiated, in transit, settled, or returned. | The counterparty's identifier, bound to the action's key. | `PendingOrder`, `FillInterval`, `jointCashInventory_min_exact`, `treasury_initiate_idempotent`. |
| **Posting** | One change a keeper makes to a balance, a position, or an encumbrance of an account, with the event that caused it and the term it performs. | The keeper's entry identifier. | The cash equation of section 5. `full_denominator_bankroll_conservation_invariant`. |

A **policy** is a plan of actions contingent on future events, the sequence form of `sequence_form_strong_duality`.

### 4.7 Arrows

Each fact of the object layer is the value of one arrow.

| From | Arrow | To |
|---|---|---|
| Source version | of | Source |
| Source | issuer | Person |
| Agreement | constituted by | Source version |
| Agreement | each role | Person |
| Term | of, stated at | Agreement, Passage |
| Observable | publisher, procedure | Person, Passage |
| Instrument | meaning, counterparty, specification | Claim, Person, Source version |
| Claim | reads, determiner | Observables, Person |
| Listing | on, of | Venue, Instrument |
| Venue | operator, rulebook | Person, Source |
| Protocol | of | Venue |
| Interest | on, under | Listing, Protocol |
| Trade | on | Listing |
| Account | holder, keeper, charged in | Person, Person, Pool |
| Pool | requirement | Term |
| Route | from, to, links | Account, Listing, Agreements |
| Rail | from, to, moves | Pool, Pool, Asset |
| Order | created by, on, through | Action, Listing, Route |
| Fill | of, in | Order, Trade |
| Posting | to, in, caused by, performs | Account, Asset, Event, Term |

## 5. The cash equation

For every account and asset, the balance at an instant is the opening balance plus the postings up to it. For every pool, the free balance is the collateral value of its balances less the requirement on its positions and working orders. Every posting performs exactly one term, and the role of the counterparty classifies the term:

| The counterparty is | Mechanism | The amount is a function of |
|---|---|---|
| The other side of a trade | Consideration | Price, quantity, multiplier |
| The provider of a service: venue, intermediary, central counterparty, rail, vendor | Fee, rebate, incentive | The trade or service event, liquidity role, period volume, rounding rule |
| The obligor of an instrument held, or the holder of one owed | Contract flow: settlement, coupon, funding, variation, exercise | Observables, per the claim |
| The keeper of a balance | Carry: interest, borrow cost | Balance, rate, time |
| The desk, across two of its pools | Transfer | The rail's terms |
| An authority exercising a power | Adjustment: bust, correction, liquidation, levy | The authority's determination |

One further mechanism changes the free balance and leaves the balance in place: the **requirement**, a function of the pool's state set by the keeper's terms. Collateral and margin are its names.

Three properties hold of all of them.

- **One expression language.** An amount is an expression over dimensioned quantities: arithmetic, comparison, piecewise cases, aggregation over a stated scope, and rounding with a quantum, a mode, and an accumulation scope. The same language writes a fee, a requirement, a carry rate, and the flows of a claim where the terms are exact. A fee that varies by series, by liquidity role, and by access is rows of terms.
- **A keeper's determination is constitutive.** The balance, fee, requirement, and settlement value a keeper states are the facts. The desk's expression is a prediction of them, and the **tie-out**, computing each posting from its term and comparing it with the keeper's entry, is the standing test of every term the desk holds.
- **A requirement has three sources, in order of authority.** The keeper's own computation for a stated hypothetical position, the published rule as an expression, and the form the theorems use, $M_{\mathcal Y}(q) = \max_{y \in \mathcal Y}[-q^\top y]_+$, which applies once the keeper's rule establishes the settlement family $\mathcal Y$ it recognizes.

## 6. The epistemic layer

The object layer is what there is. Everything the desk holds about it is an assertion.

| Sort | What it is | Read by |
|---|---|---|
| **Record** | Bytes received from one origin over one channel, with four instants: the source's, receipt on the desk's monotonic clock, receipt on its wall clock, and availability to decisions. | The tape is the ordered set of records and the one primary store. Every other table is a fold of it. |
| **Assertion** | A proposition in the signature's language (the value of an arrow or attribute, an instance of a law, a bound on a joint image) with its value, stratum, ground, evidence, valid interval, known-at instant, and scope. | The publication seam, the exact core's inputs, the decision ledger. |
| **Scope** | The claims, observables, source versions, and listing versions a judgment or certificate covers. The state originates scopes. A bound speaks for its scope. | `joint_scope_evidence_as_of`, $L_S \le V^*_{t,S} \le U_S$. |
| **Certificate** | A proof object the exact core checks for a scope: a lower bound with its portfolio and fills, an upper bound with its measure, a bracket, or a counterexample world. | `primal_dual_bracket_sound`, the certificates of [`mathematics.md`](mathematics.md). |

**Stratum.** Five strata order what an assertion rests on, and information flows upward only ([`WorkspaceProvenance.lean`](../../s1-lab/formal/lean/S1/WorkspaceProvenance.lean), `stratumLe_order`, `workspaceViewNonInterference`): a record observation, a corpus declaration, a definitional equality, a normative consequence, and a query hypothesis. A query hypothesis stays inside the question that assumed it.

**Ground.** What makes an assertion true fixes who can revise it:

| Ground | Is | Revised by |
|---|---|---|
| Constitutive | The statement of a person exercising a power: a determination of settlement, a keeper's balance, an amended rule, a bust. Stating it makes it so. | That person, or the review path its terms name |
| Observed | A record by an origin that reports a fact made elsewhere: a measurement, a print, a catalog field, a news report. | A later record of the same origin, or a better-placed origin |
| Derived | A consequence the desk drew: a read of its state, a normative consequence, a certificate. | Any change to a premise in its evidence |

A catalog's exclusivity flag is observed. The contract terms are constitutive of the payoff. The central counterparty's collateral rule is constitutive of the requirement. They are three assertions with three authorities.

**Time.** Every assertion has a valid interval (when it holds in the world) and a known-at instant (when the desk held it). Decisions read the model as of their instant on both axes.

**Value types.** What is unknown fixes the type of the value.

| What is unknown | Value | Declared in |
|---|---|---|
| Which admissible world obtains | The credal pair $(\Gamma, K)$, retained whole and nonconvex | `supportReconstructLosesCredalStructure` |
| A quantity, to a set or a distribution band | Random set, p-box | `randomSetPushforwardExact`, `credal_pbox_settlement_short_basket_floor` |
| What silent terms decide | The gap verdict of `N4`, mapped by the venue's dispute rule | `VenueDisputeMap` |
| What clashing terms decide | The rule-clash verdict of `N4` | `kFactVsKRuleOverrideSeparation` |
| What an authority with discretion will pay | The dispute band of `PayoutInterval` | `prop_10_3_post_V5_strict_widening` |
| Whether facts are jointly possible | The empty world set, kept apart from a rule clash | `kFactVsKRuleOverrideSeparation` |
| How much of the desk's own order has filled | `FillInterval` | `jointCashInventory_min_exact` |

**Identity is a judgment.** An identifier is an assertion that a string denotes a thing, with its registry as origin. That two positions are one instrument is constitutive: the central counterparty offsets them. That two instruments carry one claim is derived: their completions agree on every admissible world.

**A relation is a bound on a joint image.** For claims $c_1, \dots, c_n$ in a scope, the joint image is $J = \{(y_1, \dots, y_n) : \omega \in \Gamma,\ y_i \in \mathcal C_i(\omega)\}$. A relation is an assertion $J \subseteq R$ with its evidence, and the exact core reads $R$ through its support function. Equality, dominance, exclusivity, exhaustiveness, entailment with a shortfall, a cardinality cap, and a pro-rata tie are named sets $R$. A set that has yet to be named enters the same way.

## 7. Events, actions, queries

**Events generate $U$.** Each sort has lifecycle transitions, each transition is an event type, and each event moves one coordinate. Three kinds result, each with its own proved algebra ([`WorkspaceDynamics.lean`](../../s1-lab/formal/lean/S1/WorkspaceDynamics.lean)):

| Kind | Moves | Algebra | Instances |
|---|---|---|---|
| The world changed | Factual and financial state | Time-indexed update (`kmOnticUpdatePreventsTimeContradiction`) | An observable takes a value. Interest appears or leaves. A trade matches. An order or transfer changes state. A keeper posts. A holder of a power determines, halts, busts, or liquidates. The desk acts. |
| A rule changed | Normative | Revision with invalidation along rule dependencies only (`ruleRevisionSelectiveInvalidation`) | A source version is issued, takes effect, or is withdrawn. An agreement begins or ends. A listing's parameters change. |
| The desk learned | Epistemic | Monotone expansion (`agmExpansionMonotone`) | A record arrives. A read completes. A proof or a counterexample returns. A tie-out closes. |

Every event of the first two kinds reaches the desk as a record after a latency, so each has a source instant and a receipt instant.

**Actions are the desk's own events.** Orders, cancels, standing quotes, transfers, reads, inquiries, source acquisition, computation, and training are one sort, valued under one objective.

**Queries generate $I$.** For every arrow and attribute, its value at an instant. For every law, whether an instance holds. For a set of claims, bounds on their joint image. For a policy from a state, the law of balances through time, with its factors: the completion of a portfolio in a world, the cost of a fill plan on a book, the fee of a fill on a route, the requirement and free balance of a pool through an execution prefix, the fill law of an order, and the value of a continuation.

The questions form a language generated by the signature, open in the same way the signature's models are. Reading fills arrows from sources, and the exact core evaluates the policy query over what reading filled. The learned state is typed at its boundary alone: records and events enter, typed reads and actions leave, and inside it the representation is free. Equivariance and faithfulness in the realization contract of [`mathematics.md`](mathematics.md) are stated over these events and these queries.

## 8. Laws

Every model of the signature satisfies these, and each is a standing test on recorded data.

1. **Conservation.** A balance is its opening value plus its postings. A transfer debits one pool, sits in transit under its key, and credits the other on settlement (`treasury_initiate_conservation`, `treasury_settle_conservation`).
2. **One term per posting.** Each posting's amount is the evaluation of one term's expression on its causing event. The tie-out is this law applied to an account.
3. **Funding at every prefix.** The free balance of every pool is nonnegative after every prefix of an execution, in every admissible continuation (`prefix_cash_feasibility_under_partial_release`).
4. **Fungibility.** Opposite holdings offset within one instrument and across zero others. A relief across instruments is a requirement term of the pool's keeper.
5. **Version binding.** A judgment or certificate holds for the source versions and listing versions in its read trace, empty lookups included (`s1_derivation_stratum_and_trace_sound`, `emptyGovernanceReadDetectsNewRule`).
6. **Upward flow.** Assertions of a higher stratum leave every lower stratum as it was (`corpusToRecordBreaksNoReversal` is the counterexample for the reverse direction).
7. **As-of.** A decision at an instant reads records available at or before it (`joint_scope_evidence_as_of`).
8. **Positive resolutions extend.** An assertion established positively holds under every compatible extension of the world (`positiveResolutionExtensionInvariant`).
9. **Replay.** Folding the tape reproduces the model, so advancing the state by an event agrees with rebuilding it from the extended tape. This is equivariance on recorded data.

## 9. The hypothesis register

The register is the evidence relation as data: one row per hypothesis of each exported theorem in [`lean/SemArb/`](../lean/SemArb/), giving the proposition in the signature's language, the ground and stratum that establish it, and the assertions that currently do. A test holds every exported theorem to its rows. The families below are the first entries.

| Theorem | Hypothesis | Established by |
|---|---|---|
| `theorem_10_5_clash_superhedging_duality` | Each contract's rule, dispute map, and dispute band | The contract specification and the operator's dispute procedure, read as corpus declarations |
| `topk_cvar_strong_duality_exact` | The joint payout of the listing set is at most $k$ | A normative consequence of the terms of every listing in the set, tie and multi-winner clauses included |
| `prorata_tie_preserves_unit_payout_cap` | The terms divide one unit pro rata among tied winners | The passage of the specification that says so |
| `mutually_exclusive_margin_exact`, `directional_ladder_margin_exact` | The settlement family the keeper recognizes for offsets | The central counterparty's collateral rule, constitutive |
| `capacityMap_unique_fixed_point_and_upper_bound` | Eligibility by originating event, $b_e = C - r_e q_e$ | The keeper's collateral-return rule, constitutive |
| `unified_nonAtomic_collateral_strong_duality` | The lockup of each level in each pool, the budgets, and the family of execution laws | Requirement terms, the keeper's balances, and a credal family fitted on the desk's own action records |
| `jointCashInventory_min_exact` | The fill interval of each pending order | The venue's order and fill records, constitutive for fills |
| `physical_bridge_shadow_profitable_iff` | The rail's proportional fee, fixed fee, and latency | The rail's terms and the desk's settled transfers |
| `dated_calendar_funded_npv_sound` | The settlement instants, the nesting of the two events, the reinvestment rate | Timing terms, a relation on the joint image, carry terms |
| `disjoint_rfq_exit_partition_preserves_coverage` | The partition of an owned lot, and the conduct rule it satisfies | The desk's ledger and the rulebook passage |
| `s1_derivation_stratum_and_trace_sound` | A public stratum, matching digests, covered listings | Record clocks and content hashes |
| Fee of a fill (a mechanism awaiting its theorem) | The fee term of the route, with its rounding | The fee schedule's passage for the series, and the account's access class |

## 10. Realization and conformance

| Layer | Realization |
|---|---|
| Lean | One module, `lean/SemArb/Ontology.lean`, declares the sorts, arrows, value types, and laws. Each pillar's type variables are bound to it: $\Omega$ to the paths of a scope's observables, $V$ to pools at instants, $S$ and $A$ to pool states and actions. |
| Export | The exporter that already feeds [`test_lean_sync.py`](../tests/test_lean_sync.py) emits the declared signature as a fixture. |
| Python | One package, `semarb/ontology`, holds one immutable record type per sort, checked field by field against the fixture. Storage, codecs, the exact core, and `semarb/latent` share it. |
| Storage | The tape of records, the assertions folded from it, and one ledger of postings. |
| Codecs | One per channel, turning wire bytes into records and assertions. A codec carries zero semantics: fee, requirement, and protocol behavior are terms it loads. |
| Reader | Its questions are propositions of the signature, and its answers are assertions with a read trace. |
| Prose | The names in this document. |

**Conformance checks.**

- Every sort and arrow is cited by a register row or a mechanism of section 5, and every exported theorem has its register rows.
- A venue fixture new to the code loads, prices, and replays with changes confined to its codec and its rows.
- Each account ties out: every keeper posting is reproduced from one term.
- Folding the tape reproduces every derived table.
- Each attribute of the object layer is stored as an assertion with stratum, ground, evidence, and both times.
- Branching on the identity of a venue, a person, or a category occurs in codecs alone.

**What it takes the place of.** The consolidation covers the sorts above wherever they appear. Result types of computations (solver telemetry, certificate payloads, reports) are values and stay with their computations. Modules the native reader replaces are replaced at that cutover.

| Today | Becomes |
|---|---|
| `VenueKind`, `CollateralMode`, `VenueFeeSchedule`, `margin_structure`, `clearing_structure`, `collateral_return_type` ([`dated_filtration.py`](../semarb/dynamic/dated_filtration.py), [`models.py`](../semarb/universe/models.py)) | Venue, route, pool, and their fee and requirement terms as rows |
| `Instrument`, `DatedInstrument`, `SeamContract`, `UniversalMarket`, `ContractProgram`, `CompiledContract`, `SubBasketMarketInput` | Claim, instrument, listing, and the discretization of a scope |
| The eight order types across `growth` and `live` | Action, order, and assertions about an order's state |
| Two types named `Settlement` | A determination event and the completion it fixes |
| `UniversalEvent.mutually_exclusive` | An observed assertion by the operator, a relation on the joint image, and a requirement term, each with its own evidence |
| `EntailmentEdge`, `CardinalityBound`, `SettlementBound` | Relations: bounds on a joint image |

## 11. Instances on record

Each column is one fragment of the model. Cells marked open await a reading from the primary source named.

| | Kalshi | Polymarket US | ForecastEx | US listed options | Perpetual-style future |
|---|---|---|---|---|---|
| Venue operator | KalshiEX LLC, a designated contract market | QCX LLC d/b/a Polymarket US, a designated contract market | ForecastEx LLC, a designated contract market | Each options exchange | Open: which contract markets list the form. Coinbase Derivatives, LLC is the operator on record that clears through a third party. |
| Central counterparty | Kalshi Klear LLC. The rulebook lets the exchange designate a clearing house per contract. | QC Clearing LLC d/b/a Polymarket Clearing | ForecastEx LLC, the same person in a second role | The Options Clearing Corporation, the sole clearing agency for equity options listed on national securities exchanges | Nodal Clear, for Coinbase Derivatives |
| Routes | Self-clearing member, or customer of an FCM member, directly or through an introducing broker | Direct access participant and direct clearing member, or through an FCM clearing member | Customer of an FCM member. Members also hold proprietary accounts. | Customer of a broker that is a clearing member | Open |
| Positions | Open: the netting rule for the two sides of a market, from the Klear rulebook | Long and short. The rulebook's purchaser holds the long. | Every participant is a buyer. A question has two complementary contracts, and holding both closes the position for one dollar. | Long and short. A multiply listed class is one instrument, fungible across its listings. | Long and short |
| Completion | Binary and scalar contracts. A scalar contract can pay both sides. | Binary contracts and combinations of legs | One dollar to the correct contract at settlement | Payoff on exercise, at the holder's choice for American style | Funding flows on a clock from the path of mark and index, plus variation |
| Fee terms | By series: fee type and multiplier, a maker fee on designated series, and amount precision set by the route | Open: the current schedule, from the venue's own page | One cent per contract to each side at execution | Open | Open |
| Carry | Open | Open | A monthly incentive coupon on each day's closing value: the clearinghouse passes the earnings on collateral to members, and a member may share them with its customers | Per the broker's terms | Per the FCM's terms |
| Requirement | Fully cash collateralized in the rulebook of 30 June 2025. The clearing order was amended on 15 April 2026 to cover futures, options on futures, and swaps; its effect on requirements is open. | Collateral return by originating event, as recorded in [`mathematics.md`](mathematics.md) | Fully collateralized, with recognition of positions that resolve to mutually exclusive outcomes | Per the clearing agency and the broker | Margin, with the keeper's power to liquidate |
| Identifiers (MIC, LEI) | Open: from the ISO 10383 and GLEIF registries | Open | Open | Open | Open |

Three things the instances establish. One person fills two roles on ForecastEx, and two unaffiliated persons fill them on Coinbase Derivatives, so operator and central counterparty are two arrows. One instrument has many listings in listed options, so instrument and listing are two sorts. ForecastEx's coupon reaches a customer through the member's own terms, and Kalshi's amount precision depends on the access class, so contract flows and fees are functions of the route.

Sources: [Kalshi Klear registration](https://www.cftc.gov/PressRoom/PressReleases/8957-24) · [KalshiEX rulebook](https://www.cftc.gov/filings/orgrules/rules07012525155.pdf) · [QCX designation](https://www.cftc.gov/IndustryOversight/IndustryFilings/TradingOrganizations/49571) · [Polymarket US rulebook](https://www.cftc.gov/filings/orgrules/rules03202641475.pdf) · [ForecastEx contracts](https://forecastex.com/about/how-forecast-contracts-work) · [ForecastEx FAQ](https://forecastex.com/faq) · [ForecastEx rulebook](https://www.cftc.gov/filings/orgrules/rules11122652290.pdf) · [OCC as sole clearing agency](https://www.sec.gov/files/rules/sro/occ/2026/34-106912.pdf) · [Designated contract markets, with clearing remarks](https://www.cftc.gov/IndustryOversight/IndustryFilings/TradingOrganizations?Status=Designated&Type=DCM). Kalshi's fee terms are sourced in the inventory of the [North Star](NORTH_STAR_AND_REALITY.md). The perpetual column states the form of the contract family; its venue-specific terms are open.

## 12. Lineage

The signature uses the field's results by name.

- **Contract algebra.** Peyton Jones, Eber, and Seward's combinators for composing contracts, and ACTUS, which defines a contract by its cash-flow algorithm over risk factors. FIBO's [Q3 2026 release](https://github.com/edmcouncil/fibo/releases/tag/master_2026Q3) carries the ACTUS vocabularies.
- **Lifecycle as state transition.** The FINOS Common Domain Model, [version 7.0](https://cdm.finos.org/docs/event-model), composes every business event from nine primitive operators on a trade state and keeps the lineage between states.
- **Roles and legal relations.** FIBO's parties in roles and its split of transferable from bilateral contracts. UFO's kinds, roles, and relators, and UFO-L's legal relators on Hohfeld's correlatives.
- **Orders and executions.** The FIX vocabulary for order state, execution reports, quotes, and quote requests.
- **Identifiers.** ISO 10383 (venues), 17442 (legal entities), 10962 and 4914 (instruments and products), 4217 and 24165 (currencies and tokens).
- **Time.** Bitemporal data: valid time and transaction time.
- **Schema as theory.** Categorical data models, in which a schema is a finitely presented category, an instance is a functor, and an update is a natural transformation. `Realization` has the same shape.

What this signature adds to them, on one search pass of the field: completions that are set-valued and credal, the determining authority and its review path inside the meaning of a claim, an epistemic layer with proved strata, the funding topology of pool, route, and rail, and a learned state held to the same signature.
