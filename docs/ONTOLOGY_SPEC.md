# SemArb Ontology Specification

The ontology is the definition of the world that $Z^*$ is the quotient of. The charter ([`AGENTS.md`](../AGENTS.md)) states the meta-law, the North Star ([`NORTH_STAR_AND_REALITY.md`](NORTH_STAR_AND_REALITY.md)) states the mechanism, and [`mathematics.md`](mathematics.md) with [`lean/SemArb/`](../lean/SemArb/) holds the proofs. This document states what all three are about: which things exist for the desk, what happens to them, what can be asked of them, and what establishes each statement a proof rests on.

**As of** 2026-12-06. Sections 1 to 11 are the specification and name zero venues. Section 12 says how each layer realizes it. Section 13 holds the instances on record, each with its source. Section 14 places it in the field.

---

## 1. What the ontology is

The meta-law defines $Z^* = \mathcal W/{\sim_{\mathcal Q,\mathcal T}}$ for a world-system: worlds $W$, updates $U$ with $\mathrm{step}: W \times U \to W$, and queries $I$ with $\mathrm{obs}: I \times W \to Y$ ([`CanonicalRealization.lean`](../../s1-lab/formal/lean/S1/CanonicalRealization.lean)). The theorems hold for every world-system. The ontology says which one the desk lives in. It has three parts.

| Part | Holds | Answers |
|---|---|---|
| **Schema** | The types (the kinds of thing), the relations among them, the value types, and the invariants every world satisfies. | What does a world consist of, what happens to it, what can be asked of it? |
| **Interpretation** | For each type, the defining property that decides membership, and the criterion that decides when two descriptions denote one thing. | Which real things do the theorems speak about? |
| **Evidence relation** | For each hypothesis of each theorem, the statement, by which party, in which source version and passage, as of when, that establishes it. | What licenses applying a theorem here? |

The third part carries the weight. Each costly error on record is a correct theorem applied where a hypothesis was read from the wrong party: a payout cap of one read from a basket's shape where the terms admit nine, exclusivity read from a catalog flag, a fee read from a constant where the schedule sets it by series and by access.

The schema follows the world-system's own four parts: what persists ($W$, section 4), what happens ($U$, section 5), the values things take ($Y$, section 6), and what can be asked ($I$, section 9). With it in hand, the rest of the system has one statement each:

- A **world** is a filling of the schema at an instant, and a **history** is a world changing as things happen.
- The desk's **knowledge** is the pair $(\Gamma, K)$: the histories it has yet to exclude, and its beliefs over them, each statement carrying its evidence.
- **Reading** fills the schema from sources. The **exact core** evaluates queries over what reading filled.
- $Z^*$ is the quotient of histories by equal law of the bankroll under every policy and every continuation.
- A venue, an instrument, an account, a rail is a set of rows.

One schema is shared by the Lean, the Python, storage, the reader's questions, and prose.

## 2. The conditions, and the rule that selects among faithful ontologies

Four conditions come from the meta-law.

1. **Quotient.** A type, a relation, or a value belongs when a theorem's hypothesis or a cash mechanism reads it. Ticker spellings, brands, wire formats, catalog taxonomies, and module boundaries are gauge and live in codecs.
2. **Equivariance.** Everything that happens has a defined effect on the world. A new venue, instrument form, source, rail, or account enters as rows, and the schema stays as it is. A closed enumeration of venues is the object `nonEquivariantFailsOnUpdate` describes: it answers every present query and has zero transitions to the next venue.
3. **Positive MECE.** Each type is defined by what its members are, so a new thing classifies itself. Each form of indeterminacy is a value of its own type.
4. **Terminal.** The schema reads the same from any set of venues, accounts, balances, and days.

Two schemas can satisfy all four, answer every query alike, and still divide the world differently. The meta-law's remaining clause selects among them:

> **Take the finest cut in which each part is moved by one mechanism and set by one party.**

Three proved results say what the finest cut buys ([`CanonicalRealization.lean`](../../s1-lab/formal/lean/S1/CanonicalRealization.lean), sections 4 and 5):

- A local change in the world changes one part. In coordinates that mix mechanisms, a local intervention moves every coordinate (`obliqueCoordinatesSpreadLocalUpdate`).
- Each part is established on its own evidence. Coupling between coordinates strictly inflates the variance bound of each (`fisherSchurComplementStrict`).
- Each fact is carried once. Total correlation among the parts is zero exactly for a product (`watanabeTotalCorrelationNonneg`).

Two consequences are checked against every choice in this document. The next instance takes the fewest rows, because independent mechanisms are how the domain itself makes new things. And every seam where one party's statement and another's can come apart is a part of its own, so each gap is a row the desk can price. The field's names break ties: where a practitioner's word names one mechanism, the schema uses it, and where it names a bundle (an exchange as a kind of company, margin as one number, a catalog's event), the schema cuts by mechanism and the word names the bundle.

**The rule selects one cut** ([`Ontology.lean`](../lean/SemArb/Ontology.lean)). Attribute each move of the world to the mechanism that makes it. Then, for every world-system:

- The part a mechanism moves exists and is the finest reading that mechanism alone can change: every such reading is computed from it, in exactly one way (`ownPart_finest`). Any other reading with that property identifies exactly the same worlds (`finest_part_unique`).
- A cut that determines the world with one writer per reading exists only when the mechanisms are independent (`independent_of_faithful_cut`). A move then changes its own mechanism's part and that part alone (`move_changes_exactly_own_part`).
- A coarser cut is worse: merging the parts of two active mechanisms gives a reading with two writers (`merged_parts_have_two_writers`). One fact with two writers admits zero such cuts (`two_writers_of_one_fact_not_independent`).

For a world of this schema held as a tape, with one log per term exercised and per quantity moved, the logs are that cut: each is moved by its own mechanism alone, together they determine the world, and every reading one mechanism alone moves is computed from its log (`schema_cut_is_best`).

Given to these theorems: the attribution. Which term each occurrence exercises is a relation of the world (invariant 2), established by sources and held in the register. Open: for a world-system stated with zero attribution, whether a finest independent attribution is unique. The schema rests on the recorded attribution alone.

## 3. The generating query

The score is the growth of one reconciled bankroll, so every admissible query factors through one: **the law of the desk's balances through time under a policy.** Unfolding that sentence generates the schema.

A balance changes by a **posting**, an entry made by the **keeper** of an **account**. A posting performs a **term** of an **agreement** among **parties**, and a **source** states the term. The term's amount is a function of what happens: **reports** and **determinations** of **quantities**, **trades** on **listings** of **instruments**, and acts of parties holding powers. The desk's own **actions** are bounded by what its accounts, **routes**, **pools**, and rules of conduct admit. The desk acts on what it knows as of an instant, and what it knows arrives as **records**.

Read back, the sentence gives five mechanisms, and the cut follows them:

| Part | Holds | Moved by |
|---|---|---|
| Normative | Parties, sources, agreements, terms | Issuers of sources and holders of powers |
| Factual | Quantities and their values | The world |
| Financial state | Instruments, listings, interest, accounts, balances | Matching on venues and entries by keepers |
| Agency | Orders, transfers, the policy | The desk |
| Epistemic | Records, constraints, laws, certificates | Arrival, reading, and proof |

This is $z_t = E_\theta(D_t, \Gamma_t, \mathcal B_t)$ with the desk's account, stated as types: $D_t$ is the normative part, $\mathcal B_t$ the financial state, and $\Gamma_t$ the epistemic part over both.

## 4. What persists

### 4.1 Primitive types

Law is the domain's own generator: every venue, account, and instrument that exists was made by parties entering agreements under sources. So the primitives are the legal core and the two things it refers to.

| Type | What it is | One thing when | Read by |
|---|---|---|---|
| **Party** | A **legal person** (a natural person or an entity that holds rights and owes duties) or a **mechanism** (a procedure whose behavior a source fixes: a ledger program, a matching engine, an oracle protocol, a vote). | A legal person is itself, with its LEI (ISO 17442) or registry number as an identifier asserted for it. A mechanism is its governing source and its deployment. | Every term relates two parties. A legal person has discretion and answers at law. A mechanism has its code. Credit, finality, and review differ accordingly. |
| **Source**, **source version**, **passage** | A source is a document, record series, or program with one issuer: statute, regulation, order, rulebook, contract specification, fee schedule, notice, filing, agreement, data release, report, program code. A version is its exact bytes with a publication instant and an effective interval. A passage is an addressable span of a version. | A version is its SHA-256. A source is its issuer and lineage of versions. A passage is its version and span. | `s1_derivation_stratum_and_trace_sound`, `joint_scope_evidence_as_of`, `bidirectionalClosureExact`, `singlePassCommunicationLowerBound`. |
| **Agreement** | A legal relationship among parties, each in a role the agreement names, constituted by sources: a membership, an account, a clearing relationship, a listing, a licence, a registration, a vendor contract, a transferable contract. UFO calls it a relator and FIBO a contract. | Parties, constituting source, effective interval. | Every defined type of section 4.2 is an agreement or a path of agreements. |
| **Term** | One legal relation an agreement creates between two of its roles, with the passage that states it. Hohfeld's four pairs classify it: right and duty (a payment, a rule of conduct), permission (eligibility to trade a listing), power and subjection (to determine, amend, halt, bust, liquidate, admit an order), immunity (finality of settlement, segregation of customer funds). | Agreement and passage. | Payment duties are the cash mechanisms of section 7. Conduct duties and permissions bound the admissible action set (`disjoint_rfq_exit_partition_preserves_coverage`). Powers are exercised in the determinations of section 5. |
| **Quantity** | Something that is the case in the world and takes a value on a clock: a temperature, a score, a price, a count of votes, whether an event occurred. Metrology calls it the measurand. | Every admissible world gives equal values. | $\Omega$ is the set of joint paths of the quantities, reports, and determinations of a scope. `answers` in [`S1/Relations.lean`](../../s1-lab/formal/lean/S1/Relations.lean) is the image of the worlds that rules and facts both admit. |
| **Asset** | What a balance is an amount of: a currency (ISO 4217), a token of an issuer (ISO 24165), or an instrument. | Issuer or obligor, and unit. Where a balance sits belongs to its account. | `TreasuryState`, collateral eligibility and haircuts, conversion on rails. |

### 4.2 Defined types

Each of these is defined by a property over the primitives, and is named because theorems read it and sources speak of it. Its facts are stored once, as agreements and terms.

| Type | Defined as | One thing when | Read by |
|---|---|---|---|
| **Instrument** | A transferable agreement with one obligor under one specification, so that opposite holdings offset. Its meaning is a claim (section 6). | Obligor and specification. ISIN, CFI (ISO 10962), UPI (ISO 4914), and venue symbols are identifiers asserted for it. | Positions are balances in instruments. `safe_to_unwind_long_iff`, `InventoryLot`. |
| **Venue** | The trading rules of one rulebook: the terms that give admitted parties permission to trade listings by its protocols. | The rulebook. Its MIC (ISO 10383) is an identifier where assigned. | Protocols, fee terms, and rules of conduct are passages of it. |
| **Protocol** | A procedure a rulebook fixes for turning interest into trades: messages, a priority rule, timers, and an atomicity rule. Central limit order book, request for quote, auction, and negotiated block are named points. | Rulebook and passage. | `PhysicalQueueKernel`, `optimal_rfq_markup_inverse_hazard_global`, and the atomic complex-order mode of `DatedInstrument`. |
| **Listing** | The agreement by which a venue admits an instrument to trading, with its tick, minimum quantity, hours, protocols, limits, and fee class. | Venue and instrument over an interval. | The book cost $C_{\mathcal B}(w)$, fill plans within level capacity, lot quantization. |
| **Interest** | A standing offer or request under a protocol: side, price, quantity, conditions, lifetime, addressees. An offer gives its addressees the power to form a trade. A resting level and a quote are offers, and a request for quote invites them. The book of a listing at an instant is its visible interest. | Protocol, listing, and the venue's identifier or price level. | `FillCoupledLevel` carries every form of it as depth, sign, price, payoff, and fill law. `OrderBookLadder`, `DealershipClaim`. |
| **Account** | An agreement under which one party, the keeper, records and pays the balances of another, the holder. | The agreement. | The bankroll is the sum of balances over the desk's accounts. [`ExecutionLedger`](../semarb/live/execution_state.py) ties each one out. |
| **Pool** | The balances and working orders, of one or more accounts, that one admission rule and one maintenance rule apply to (section 7). | Keeper and the two rules. | The index $V$ of `lockup : V → ℝ` and the budgets $B_v$ in `unified_nonAtomic_collateral_strong_duality`, the funding states of `SemiMarkovModel`, eligibility in `capacityMap_unique_fixed_point_and_upper_bound`. |
| **Route** | A path of agreements from an account to a listing and back as cleared trades: the account, carrying agreements, the venue membership, the clearing relationship. | The ordered agreements. | The fee of a fill, the rules of the pool, amount precision, admissible order forms, and the pass-through of contract flows are read along the route. |
| **Rail** | An agreement or mechanism under which an amount of an asset moves between two accounts or converts into another asset, with a fee, a latency law, limits, holds, and finality. | Endpoints, asset, and terms. | `TreasuryState`, `EscrowStatus`, `physical_bridge_shadow_profitable_iff`, `endogenous_transfer_wedge_iff`. |
| **Order**, **transfer** | The thing an action of the desk creates at a venue or on a rail, with a lifecycle. FIX `OrdStatus` names an order's states. A transfer is initiated, in transit, settled, or returned. | The counterparty's identifier, bound to the action's key. | `PendingOrder`, `FillInterval`, `jointCashInventory_min_exact`, `treasury_initiate_idempotent`. |

**Role names are derived.** Each is the party that holds a stated term.

| Name | Is the party that |
|---|---|
| Operator of a venue | issues its rulebook |
| Central counterparty or issuer of an instrument | owes its payment duties |
| Keeper, holder of an account | records and pays the balances; is owed them |
| Carrying intermediary | keeps an account on a route between the holder and the central counterparty |
| Publisher | makes a report |
| Determiner | holds the power a determination exercises |

One party holds as many of these as it has functions. Exchange, clearing house, broker, market maker, and regulator are words for holders of particular terms.

**State.** Three relations change as things happen: the balance of an account in an asset (a position is a balance in an instrument), the encumbrance on it, and the lifecycle state of an order, a transfer, an interest, a listing, and an agreement.

## 5. What happens

Each occurrence happens once, has participants and a source instant, and moves one part of the world. Three kinds result, each with its own proved algebra ([`WorkspaceDynamics.lean`](../../s1-lab/formal/lean/S1/WorkspaceDynamics.lean)).

| Kind | Algebra | Occurrences |
|---|---|---|
| **The world changed** | Time-indexed update (`kmOnticUpdatePreventsTimeContradiction`) | A **report**: a publisher states a value of a quantity, and may revise it by a later report. A **determination**: a party exercises a power, fixing the value a claim pays on, or halting, amending, busting, liquidating. A **trade**: a match under a protocol, with its print (the public record) and its fills (its allocation to orders). A **posting**: a keeper changes a balance or an encumbrance, with the occurrence that caused it and the term it performs. A **transition**: an order, transfer, interest, or listing changes lifecycle state. An **action**: the desk acts. |
| **A rule changed** | Revision with invalidation along rule dependencies only (`ruleRevisionSelectiveInvalidation`) | A source version is issued, takes effect, or is withdrawn. An agreement begins or ends. |
| **The desk learned** | Monotone expansion (`agmExpansionMonotone`) | A record arrives. A read completes. A proof or a counterexample returns. A tie-out closes. |

**Quantity, report, determination are three links.** A temperature is set by the world. The agency's printed figure is set by the agency. The value a contract pays on is set by the party its terms empower, under its review rules. A claim's terms read determinations, a world is a path of all three, and the statements "the report equals the quantity" and "the determination follows the report" are hypotheses with their own evidence (section 11).

**An action is one act of the desk,** with a key under which it takes effect once: place, amend, or cancel an order; quote or accept; transfer; exercise; read; inquire; acquire a source; compute; train. All of them are valued under one objective, and `funded_voi_equals_expected_bregman_le_mi` values the informational ones in the units of the trades.

Every occurrence of the first two kinds reaches the desk as a record after a latency, so each has a source instant and a receipt instant.

## 6. Values

A value is identified by its content. It has zero lifecycle of its own: when an instrument's terms are amended, the instrument persists and its claim is a new value.

| Value | What it is | Read by |
|---|---|---|
| **Claim** | The cash meaning of a set of terms: for each world, the set of flow schedules the terms admit between obligor and holder, per unit, $\mathcal C : \Omega \rightrightarrows \mathrm{Flows}$. Two instruments carry one claim when their correspondences agree on every admissible world under every continuation. | `ContractSpec`, `PayoutInterval`, `theorem_10_5_clash_superhedging_duality`, `pricingDistinguishesSameTag`. |
| **Flow schedule** | A finite map from (instant, asset) to a signed rational amount. | Dated funding in `dated_calendar_funded_npv_sound`, collateral lock and release in `CollateralFillLevel`. |
| **Amount expression** | An expression over named inputs: constants, sums, products, quotients, the least and the greatest of two, a case on a comparison, and rounding to a multiple of a quantum, down, up, or to the nearest (`Expr`, `Expr.eval`). It writes a fee, a carry rate, a requirement, and the flows of a claim where the terms are exact. Rounding up charges at least the amount, and rounding down pays at most it (`Rounding.up_covers`, `Rounding.down_within`). Open: aggregation over a stated scope, which the first term that accumulates across the fills of an order brings, and dimensions on the inputs. | Every payment term of section 7. |
| **Policy** | A plan of actions contingent on what happens next. | The sequence form of `sequence_form_strong_duality`. |
| **Scope** | The instruments, quantities, source versions, and listing versions a statement or certificate covers. The state originates scopes, and a bound speaks for its scope. | `joint_scope_evidence_as_of`, $L_S \le V^*_{t,S} \le U_S$. |
| **Certificate** | A proof object the exact core checks for a scope: a lower bound with its portfolio and fills, an upper bound with its measure, a bracket, or a counterexample world. | `primal_dual_bracket_sound`, the certificates of [`mathematics.md`](mathematics.md). |
| **Amount, instant** | An exact rational with a dimension (asset, count, time, probability, and their ratios). An instant on a named clock. | Exact rational checking throughout the core. |

**A world is a path.** $\omega$ assigns each quantity, report, and determination of a scope its values over time, so barriers, funding, revisions, and exercise are native. The correspondence is set-valued exactly where the terms are: silence, clash, and a party's discretion each widen it by their own rule. Claims compose by an algebra: pay an asset, scale by a quantity, condition on a predicate, sum, product, and choice by the holder or by a determiner. A binary event contract, a scalar contract, a combination of legs, an option, a perpetual future, and a coupon stream are named points of it.

**The core's matrix is one discretization.** The matrix of worlds by contracts that the exact core prices is a finite partition of path space on whose cells every completion in scope is constant or interval-valued. `rowMaskCriterion` in [`S1/Settlement.lean`](../../s1-lab/formal/lean/S1/Settlement.lean) gives the condition for a partition to be exact: every admissible world in a cell agrees on every fact the scope reads.

**What is unknown fixes the type of the value.**

| What is unknown | Value | Declared in |
|---|---|---|
| Which admissible world obtains | The credal pair $(\Gamma, K)$, retained whole and nonconvex | `supportReconstructLosesCredalStructure` |
| A quantity, to a set or a distribution band | Random set, p-box | `randomSetPushforwardExact`, `credal_pbox_settlement_short_basket_floor` |
| What silent terms decide | The gap verdict of `N4`, mapped by the venue's dispute rule | `VenueDisputeMap` in [`Epistemic.lean`](../lean/SemArb/Epistemic.lean) |
| What clashing terms decide | The rule-clash verdict of `N4` | `kFactVsKRuleOverrideSeparation` |
| What a determiner with discretion will pay | The dispute band of `PayoutInterval` | `prop_10_3_post_V5_strict_widening` |
| Whether facts are jointly possible | The empty world set, kept apart from a rule clash | `kFactVsKRuleOverrideSeparation` |
| How much of the desk's own order has filled | `FillInterval` | `jointCashInventory_min_exact` |

## 7. The cash equation

For every account and asset, the balance at an instant is the opening balance plus the postings up to it. Every posting performs exactly one term, evaluated on the occurrence that caused it. The payment terms on record, by the occurrence that triggers them:

| Triggered by | Term | The amount is a function of |
|---|---|---|
| A trade | Consideration | Price, quantity, multiplier |
| A trade or another service event | Fee, rebate, incentive | The event, liquidity role, period volume, rounding rule |
| A determination, or an instant on a clock | Contract flow: settlement, coupon, funding, variation, exercise | The claim |
| An instant on a clock, on a balance | Carry: interest, borrow cost | Balance, rate, time |
| A transfer's transition | Transfer, with its fee | The rail's terms |
| An exercise of a power | Adjustment: bust, correction, liquidation, levy | The determination |

**Funding is two rules on the pool.**

- The **admission rule** is the keeper's check before it accepts an action: a predicate on the pool's state and the proposed action. An order's standalone need, credit for the relief a fill would bring, and eligibility by the event that released the collateral are all cases of it.
- The **maintenance rule** is what the standing balances and orders require, with the keeper's power to liquidate when it is breached.

One number per pool, free balance equal to collateral less requirement, is the case where admission asks that the requirement after the fill fit within the collateral.

Three properties hold of every term.

- **A fee, a rule, and a rate are rows.** Each is an amount expression or a predicate with its passage. A fee that varies by series, by liquidity role, and by access is rows of terms on the route.
- **A keeper's statement is constitutive.** The balance, fee, admission, and settlement value a keeper states are the facts. The desk's expression is a prediction of them, and the **tie-out**, computing each posting from its term and comparing it with the keeper's entry, is the standing test of every term the desk holds.
- **A rule has three sources, in order of authority.** The keeper's own answer for a stated hypothetical action, the published rule as an expression, and the form a theorem uses (for maintenance, $M_{\mathcal Y}(q) = \max_{y \in \mathcal Y}[-q^\top y]_+$), which applies once the keeper's rule establishes that form.

## 8. The epistemic layer

Sections 4 to 7 are what there is. Everything the desk holds about it arrives as records and is held as statements.

A **record** is bytes received from one origin over one channel, with four instants: the source's, receipt on the desk's monotonic clock, receipt on its wall clock, and availability to decisions. The tape is the ordered set of records and the one primary store. Every other table is a fold of it.

The desk's knowledge is the pair $(\Gamma, K)$, and each half has its own kind of statement.

| Statement | Does | Carries | Standard |
|---|---|---|---|
| **Constraint** | Restricts $\Gamma$: it excludes worlds. | A proposition of the schema, its stratum, its force, its evidence (source versions, passages, read trace), a valid interval, a known-at instant, and a scope. | Established positively, so it holds under every compatible extension of the world (`positiveResolutionExtensionInvariant`). Where a reading leaves alternatives, all of them stay in $\Gamma$. |
| **Law** | Shapes $K$: it weights the worlds $\Gamma$ keeps. | A credal belief over a scope, with its calibration evidence: the records it was fitted on, and its out-of-sample scoring and coverage. | As wide as its evidence, narrowing as calibration is established (`eprocess_implies_empirical_kl_ball`). |

A surplus is **certified** when every hypothesis it rests on is a constraint, and **risk-budgeted** when it also rests on a law.

**Stratum.** Five strata order what a constraint rests on, and information flows upward only ([`WorkspaceProvenance.lean`](../../s1-lab/formal/lean/S1/WorkspaceProvenance.lean), `stratumLe_order`, `workspaceViewNonInterference`): a record of a fact, a declaration of a rule, a definitional equality, a normative consequence, and a query hypothesis. A query hypothesis stays inside the question that assumed it.

**Force.** On the two primary strata, a statement is either constitutive or reportive.

| | Constitutive: stating it makes it so | Reportive: it describes what was made elsewhere |
|---|---|---|
| A record of a fact | A keeper's balance, a fill, a determination of settlement | A measurement, a print relayed by a vendor, a news report |
| A declaration of a rule | The rulebook, the contract specification, the fee schedule | A help page, a catalog field, a summary of the terms |

A constitutive statement is revised by its party or the review path its terms name. A reportive one is revised by a later or better-placed report. A consequence is revised by any change to a premise. A catalog's exclusivity flag is reportive, the contract terms are constitutive of the payoff, and the central counterparty's rule is constitutive of the collateral: three statements, three parties.

**Time.** Every statement has a valid interval (when it holds in the world) and a known-at instant (when the desk held it). Decisions read the world as of their instant on both.

**Identity is a judgment.** An identifier is a statement that a string denotes a thing, with its registry as origin. That two positions are one instrument is constitutive: the central counterparty offsets them. That two instruments carry one claim is a consequence of reading both.

**A relation among claims is a bound on a joint image.** For instruments with claims $\mathcal C_1, \dots, \mathcal C_n$ in a scope, the joint image is $J = \{(y_1, \dots, y_n) : \omega \in \Gamma,\ y_i \in \mathcal C_i(\omega)\}$. A constraint $J \subseteq R$ is read by the exact core through the support function of $R$. Equality, dominance, exclusivity, exhaustiveness, entailment with a shortfall, a cardinality cap, and a pro-rata tie are named sets $R$. A set that has yet to be named enters the same way.

## 9. What can be asked

Queries are generated by the schema. For every relation, its value at an instant. For every invariant, whether an instance holds. For a set of instruments, bounds on their joint image. For a policy from a state, the law of balances through time, with its factors: the completion of a portfolio in a world, the cost of a fill plan on a book, the fee of a fill on a route, admission and maintenance in a pool through an execution prefix, the fill law of an order, and the value of a continuation.

The questions form a language, open in the same way the schema's fillings are. Reading answers them from sources as constraints and laws, and the exact core evaluates the policy query over the answers. The learned state is typed at its boundary alone: records and occurrences enter, typed reads and actions leave, and inside it the representation is free. Equivariance and faithfulness in the realization contract of [`mathematics.md`](mathematics.md) are stated over these occurrences and these queries.

## 10. Invariants

Every world satisfies these, and each is a standing test on recorded data.

1. **Conservation.** A balance is its opening value plus its postings: a posting changes one balance by its amount and leaves every other as it was (`balance_cons_hit`, `balance_cons_other`). A transfer debits one account, sits in transit under its key, and credits the other on settlement (`treasury_initiate_conservation`, `treasury_settle_conservation`).
2. **One term per posting.** Each posting's amount is the evaluation of one term on its causing occurrence. When that holds of a log, the balance the keeper holds is the balance the desk computes from terms (`balance_eq_predicted_of_tiesOut`). The tie-out is this invariant applied to an account.
3. **Funding at every prefix.** Every action of a policy passes its pool's admission rule at its prefix, and the maintenance rule holds after it, in every admissible continuation. Every prefix of a funded plan is funded (`funded_prefix`, `prefix_cash_feasibility_under_partial_release`).
4. **Fungibility.** Opposite holdings offset within one instrument. Relief across instruments is a rule of the pool.
5. **Version binding.** A statement or certificate holds for the source versions and listing versions in its read trace, empty lookups included (`constraint_version_binding`, `s1_derivation_stratum_and_trace_sound`, `emptyGovernanceReadDetectsNewRule`).
6. **Upward flow.** A statement of a higher stratum leaves every lower stratum as it was (`Stratum.no_flow_down`; `corpusToRecordBreaksNoReversal` is the counterexample for the reverse direction).
7. **As-of.** A decision at an instant reads records available at or before it (`joint_scope_evidence_as_of`).
8. **Replay.** Folding the tape reproduces the world, so advancing the state by an occurrence agrees with rebuilding it from the extended tape. This is equivariance on recorded data.

## 11. The hypothesis register

The register is the evidence relation as data: one row per hypothesis of each exported theorem in [`lean/SemArb/`](../lean/SemArb/), giving the proposition in the schema's terms, the stratum and force that establish it, and the statements that currently do. A test holds every exported theorem to its rows. The families below are the first entries.

| Theorem | Hypothesis | Established by |
|---|---|---|
| Every discretization that pays on a quantity | The report equals the quantity, and the determination follows the report | The terms' passages on source error, revision, and review. Where they leave room, the gap stays in the completion as a set. |
| `theorem_10_5_clash_superhedging_duality` | Each contract's rule, dispute map, and dispute band | The contract specification and the venue's dispute procedure, constitutive declarations |
| `topk_cvar_strong_duality_exact` | The joint payout of the listing set is at most $k$ | A normative consequence of the terms of every listing in the set, tie and multi-winner clauses included |
| `prorata_tie_preserves_unit_payout_cap` | The terms divide one unit pro rata among tied winners | The passage of the specification that says so |
| `mutually_exclusive_margin_exact`, `directional_ladder_margin_exact` | The maintenance rule recognizes the stated settlement family (`SettlementFamilyMaintenance`) | The central counterparty's collateral rule, constitutive |
| `tranche_chunked_recycling_breakthrough`, `capacityMap_unique_fixed_point_and_upper_bound` | The admission rule checks an order's standalone need (`PrefillAdmission`), and eligibility follows the originating event (`OriginatingEventRule`) | The keeper's collateral-return rule, constitutive |
| `unified_nonAtomic_collateral_strong_duality` | The pools admit a plan exactly when its charge fits each budget (`LinearAdmission`), with the lockup of each level, the budgets, and the family of execution laws | The pool's rules, the keeper's balances, and a law fitted on the desk's own action records |
| `jointCashInventory_min_exact` | The fill interval of each pending order | The venue's order and fill records, constitutive |
| `physical_bridge_shadow_profitable_iff` | The rail's proportional fee, fixed fee, and latency | The rail's terms, and a law fitted on the desk's settled transfers |
| `dated_calendar_funded_npv_sound` | The settlement instants, the nesting of the two events, the reinvestment rate | Timing terms, a constraint on the joint image, carry terms |
| `disjoint_rfq_exit_partition_preserves_coverage` | The partition of an owned lot, and the conduct rule it satisfies | The desk's ledger and the rulebook passage |
| `s1_derivation_stratum_and_trace_sound` | A public stratum, matching digests, covered versions (`Constraint.holdsFor`) | Record clocks and content hashes |
| Fee of a fill (a mechanism awaiting its theorem) | The fee term on the route, with its rounding | The fee schedule's passage for the series, and the account's access class |

## 12. Realization and conformance

| Layer | Realization |
|---|---|
| Lean | The schema's source. [`Ontology.lean`](../lean/SemArb/Ontology.lean) declares the primitive types and relations as one structure (a world at an instant is a term of it), the defined types, the derived role names, amount expressions with their evaluator, the payload of each occurrence, and the two kinds of statement. It proves the selection theorem of section 2 and the invariants of section 10. [`OntologyBindings.lean`](../lean/SemArb/OntologyBindings.lean) states each bound pillar's hypothesis on the schema. |
| Export | [`export_schema.py`](../lean/tools/export_schema.py) has Lean print its own declarations, each type as a tree read off the term, and evaluate `Occurrence.change`, `Stratum.flowsTo`, and `Expr.eval` on finite inputs, into [`ontology_schema.json`](../tests/fixtures/ontology_schema.json). |
| Python | [`semarb/ontology`](../semarb/ontology/) holds one immutable record per type, and the expression evaluator. [`test_ontology_schema.py`](../tests/test_ontology_schema.py) holds every class to Lean's printout, field by field, and the evaluator to 440 values Lean computed. Storage, codecs, the exact core, and `semarb/latent` take the package up with the market-structure replacement. |
| Storage | The tape of records, the statements folded from it, and one ledger of postings. |
| Codecs | One per channel, turning wire bytes into records and statements. A codec carries zero semantics: fees, pool rules, and protocol behavior are terms it loads. |
| Reader | Its questions are propositions of the schema, and its answers are constraints and laws with a read trace. |
| Prose | The names in this document. |

**Proved for each decision.** Each alternative the specification turned down answers some world wrongly or carries a state that is zero worlds. Each theorem takes its mechanism as given (that a keeper checks an order before the fill, that a determiner may depart from a report), and the register's sources establish those.

| Statement | Declaration |
|---|---|
| One kind per party answers some world wrongly, and the schema holds one party under two terms | `one_kind_per_party_unfaithful`, `one_party_can_hold_two_terms` |
| A closed enumeration gives one state to two worlds that differ in the next instance | `closed_enumeration_merges_the_next_instance` |
| A role name stored beside its source has states that are zero worlds; derived, it is one fact | `stored_operator_has_states_that_are_no_world`, `operator_is_issuer` |
| A report and a determination held as one value answer some world wrongly | `one_observable_unfaithful` |
| Positions keyed by claim state the collateral wrongly | `claim_keyed_positions_cannot_state_collateral` |
| Whether a determiner has discretion is a fact about the party | `discretion_is_not_a_function_of_the_report` |
| One free-balance number admits an order the keeper refuses, and zero rules on the state after a fill reproduce admission | `scalar_rule_admits_what_the_keeper_rejects`, `no_rule_on_the_state_after_reproduces_admission` |
| $\Gamma$ and $K$ are two parts, and each is free of the other | `admitted_worlds_are_not_a_function_of_the_law`, `law_is_not_a_function_of_the_admitted_worlds` |

All of them rest on the standard axioms alone, with zero `sorryAx` (audited 2026-12-06).

**Bindings.** A binding names the form of rule a theorem assumes as a property of the world's own rule, and restates the theorem on it, so the hypothesis is one statement the register holds evidence for. Six are in place, for the four pillars the market-structure replacement reads.

| Pillar | The form of rule the theorem assumes | Binding |
|---|---|---|
| `CollateralNetwork` | The pools admit a plan exactly when its charge fits each pool's budget | `LinearAdmission`, `collateral_duality_under_linear_admission` |
| `CollateralNetwork` | Transfer keys are action keys, and the treasury's nodes are pools | `transferStateOf`, `transfer_takes_effect_once` |
| `FundedGrowth` | Maintenance is the worst settlement liability over a family the keeper recognizes | `SettlementFamilyMaintenance`, `maintenance_of_exclusive_shorts` |
| `FundedGrowth` | Admission is an order's standalone need against cash | `PrefillAdmission`, `tranches_admitted_single_shot_refused` |
| `CapacityComboVoI` | A funded state has nonnegative eligibility by originating event | `OriginatingEventRule`, `capacity_under_originating_event_rule` |
| `PublicationSeam` | A constraint holds while its stratum is public, its trace replies as it did, and the active versions are in its scope | `Constraint.holdsFor`, `constraint_version_binding` |

The five strata are one declaration: the seam's `S1ProvenanceStratum` is `Ontology.Stratum`. The other twelve pillar modules are open rows of the register, linked to the schema by comment.

**Conformance checks.**

- Every type and relation is cited by a register row or a term of section 7, and every exported theorem has its register rows.
- A venue fixture new to the code loads, prices, and replays with changes confined to its codec and its rows.
- Each account ties out: every keeper posting is reproduced from one term.
- Folding the tape reproduces every derived table.
- Each fact the desk holds is stored as a constraint or a law, with its evidence and both times.
- Each derived role name and each defined type is computed from agreements and terms, and stored in one place.
- Branching on the identity of a venue, a party, or a category occurs in codecs alone.

**What it takes the place of.** The consolidation covers the types above wherever they appear. Result types of computations (solver telemetry, certificate payloads, reports) are values and stay with their computations. Modules the native reader replaces are replaced at that cutover.

| Today | Becomes |
|---|---|
| `VenueKind`, `CollateralMode`, `VenueFeeSchedule`, `margin_structure`, `clearing_structure`, `collateral_return_type` ([`dated_filtration.py`](../semarb/dynamic/dated_filtration.py), [`models.py`](../semarb/universe/models.py)) | Agreements and terms: venue, route, pool, with fee terms and the two pool rules as rows |
| `Instrument`, `DatedInstrument`, `SeamContract`, `UniversalMarket`, `ContractProgram`, `CompiledContract`, `SubBasketMarketInput` | Instrument, listing, claim, and the discretization of a scope |
| The eight order types across `growth` and `live` | Action, order, and constraints about an order's state |
| Two types named `Settlement` | A determination, and the completion it fixes |
| `UniversalEvent.mutually_exclusive` | A reportive statement by the operator, a constraint on a joint image, and a pool rule, each with its own evidence |
| `EntailmentEdge`, `CardinalityBound`, `SettlementBound` | Constraints on a joint image |

## 13. Instances on record

Each column is one set of rows. Cells marked open await a reading from the primary source named.

| | Kalshi | Polymarket US | ForecastEx | US listed options |
|---|---|---|---|---|
| Rulebook's issuer | KalshiEX LLC, a designated contract market | QCX LLC d/b/a Polymarket US, a designated contract market | ForecastEx LLC, a designated contract market | Each options exchange |
| Obligor of the instruments | Kalshi Klear LLC. The rulebook lets the exchange designate a clearing house per contract. | QC Clearing LLC d/b/a Polymarket Clearing | ForecastEx LLC, the same party under a second term | The Options Clearing Corporation, the sole clearing agency for equity options listed on national securities exchanges |
| Routes | Self-clearing member, or customer of an FCM member, directly or through an introducing broker | Direct access participant and direct clearing member, or through an FCM clearing member | Customer of an FCM member. Members also hold proprietary accounts. | Customer of a broker that is a clearing member |
| Balances admitted | Open: the netting rule for the two sides of a market, from the Klear rulebook | Long and short. The rulebook's purchaser holds the long. | Every participant is a buyer. A question has two complementary contracts, and holding both closes the position for one dollar. | Long and short. A multiply listed class is one instrument, fungible across its listings. |
| Claim | Binary and scalar contracts. A scalar contract can pay both sides. | Binary contracts and combinations of legs | One dollar to the correct contract at settlement | Payoff on exercise, at the holder's choice for American style |
| Quantity, report, determination | Open: per contract specification. The rulebook's terms are the underlying and its expiration value. | Open | Reports by named agencies. The determination is the exchange's. | The underlying's price, and the clearing agency's exercise procedures |
| Fee terms | By series: fee type and multiplier, a maker fee on designated series, and amount precision set by the route | Open: the current schedule, from the venue's own page | One cent per contract to each side at execution | Open |
| Carry | Open | Open | A monthly incentive coupon on each day's closing value: the clearinghouse passes the earnings on collateral to members, and a member may share them with its customers | Per the broker's terms |
| Pool rules | Fully cash collateralized in the rulebook of 30 June 2025. The clearing order was amended on 15 April 2026 to cover futures, options on futures, and swaps; its effect on the rules is open. | Admission on an order's standalone need, with collateral return by originating event, as recorded in [`mathematics.md`](mathematics.md) | Fully collateralized, with recognition of positions that resolve to mutually exclusive outcomes | Per the clearing agency and the broker |
| Identifiers (MIC, LEI) | Open: from the ISO 10383 and GLEIF registries | Open | Open | Open |

Three forms test the schema's reach. Their rows state the form; each venue's own terms are open.

| | Perpetual future | On-chain market | Bilateral contract |
|---|---|---|---|
| Parties | A venue and a clearing house. Coinbase Derivatives, LLC is on record as clearing through Nodal Clear, an unaffiliated party. | The keeper of balances is a ledger program, and the determiner can be an oracle mechanism with a vote. Both are mechanisms. Polymarket International is the instance in the archive. | The two legal persons. The obligor is the counterparty itself. |
| Venue and protocol | Central limit order book | A program, or an order book operated beside the ledger | Negotiation. The agreement is the venue's whole content. |
| Claim | Funding flows on a clock from the path of mark and index, plus variation | Tokens redeemable on the oracle's determination | Whatever the confirmation states |
| Pool rules | Admission on initial margin, maintenance margin, and the keeper's power to liquidate | Full collateral in a token, held by the program | Per the credit support terms |
| What it tests | Path-dependent, dated, multi-asset flows | A role filled by a mechanism | Zero venue and zero central counterparty |

What the instances establish. One party holds two terms on ForecastEx, and two unaffiliated parties hold them on Coinbase Derivatives, so operator and central counterparty are two derived names. One instrument has many listings in listed options, so instrument and listing are two types. ForecastEx's coupon reaches a customer through the member's own terms, and Kalshi's amount precision depends on the access class, so contract flows and fees are read along the route.

Sources: [Kalshi Klear registration](https://www.cftc.gov/PressRoom/PressReleases/8957-24) · [KalshiEX rulebook](https://www.cftc.gov/filings/orgrules/rules07012525155.pdf) · [QCX designation](https://www.cftc.gov/IndustryOversight/IndustryFilings/TradingOrganizations/49571) · [Polymarket US rulebook](https://www.cftc.gov/filings/orgrules/rules03202641475.pdf) · [ForecastEx contracts](https://forecastex.com/about/how-forecast-contracts-work) · [ForecastEx FAQ](https://forecastex.com/faq) · [ForecastEx rulebook](https://www.cftc.gov/filings/orgrules/rules11122652290.pdf) · [OCC as sole clearing agency](https://www.sec.gov/files/rules/sro/occ/2026/34-106912.pdf) · [Designated contract markets, with clearing remarks](https://www.cftc.gov/IndustryOversight/IndustryFilings/TradingOrganizations?Status=Designated&Type=DCM). Kalshi's fee terms are sourced in the inventory of the [North Star](NORTH_STAR_AND_REALITY.md). The on-chain column is stated from general knowledge of the form and awaits a reading of that venue's own terms.

## 14. Lineage

The schema uses the field's results by name.

- **Contract algebra.** Peyton Jones, Eber, and Seward's combinators for composing contracts, and ACTUS, which defines a contract by its cash-flow algorithm over risk factors. FIBO's [Q3 2026 release](https://github.com/edmcouncil/fibo/releases/tag/master_2026Q3) carries the ACTUS vocabularies.
- **Lifecycle as state transition.** The FINOS Common Domain Model, [version 7.0](https://cdm.finos.org/docs/event-model), composes every business event from nine primitive operators on a trade state and keeps the lineage between states.
- **Parties, roles, and legal relations.** FIBO's parties in roles and its split of transferable from bilateral contracts. UFO's kinds, roles, and relators, and UFO-L's legal relators on Hohfeld's correlatives.
- **Measurement.** Metrology's separation of the measurand from a measurement result.
- **Orders and executions.** The FIX vocabulary for order state, execution reports, quotes, and quote requests.
- **Identifiers.** ISO 10383 (venues), 17442 (legal entities), 10962 and 4914 (instruments and products), 4217 and 24165 (currencies and tokens).
- **Time.** Bitemporal data: valid time and transaction time.

What this schema adds to them, on one search pass of the field: completions that are set-valued and credal, the determiner and its review path inside the meaning of a claim, an epistemic layer that separates what excludes a world from what weights one, the funding topology of pool, route, and rail, and a learned state held to the same schema.
