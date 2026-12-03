# Combinatorial Semantic Arbitrage — System & Architecture Specification (v1)

**Status:** Canonical Engineering Blueprint for Worker (`main`) & Adversarial Reviewer (`astra`)  
**Mathematical Grounding:** `combinatorial_semantic_arbitrage.tex` (Sections 2–10) & `FORMAL_FOUNDATIONS-v3.md` (Sections I–II)  
**Design Standard:** 100x Combinatorial Live Semantic Factor Graph — Zero incumbent 3-loop taxonomy, zero 1x workarounds, 1-to-1 mathematical isomorphism, and Lean 4 anchorable invariants.

---

## 1. System Manifesto & Theorem-to-Module Traceability

This architecture fuses two historically siloed systems into one unified **Propose–Verify–Span–Inquire–Execute** engine:
1. **Epistemic Compilation & Active Inquiry** (`FORMAL_FOUNDATIONS-v3.md`): Compiles heterogeneous natural-language rulebooks, corporate filings, and amendments into Z3-verified `RuleScope`s with Default-Bilattice normative conflict ($\mathsf{K}_{\text{rule}}$), 5-state McCarthy sequential partiality ($\mathcal{V}_5$), concolic prefill boundary verification, and $O(k + G^2)$ minimax batch inquiry.
2. **Combinatorial Market Spanning & Sound Execution** (`combinatorial_semantic_arbitrage.tex`): Embeds all live event binaries, perpetual swaps, and listed equity/index option chains (including Complex Order Books / COBs) into a single live Semantic Factor Graph, certifies multi-leg / cycle-level / rulebook-clash arbitrages via finite-depth Pennanen $C^*$ duality and treewidth-free Carathéodory column generation, and executes on 1-tick queues via Funded Credal Risk Budgets and dimensionless asynchronous E-SR toxicity guards.

### Exact Theorem-to-Module Traceability Matrix

| Formal Result | Target Module | Exact Invariant Enforced in Code |
|---|---|---|
| **Prop. 2.2 & Prop. 10.3** (Pre-Collapse $\mathcal{B}_3$ & $\mathsf{K}_{\text{fact}}$ vs. $\mathsf{K}_{\text{rule}}$) | `semarb/core/epistemic_algebra.py` | Evaluate venue dispute maps $\rho_i$ and payout hulls $\Phi_i$ strictly on `B3Subset` ($2^{\mathcal{B}_3}$) *before* any $\mathcal{V}_5$ collapse; never prune $\mathsf{K}_{\text{rule}}$ worlds as $\mathsf{K}_{\text{fact}}$; forbid Belnap $\land_t$. |
| **Thm. 2.4 & FF Thm. 1** (Galois Fact-Collapse & Standing `source`) | `semarb/engine/fact_ledger.py` | Monotonic bitmask restriction $\mathcal{M}_0 \cap \Delta(\mathsf{Sat}(F))$; strict separation from Bayesian conditioning; never apply $\triangleright$ to extractor silence. |
| **FF Thm. 2 & Thm. 3A–C** (`RuleScope` $\Phi_S$ & $O(m)$ XOR Revision) | `semarb/compiler/amendment_diff.py` | Alpha-rename every `source` and `equals` (incl. hybrid `equals+record`) across versions; pointwise XOR telescoping before $\exists y$; zero-call pruning on $\Gamma \land \Delta = \text{UNSAT}$. |
| **FF Thm. 4A** (Exact 5-State McCarthy $\mathcal{V}_5$ Congruence) | `semarb/core/epistemic_algebra.py` | Internal logical tree propagation preserves $\mathcal{V}_5 = \{\top, \bot, \mathsf{U}, \mathsf{D}, \mathsf{K}\}$, contiguous partial spans under `and`/`or`, and bitmask closure (`0/648` violations). |
| **Lem. 3.2, Thm. 3.3, Cor. 3.4 & FF Thm. 4B** (Vorob'ev Tree-LP & World-Conditioned LP) | `semarb/engine/vorobev_lp.py` | Exact junction-tree / homogenized world-conditioned LP (`bounds=(0, None)`); loopy pairwise relaxations strictly conservative. |
| **Lem. 4.2–4.3, Thm. 4.4, Cor. 4.5** (Finite-Depth Multi-Asset Pennanen $C^*$ Duality) | `semarb/engine/pennanen_duality.py` | Closed-form order-book conjugate $\varphi_i^*(p)$; COBs modeled as atomic instruments; complementary-slackness fill levels; zero Slater hacks. |
| **Lem. 9.1, Thm. 9.2–9.3, Cor. 9.4 & Thm. 10.5–10.8** (Contextual & Clash Column Generation) | `semarb/engine/colgen_separator.py` | Carathéodory-sparse $D$-row / $(n+1)$-world master LP (`bounds=(0, None)`), master column retention, clique-additive SMT/MIP pricing oracle, and latency-budgeted Any-Time Soundness Gate ($\pi_{\text{cert}} > 0$). |
| **Thm. 7.1–7.2** (Options Survival-Ladder Deconvolution & Spatial B&B) | `semarb/engine/options_ladder.py` | Calendar-time jump-invariant forward vol deconvolution (`deconvolve_calm_bg_vols`); 50-step American Snell guard; Lipschitz interval B&B with dyadic bound $K_{\max}(\varepsilon)$. |
| **FF Thm. 6–7** (Arbitrage-Decisive Early Stopping & Minimax Batching) | `semarb/engine/active_inquiry.py` | Whole-context $O(k + G^2)$ minimax scheduling with USD + latency-slippage batch costs; stops prefill reads the microsecond $\pi_{\text{cert}} > 0$ or $\Gamma$-dead. |
| **Thm. 8.1** (Zero-Hallucination Propose–Verify–Span Gate) | `semarb/compiler/verifier.py` | Local clique tables must satisfy $\Omega_k^{\text{ver}} \supseteq \operatorname{proj}_{C_k}(\Omega^{\text{true}})$; Z3 counterexamples prune/refine latent proposals; 0.2s concolic prefill grounding. |
| **Lem. 5.2, Thm. 5.3, Prop. 5.5** (Funded Credal Risk Budget & Queue Cancel Boundary) | `semarb/execution/passive_mm.py` | Worst-case equity invariant $E_t(W_t, q_t) \ge W_0 - B_0$ across single & simultaneous fills; hard clamp on $\mathcal{M}_{\text{adv}}$, budget-funded BBO on $\mathcal{M}_{\text{sym}}$ + factor-graph basis hedge; monotone cancel boundary $Q > Q^*(L, t)$. |
| **Thm. 6.2** (Funded Asynchronous E-SR Guard) | `semarb/execution/esr_monitor.py` | Dimensionless `DualESRMonitor` with non-anticipative refunds ($I_n = 0 \implies \Delta R = \Delta S = 0$), zero float64 underflow, ARL $\ge A$, and $O(\log A)$ delay on structural breaks & BBO depletion sweeps. |

---

## 2. Macro Architecture: Three Strictly Decoupled Planes

No plane may cross its isolation boundary or blur its clock domain.

```text
================================================================================
 PLANE A: ASYNC SEMANTIC DISCOVERY, COMPILATION & CONCOLIC VERIFICATION (Offline/Sec)
================================================================================
  [Live Corpora: Rulebooks, 8-Ks, Amendments, Perp/Option Specs]
        │
        ▼
  ┌───────────────────────────┐      Counterexamples ω* & Reconciliation Feedback
  │ Latent-Space Proposer     │ ◄──────────────────────────────────────────────┐
  │ (Unconstrained Explorer)  │   (NEVER touches execution or order routing)   │
  └─────────────┬─────────────┘                                                │
                │ Candidate Multi-Asset Subgraphs & RuleScope IR               │
                ▼                                                              │
  ┌───────────────────────────┐   0.2s Batched 0-Hop Prefill (groundhog-1)     │
  │ Rulebook Compiler + Z3    │ ◄──────────────────────────────────────────┐   │
  │ Verifier + Amendment Diff │   Concolic Boundary Witnesses W(P)         │   │
  └─────────────┬─────────────┘                                            │   │
                │ Atomic Publish: Signed VerifiedFactorGraphSnapshot       │   │
================╪==========================================================╪===╪
                ▼                                                          │   │
===========================================================================╪===╪
 PLANE B: HOT-PATH FACTOR-GRAPH PRICING, SEPARATION & ACTIVE INQUIRY (ms)  │   │
===========================================================================╪===╪
  ┌───────────────────────────┐       ┌────────────────────────────────┐   │   │
  │ Monotonic FactLedger      │──────►│ Active Epistemic Inquiry       │───┘   │
  │ (Galois Bitmasking)       │       │ O(k+G^2) Minimax Batcher       │       │
  └─────────────┬─────────────┘       │ + Arbitrage-Decisive Stop      │       │
                │ Surviving Worlds    └────────────────────────────────┘       │
                ▼                                                              │
  ┌────────────────────────────────────────────────────────────────────────┐   │
  │ Unified Multi-Regime Exact Solver Router (Performance Dispatch Only)   │   │
  │  ├─ Regime 1: Chordal Vorob'ev Tree-LP / World-Conditioned LP (V5)     │   │
  │  ├─ Regime 2: Finite-Depth Multi-Asset Pennanen C* Duality (Books+COB) │   │
  │  ├─ Regime 3: Treewidth-Free Contextual & Clash ColGen (Any-Time Gate) │   │
  │  └─ Regime 4: Options Survival-Ladder Deconv + Lipschitz Spatial B&B   │   │
  └─────────────┬──────────────────────────────────────────────────────────┘   │
                │ Certified ArbitrageBundle (π_cert > 0)                       │
                │ + CredalBands ([p_adv_lo, p_adv_hi], [p_sym_lo, p_sym_hi])   │
                │ + BasisHedgeVector (X - Y)                                   │
================╪==============================================================╪
                ▼                                                              │
===============================================================================╪
 PLANE C: DETERMINISTIC EXECUTION, 1-TICK QUEUE MAKING & E-SR GUARD (µs–ms)    │
===============================================================================╪
  ┌───────────────────────────┐   ┌────────────────────────────────────────┐   │
  │ 3-Clock Event Harness     │──►│ DualESRMonitor (Dimensionless E-SR)    │───┘
  │ (Market / Oracle / Wall)  │   │ - Semantic drift & BBO depletion sweep │
  │ + Pre-Fill Freshness Gate │   │ - Non-anticipative called-off refunds  │
  └─────────────┬─────────────┘   └──────────────────┬─────────────────────┘
                │                                    │ Instant Cancel / Halt
                ▼                                    ▼
  ┌───────────────────────────┐   ┌────────────────────────────────────────┐
  │ Multi-Leg Atomic Taker    │   │ Queue-Reactive Passive MM (1-Tick BBO) │
  │ (Fact-Collapse & Clash)   │   │ - Funded Credal Risk Budget E_t >= F_0 │
  │ (Complementary Slackness) │   │ - Monotone Cancel Boundary Q*(L, t)    │
  └───────────────────────────┘   └────────────────────────────────────────┘
```

### Hard Architectural Laws
1. **Zero LLM in the Execution Critical Path:** Plane A publishes immutable, cryptographically hashed `VerifiedFactorGraphSnapshot` artifacts. Plane B executes zero-LLM Z3/HiGHS/numba/C-extension math; the only neural calls permitted during live events are bounded, zero-decode 0.2s prefill probes (`groundhog-1`/`bison-1`) scheduled by `active_inquiry.py` strictly to update `FactLedger`.
2. **Performance Dispatch vs. Semantic Cutoffs:** Every threshold routing between Dense LP, Chordal Tree-LP, World-Conditioned LP, and Column Generation is strictly a *performance dispatch boundary* across mathematically identical exact algorithms. Exceeding a wall-clock or iteration budget MUST raise `SolverTimeout` / `EvidenceLimit` or trigger the certified `AnyTimeSoundnessGate` (`HOLD` if $\pi_{\text{cert}} \le 0$). Never degrade silently to an uncertified heuristic.
3. **No Incumbent Taxonomy:** Every tradeable asset (Kalshi binary, Polymarket/PMUS binary, Hyperliquid perp, OPRA single-leg option, OPRA multi-leg COB spread/straddle) implements the single `ExecutableInstrument` protocol with a convex finite-depth `OrderBookLadder` and a clique-local epistemic payoff interval $[\underline{y}_i(\omega), \overline{y}_i(\omega)]$.

---

## 3. Repository & Package Layout

```text
semarb/
├── core/
│   ├── types.py               # Immutable dataclasses, InstrumentId, ClockTick, Errors
│   ├── epistemic_algebra.py   # N4, B3, B3Subset (8-state), V5 (5-state), VenueDisputeMap
│   └── math_utils.py          # Exact ULP comonotonic coupling, log-sum-exp, interval arith
├── compiler/
│   ├── ir_schema.py           # Unified {"quantities", "constraints", "answer"} IR
│   ├── rule_compiler.py       # Z3 lowering (pure equals, hybrid equals+record, N4 defaults)
│   ├── verifier.py            # SMT clique compiler (Ω_k^ver), concolic W(P) prefill check
│   ├── amendment_diff.py      # Thm 3B/3C O(m) XOR telescoping & alpha-renamed Δ(P1, P2)
│   └── proposer.py            # Async latent-space subgraph & clash-wedge proposer interface
├── engine/
│   ├── fact_ledger.py         # Galois FactLedger (logical restriction vs. Bayes split)
│   ├── factor_graph.py        # CompiledFactorGraph, JunctionTree (RIP), clique tables
│   ├── vorobev_lp.py          # Bag-collapsed V5 Tree-LP & World-Conditioned LP (bounds=(0,None))
│   ├── pennanen_duality.py    # Finite-depth OrderBook Fenchel conjugate & multi-asset C* LP
│   ├── colgen_separator.py    # Contextual (Thm 9.3) & Clash (Thm 10.8) ColGen + Any-Time Gate
│   ├── inconsistency.py       # Cutoff-free 1st-order symbol factorization & ForAll check
│   ├── options_ladder.py      # Calendar-time calm-vol deconv, Snell guard, Lipschitz Spatial B&B
│   ├── active_inquiry.py      # O(k+G^2) whole-context minimax batcher + Arb-Decisive Stop
│   └── solver_router.py       # Exact performance dispatcher producing ExecutionCertificate
├── execution/
│   ├── esr_monitor.py         # Funded Asynchronous DualESRMonitor (log-domain, zero underflow)
│   ├── passive_mm.py          # Funded Credal Risk Budget (E_t >= F_0) + Queue Bellman Q*(L,t)
│   ├── taker_router.py        # Complementary-slackness multi-leg & clash execution slicer
│   └── shadow_harness.py      # 3-clock decoupled simulator, pre-fill freshness gate, replay
├── lean/
│   ├── lakefile.lean
│   └── SemArb/
│       ├── EpistemicAlgebra.lean   # Prop 2.2, Prop 10.3, N4 monoids, V5 648-tuple congruence
│       ├── GaloisAndVorobev.lean   # Thm 2.4, Lem 3.2, Thm 3.3, Cor 3.4
│       ├── PennanenDuality.lean    # Lem 4.2, Lem 4.3, Thm 4.4, Cor 4.5
│       ├── ContextualAndClash.lean # Lem 9.1, Thm 9.2–9.3, Cor 9.4, Thm 10.5–10.8
│       ├── RiskBudgetAndQueue.lean # Lem 5.2, Thm 5.3, Prop 5.5
│       └── ESRAndOptions.lean      # Thm 6.2, Thm 7.1, Thm 7.2, Thm 8.1
└── tests/
    ├── test_epistemic_algebra.py   # Exhaustive 648-tuple V5, 125-triple assoc, 2-world K_rule traps
    ├── test_factor_graph_lps.py    # Vorob'ev vs dense, world-conditioned, HiGHS dual exactness
    ├── test_contextual_clash.py    # CHSH 4-cycle contextual arb, 2-venue clash polytope exact area
    ├── test_options_bnb.py         # Jump-invariant fwd var, American Snell, dyadic B&B enclosure
    ├── test_passive_mm_esr.py      # Ruin floor E_t >= F_0 fuzzing, simultaneous fills, E-SR ARL/delay
    ├── test_shadow_harness.py      # 3-clock stale oracle rejection, dual-import loud TypeError
    └── test_lean_sync.py           # Cross-checks exported Lean truth tables & bounds vs Python
```

---

## 4. Canonical Data Contracts & Immutable Core Types

All inter-module state transfers use frozen, strongly typed structures (`@dataclass(frozen=True, slots=True)`). No raw untyped `dict`s cross module seams.

### 4.1 Epistemic & Normative Primitives (`core/epistemic_algebra.py`)

```python
from enum import IntEnum, IntFlag
from dataclasses import dataclass

class N4(IntEnum):
    """World-level Default-Bilattice verdict space (Def 10.1)."""
    U_GAP  = 0   # No rule fired (identity for oplus_norm and override)
    TOP    = 1   # True verdict
    BOT    = 2   # False verdict
    K_RULE = 3   # Non-idempotent normative clash (realizable dispute!)

class B3(IntEnum):
    """Pre-collapse 3-valued settlement domain."""
    F         = 0  # Settles to 0
    T         = 1  # Settles to 1
    DISP      = 2  # Dispute / void / committee payout in [delta_lo, delta_hi]

class B3Subset(IntFlag):
    """Exact 8-element powerset 2^{B3}; EMPTY = K_fact (factual contradiction)."""
    EMPTY      = 0
    F_ONLY     = 1 << 0
    T_ONLY     = 1 << 1
    DISP_ONLY  = 1 << 2
    T_OR_F     = F_ONLY | T_ONLY
    F_OR_DISP  = F_ONLY | DISP_ONLY
    T_OR_DISP  = T_ONLY | DISP_ONLY
    ALL        = F_ONLY | T_ONLY | DISP_ONLY

class V5(IntEnum):
    """Exact 5-state Myhill-Nerode quotient for internal McCarthy sequential partiality."""
    TOP = 0   # {T}
    BOT = 1   # {F}
    U   = 2   # {T, F}
    D   = 3   # {{⊥}, {T,⊥}, {F,⊥}, {T,F,⊥}}
    K   = 4   # ∅ (absorbing factual contradiction)

@dataclass(frozen=True, slots=True)
class PayoffInterval:
    lo: float  # invariant: lo <= hi; for binaries in [0.0, 1.0]
    hi: float

@dataclass(frozen=True, slots=True)
class VenueDisputeMap:
    """Maps world-level N4 -> B3 -> pre-collapse PayoffInterval (Def 10.2)."""
    u_gap_target: B3             # F (closed-world default NO) or DISP (open-world void)
    disp_payout: PayoffInterval  # e.g., [0.5, 0.5] for 50c split, [0.0, 0.5] for capped refund
    t_payout: float = 1.0
    f_payout: float = 0.0
```

**Mandatory Algebraic Laws (Verified at Import/Test Time):**
* `oplus_norm(x, y)`: `U_GAP` is identity; all other pairs `(x, y)` map to `K_RULE` (specifically `oplus_norm(TOP, TOP) == K_RULE`!).
* `override(exc, base)`: returns `base` if `exc == N4.U_GAP` else `exc`.
* `eval_precollapse(subset: B3Subset, vmap: VenueDisputeMap) -> PayoffInterval`: raises `FactualContradictionError` on `B3Subset.EMPTY`; otherwise returns exact `min`/`max` over present `B3` bits. **Strictly forbidden to accept `V5` as input.**

### 4.2 Order-Book, Instrument & Factor-Graph Contracts (`core/types.py`)

```python
@dataclass(frozen=True, slots=True)
class PriceLevel:
    price: float     # Fee-adjusted net execution price (strictly finite)
    qty: int         # Strictly positive integer contracts (> 0)

@dataclass(frozen=True, slots=True)
class OrderBookLadder:
    """Non-crossed finite-depth book (Def 4.1)."""
    instrument_id: str
    bids: tuple[PriceLevel, ...]  # Strictly descending prices, all qty > 0
    asks: tuple[PriceLevel, ...]  # Strictly ascending prices, all qty > 0
    market_ts_ns: int             # Exchange event timestamp (MarketClock)
    # Invariant checked in __post_init__: if bids and asks: bids[0].price <= asks[0].price

@dataclass(frozen=True, slots=True)
class VerifiedCliqueTable:
    """SMT-certified local clique table satisfying Ω_k^ver ⊇ proj_{C_k}(Ω^true)."""
    clique_id: str
    variables: tuple[str, ...]
    alphabets: tuple[tuple[str, ...], ...]
    feasible_assignments: tuple[tuple[int, ...], ...]  # Compact int-encoded rows in Ω_k^ver
    smt_proof_hash: str
    concolic_verified: bool

@dataclass(frozen=True, slots=True)
class ContractSpec:
    instrument_id: str
    venue: str                     # "KALSHI" | "PMUS" | "HYPERLIQUID" | "OPRA_SINGLE" | "OPRA_COB"
    clique_id: str                 # Exact single clique C_{k(i)} on which payoff depends
    is_cob: bool                   # True for atomic multi-leg options complex book
    world_payoffs: tuple[PayoffInterval, ...]  # Indexed 1-to-1 with clique feasible_assignments
    dispute_map: VenueDisputeMap | None

@dataclass(frozen=True, slots=True)
class ClockTick:
    """Strict 3-clock decoupling (Execution Harness)."""
    market_ts_ns: int   # Exchange matching engine clock
    oracle_ts_ns: int   # Last verified FactLedger / prefill arrival clock
    wall_ts_ns: int     # Local monotonic wall clock
```

### 4.3 Certified Output Contracts

```python
@dataclass(frozen=True, slots=True)
class ArbitrageCertificate:
    """Returned ONLY when formal soundness is certified (π_cert > 0)."""
    regime: str                          # "VOROBEV_TREE" | "PENNANEN_CSTAR" | "CONTEXTUAL_COLGEN" | "CLASH_COLGEN" | "OPTIONS_BNB"
    portfolio: dict[str, float]          # Signed leg quantities z_i (or fractional clash weights)
    execution_cost: float                # Exact C(z) across discrete book levels
    certified_payoff_lb: float           # Proven lower bound v_LB(z) <= min_{ω ∈ Ω} Π(z; ω)
    certified_surplus: float             # π_cert = v_LB(z) - C(z) > 0
    dual_prices: dict[str, float]        # Dual witness p* (for complementary-slackness slicing)
    binding_worlds: tuple[tuple[int, ...], ...]  # ≤ n+1 Carathéodory support worlds
    fact_ledger_version: int
    clock: ClockTick

@dataclass(frozen=True, slots=True)
class CredalQuoteEnvelope:
    """Interface from Plane B (U1/Factor Graph) -> Plane C (U2 Passive MM)."""
    instrument_id: str
    adv_band: PayoffInterval             # Hard clamp: [p_adv_lo, p_adv_hi] (never cross)
    sym_band: PayoffInterval             # Outer symmetric band: [p_sym_lo, p_sym_hi] (budget-funded BBO)
    basis_hedge_leg: str | None          # Correlated factor-graph leg Y reducing effective band
    basis_hedge_ratio: float             # Optimal β such that band(X - βY) is minimal
    basis_band: PayoffInterval | None    # Tightened hedged spread band [p_{X-βY}_lo, p_{X-βY}_hi]
    fact_ledger_version: int
```

---

## 5. Granular Component Specifications & Algorithms

### 5.1 Rulebook Compiler, Verifier & Amendment Engine (`semarb/compiler/`)

1. **`rule_compiler.py` (Single-Identity Unified IR $\to$ Z3 + `N4`):**
   * Accepts `{"quantities", "constraints", "answer"}` IR where every quantity has a unique identity and mode (`source`, `record`, `equals`, `judgment`, or hybrid `equals+record`).
   * **Four Mandatory Semantic Laws (from `FORMAL_FOUNDATIONS-v3.md` §1.3):**
     1. Standing `source` values compile as immutable corpus constants in $R_D$ (never `if record == unknown: source else: record`).
     2. Pure `equals` expressions are substituted along reading paths, never asserted globally in $\Gamma$ (preserving short-circuit definedness on `d == 0`).
     3. Hybrid `equals+record` numeric quantities emit `cd ∧ (q == cz)` when observed and `cd => (q == cz)` with propagated `var_defs[q] = cd` when unstated. Hybrid Boolean leaves evaluate all 3 labels (`yes` $\mapsto [\text{cd}, \text{sem}]$, `no` $\mapsto [\text{cd}, \neg\text{sem}]$, `unsettled` $\mapsto []$) directly—never 2-pin completion.
     4. Unknown `in_range(x, W)` compiles to one shared uninterpreted Z3 predicate `P_W(x)` preserving congruence and excluded middle.
   * **Default-Bilattice Compilation:** Prioritized rule clauses compile to Z3 algebraic terms over `N4` (`U_GAP, TOP, BOT, K_RULE`), resolving $\oplus_{\text{norm}}$ and $\triangleright$ *inside each world* before lifting via collecting semantics.
   * **Link-Time Dry Encoding:** `dry_encode_program()` runs Z3 sort/arity/definedness checks at compile time and returns multi-diagnostic `ProgramLinkError` for 1-shot automated repair.

2. **`verifier.py` (Zero-Hallucination Gate — Thm. 8.1 + Concolic Prefill Grounding):**
   * Given a latent-proposed clique $C_k$ and candidate world table $\widehat{\Omega}_k$:
     1. **Soundness Check:** Query Z3 for any model $\omega^* \in \Omega^{\text{true}}$ whose projection $\omega^*|_{C_k} \notin \widehat{\Omega}_k$. If SAT, emit $\omega^*$ back to `proposer.py` AND insert $\omega^*|_{C_k}$ into $\Omega_k^{\text{ver}}$ until UNSAT (guaranteed finite termination in $\le |\Sigma_{C_k}|$ steps).
     2. **Concolic Boundary Projection:** Extract concrete boundary witnesses $\mathcal{W}(P)$ (including every $\mathsf{K}_{\text{rule}}$ clash trigger witness and threshold edge case) and verify them in a single 0.2s zero-decode batch of 0-hop prefill checks (`groundhog-1`/`bison-1`) against the raw source passages. Any mismatch marks the clique `concolic_verified = False` and blocks publication.

3. **`amendment_diff.py` (Exact $O(m)$ Multi-Scope Revision — FF Thm. 3B/3C):**
   * When an exchange or legal document amends scopes $S_1, \dots, S_m$ from $P^{(0)}$ to $P^{(m)}$:
     * Alpha-rename **all** `source` declarations and **all** `equals`-defined quantities (including hybrid `equals+record`) per version while sharing primitive `record` observation variables $x_{\text{obs}}$.
     * Form hybrid answer relations $\Psi^{(0)}, \dots, \Psi^{(m)}$ updating one scope at a time and compute pointwise XOR $\bigoplus_{j=1}^m (\mathbf{1}[\Psi^{(j-1)}(x, y)] \oplus \mathbf{1}[\Psi^{(j)}(x, y)])$ *before* quantifying $\exists y$.
     * For every live contract in the factor graph: if $\Gamma \land \Delta$ is UNSAT, tag `preserved_zero_work` ($0$ compute/API spend); if SAT, extract the concrete divergence witness $(x_{\text{obs}}^*, y_0^*, y_1^*)$ and push a high-priority repricing trigger to Plane B.

---

### 5.2 Hot-Path Factor Graph, Fact-Collapse & Exact LP Solvers (`semarb/engine/`)

1. **`fact_ledger.py` (Galois Restriction vs. Statistical Conditioning — Thm. 2.4):**
   * Stores an append-only monotonic sequence of verified `FactAssertion`s with monotonically increasing `version: int`.
   * Maintains per-clique bitmasks `active_mask[clique_id]` over `feasible_assignments`.
   * **Hard Separation:**
     * `apply_logical_fact(assertion)` performs exact world masking $\mathcal{M}_0 \cap \Delta(\mathsf{Sat}(F))$, enforcing `popcount(new_mask) <= popcount(old_mask)` and raising `FactualContradictionError` ($\mathsf{K}_{\text{fact}}$) if `new_mask == 0`. Guarantees Theorem 2.4 nested contraction and no-reversal.
     * `apply_statistical_signal(likelihood)` updates soft prior weights strictly in a separate statistical layer—never mutating `active_mask` and never claimed as a Galois-monotone bound.

2. **`vorobev_lp.py` (Exact Bag-Collapsed $\mathcal{V}_5$ Tree-LP & World-Conditioned LP — Thm. 3.3 & FF Thm. 4B):**
   * **Mandatory HiGHS Solver Contract:** EVERY LP across the entire codebase MUST use `scipy.optimize.linprog(..., method="highs", bounds=(0, None))`. Explicit `bounds=(0, 1)` on probability simplex variables is **strictly prohibited** because degenerate box-bound duals $z_U$ corrupt reduced costs ($U \neq b^\top y$).
   * **Zero-Mass Pruning Contract:** Prune states strictly on exact `m_i(v) == 0.0` (never `m_i(v) < 1e-12`).
   * **Regime 1A (Chordal Junction Tree):** Builds `JunctionTree` satisfying Running Intersection Property (RIP); enforces separator marginal equalities (omitting the final reachable state via $\sum \pi_v = 1$); propagates exact $\mathcal{V}_5$ states bottom-up (preserving contiguous argument spans inside n-ary `and`/`or` when any child is non-total).
   * **Regime 1B (Homogenized World-Conditioned LP):** Activated when a small shared boundary $S$ cuts across distant branches while residual leaves $R$ are read-once. Stratifies by $\alpha_u = P(S = u)$, routes $W(u) = \emptyset$ directly to `inconsistent`, and builds one homogenized Vorob'ev tree per stratum summing to $\alpha_u$.

3. **`pennanen_duality.py` (Finite-Depth Multi-Asset $C^*$ Duality — Thm. 4.4 & Cor. 4.5):**
   * Computes exact closed-form order-book conjugate for every instrument $i$ (binaries, perps, single options, and atomic COBs):
     $$\varphi_i^*(p_i) = \sum_{k=1}^{r_i} q_{i,k}^+ (p_i - a_{i,k})_+ + \sum_{\ell=1}^{s_i} q_{i,\ell}^- (b_{i,\ell} - p_i)_+$$
   * Linearizes $(\cdot)_+$ via non-negative slack variables $s_{i,k}^+ \ge p_i - a_{i,k}$ and $s_{i,\ell}^- \ge b_{i,\ell} - p_i$ inside the single joint LP minimizing $\sum_i \varphi_i^*(p_i)$ over $p \in \mathcal{P}_{\mathcal{M}, \mathcal{A}}$ (parameterized over $\mathcal{L}(\mathcal{T})$ on chordal graphs, Cor. 4.5).
   * Recovers exact optimal execution quantities $z_i^*$ directly from the LP dual multipliers of $p_i = \mathbb{E}_\mu[a_i]$ (complementary slackness, Thm. 4.4(2)): automatically sweeps every ask strictly below $p_i^*$ and hits every bid strictly above $p_i^*$ without guessing fill sizes.

4. **`colgen_separator.py` (Treewidth-Free Contextual & Clash Separation — Thms. 9.2–9.3, Cor. 9.4, Thms. 10.5–10.8):**
   * Handles high-treewidth cyclic factor graphs and multi-venue normative clashes where Vorob'ev treewidth exceeds dispatch budget (`tw > MAX_TREEWIDTH_DIRECT`).
   * **Master Problem (RMP):** Maintains an active world set $S_t \subseteq \Omega$ initialized via ULP-exact comonotonic coupling ($\le 2k+1$ worlds) plus any known clash witnesses.
     * *Contextual Mode (Thm. 9.3):* Solves the $D$-row LP $\min\{\mathbf{1}^\top \mu^- : P_{S_t}\mu^+ - P_{S_t}\mu^- = \nu,\; \mu^\pm \ge 0\}$ with `bounds=(0, None)` to extract dual portfolio $u_t \in \mathbb{R}^{\mathcal{K}}$ (or Farkas ray if infeasible).
     * *Clash + Finite-Depth Mode (Thm. 10.8):* Solves the $(n+1)$-world restricted master $\sup_w (\min_{\omega \in S_t} \underline{\Pi}(w; \omega) - C(w))$ directly over $S_t$ and the piecewise-linear order-book cost $C(w) = \sum_i \varphi_i(w_i)$.
     * **Master Column Retention Law:** Every evaluated world $\omega_t$ MUST remain permanently in $S_t$ even if non-improving at the current dual, while adding a no-good cut excluding $\omega_t$ from future pricing queries.
   * **Clique-Additive Pricing Oracle:** Minimizes the additive objective $\sum_{k=1}^m \psi_k(w_t; \operatorname{proj}_{C_k}(\omega))$ over $\omega \in \Omega$ via a MIP/MaxSMT solver (HiGHS MILP over binary clique-assignment indicators $\mathbf{1}[\text{proj}_{C_k}(\omega) = x]$ coupled by shared-variable equalities, or Z3 Optimize).
   * **Any-Time Soundness Gate (Cor. 9.4 & Thm. 10.8(3)):**
     * Pass strict `wall_budget_ms` to the MIP/SMT pricing solver.
     * Extract the solver's **proven dual lower bound** `v_lb` (e.g., HiGHS MIP `mip_dual_bound`, NEVER the primal incumbent!).
     * Compute `pi_cert = v_lb - C(w_t)`.
     * If `pi_cert > min_edge_threshold`: **CERTIFIED — EMIT `ArbitrageCertificate` immediately** even if the pricing MIP did not finish to 0% gap.
     * If pricing finishes with violator $\omega_t$ and budget remains: append $\omega_t$ to $S_t$ and iterate.
     * If budget expires with `pi_cert <= 0`: return `HOLD` (with structured `SolverTimeout` telemetry; zero false positives).

5. **`inconsistency.py` (Cutoff-Free Structural Inconsistency Reachability — FF §3.4):**
   * Collects ALL uninterpreted Z3 symbols of arity $\ge 0$ (`is_app`, excluding exact constants) to partition constrained leaves into connected components.
   * Solves pure Bool/Int/Real multi-leaf components via a single `Exists(b, ForAll(X, Not(Gamma ∧ D)))` query; falls back to total-deadline-bounded enumeration on String/UF components, raising `SolverTimeout` on expiry. Zero arbitrary leaf-count cutoffs.

6. **`options_ladder.py` (Survival-Ladder Deconvolution & Certified Spatial B&B — Thms. 7.1–7.2):**
   * **Strict Calendar Time:** All $T_1, T_2$ measured in exact calendar-year fractions `(expiry_utc - now_utc) / 31_557_600.0` (zero `trading/252` distortions).
   * **`deconvolve_calm_bg_vols`:** Uses Theorem 7.1(3) jump-invariant forward variance $\sigma_{\text{fwd}}^2 (T_2 - T_1) = \operatorname{Var}_{\mathbb{Q}}(\log(S_{T_2}/F_{T_2})) - \operatorname{Var}_{\mathbb{Q}}(\log(S_{T_1}/F_{T_1}))$ to solve expiry-specific background vols $(\sigma_{\text{bg}, 1}, \sigma_{\text{bg}, 2})$ cleanly across catalyst dates.
   * **50-Step American Snell Guard:** Adjusts early-exercise premium bounds before coupling listed American equity options into the factor graph.
   * **`CredalCalendarGate` (Thm. 7.2):** Evaluates continuous credal parameter hyperrectangle $\Theta = \prod_{d=1}^D [\underline{\theta}_d, \overline{\theta}_d]$ via $\ell_\infty$-Lipschitz interval lower bounds $\underline{f}(B) = f(m(B)) - L \cdot r(B)$, bisecting longest coordinate of $\arg\min \underline{f}(B)$ up to explicit dyadic bound $K_{\max}(\varepsilon) = \prod_d 2^{m_d} - 1$. Triggers ONLY when global lower bound $L_k > 0$.

7. **`active_inquiry.py` (Active Epistemic Arbitrage — FF Thms. 6–7 + Economic Early Stopping):**
   * When a new filing or breaking document arrives with $k$ unread leaves across $G$ shared-prefix contexts:
     * **Whole-Context Coupling:** Groups short-circuiting leaves ($q_i < 1$) and non-settling siblings ($q_i = 1.0$) inside the same shared-prefix context $g$ so shared prompt-cache prefixes are never billed twice.
     * **Latency-Slippage Batch Cost:** Sets effective context setup cost $h_g^{\text{eff}} = h_g^{\text{USD}} + \lambda_{\text{decay}} \cdot \tau_{\text{prefill}}(g)$, accounting for order-book edge decay during the 0.2s prefill call.
     * **Exact $O(k + G^2)$ Minimax Schedule:** Runs the normal-form recurrence $F(g)$ to decide exact probe-vs-whole-batch ordering across contexts.
     * **Arbitrage-Decisive Early Stopping:** After each prefill batch updates `FactLedger`, runs `solver_router` with unread leaves unconstrained; halts all remaining reads the exact instant `ArbitrageCertificate.certified_surplus > 0` (even if the logical proposition is still `unsettled`!) or all remaining leaves are $\Gamma$-dead.

---

### 5.3 Execution Plane: One-Tick Queue Making, E-SR Guard & 3-Clock Harness (`semarb/execution/`)

1. **`passive_mm.py` (Funded Credal Risk Budget & Queue-Reactive Cancel Boundary — Lem. 5.2, Thm. 5.3, Prop. 5.5):**
   * **State:** `FundedBudgetState(W_0, B_0, W_t, q_t, p_sym_lo, p_sym_hi)` with equity floor $F_0 = W_0 - B_0$.
   * **Worst-Case Equity Function:**
     $$E_t(W, q) = W + \max(q, 0)\cdot \underline{p}_{\text{sym}} - \max(-q, 0)\cdot \overline{p}_{\text{sym}}$$
   * **Credal Basis Spanning:** When `CredalQuoteEnvelope.basis_hedge_leg` is active and liquid, compute `E_t` on the hedged spread $X - \beta Y$ using `basis_band` (collapsing a 3¢ single-leg band to $<0.5$¢), and pair fills with immediate cross-leg hedge slicing.
   * **Two-Tier Quote Feasibility Gate ($\mathcal{Q}_t$):**
     1. *Hard Adversarial Clamp:* $b \le \underline{p}_{\text{adv}}$ and $a \ge \overline{p}_{\text{adv}}$ (never cross adversarially exploitable ambiguity).
     2. *Funded Risk Budget Check (Single & Simultaneous Fills):* Candidate quote $(b, \Delta q_b; a, \Delta q_a)$ with $b \le a$ is admissible iff:
        $$E_t(W_t - b\Delta q_b,\, q_t + \Delta q_b) \ge F_0 \quad\text{AND}\quad E_t(W_t + a\Delta q_a,\, q_t - \Delta q_a) \ge F_0.$$
        (By Lemma 5.2(3), concavity of $q \mapsto q^+\underline{p} - q^-\overline{p}$ automatically certifies simultaneous fills!)
   * **Queue-Reactive Bellman Table (`HJBQueuePolicy`):**
     * State space $(q, Q_t, L_t, t)$ where $Q_t$ = volume ahead of our resting order and $L_t$ = total resting depth at BBO.
     * Precomputes monotone cancel boundary $Q^*(L, t)$ (Prop. 5.5).
     * At every book tick: if resting inside $[\underline{p}_{\text{sym}}, \overline{p}_{\text{sym}}]$ and ($Q_t > Q^*(L_t, t)$ OR `DualESRMonitor.is_alarmed()`), issue an **immediate cancel** and retreat to $[\underline{p}_{\text{sym}}, \overline{p}_{\text{sym}}]$ outer edge.
     * **Self-Funding Update:** Every measure-invariant round-trip ($q: 0 \to \pm\Delta q \to 0$ at $a > b$) permanently increases $B_t = E_t(W_t, q_t) - F_0$ by $(a - b)\Delta q > 0$ without moving the ruin floor $F_0$.

2. **`esr_monitor.py` (Dimensionless Funded Asynchronous E-SR Detector — Thm. 6.2):**
   * **Purged Legacy:** Zero fixed-start `DualEProcessMonitor` code; zero epoch resets that break Type-I bounds.
   * **Log-Domain Numerically Exact Update (Zero Float64 Underflow):**
     Maintain $\ell_n := \log R_n$ (initialized to $-\infty$, representing $R_0 = 0$) and cumulative net funded stake $S_n$:
     * On **called-off / refunded** ticket ($I_n = 0$): **exact no-op** ($\ell_n = \ell_{n-1}$, $S_n = S_{n-1}$, preserving non-anticipative cash conservation).
     * On **settled** ticket ($I_n = 1$) with predictable stake $w_n > 0$ and log e-factor $\xi_n = \log E_n$:
       $$\ell_n = \operatorname{logaddexp}(\ell_{n-1},\, \log w_n) + \xi_n, \qquad S_n = S_{n-1} + w_n.$$
     * Alarm triggers iff $\ell_n \ge \log A$.
     * *Why `logaddexp` is critical:* Even if $\ell_{n-1} = -10000$ after a million stationary ticks, $\operatorname{logaddexp}(-10000, \log w_n) = \log w_n$ exactly in IEEE-754 float64—implementing Theorem 6.2(3) underflow immunity to full machine precision.
   * **Dual E-Factor Channels:**
     1. *Semantic Calibration Channel:* Detects model/oracle drift between realized resolutions and credal bounds.
     2. *Queue-Depletion Toxicity Channel:* Computes bounded likelihood-ratio e-values $E_n \ge 0$ ($\mathbb{E}_{\mathcal{H}_0}[E_n \mid \mathcal{F}_{n-1}] \le 1$) from BBO depletion velocity $\Delta L_t / L_t$ and aggressive trade-sign imbalance, firing pre-fill cancels before informed sweeps reach our queue position.

3. **`shadow_harness.py` (3-Clock Decoupled Deterministic Execution Harness):**
   * Strictly validates `ClockTick` monotonicity per clock (`market_ts_ns`, `oracle_ts_ns`, `wall_ts_ns`).
   * **Synchronous Pre-Fill Oracle Freshness Gate:** Every passive fill or taker order checks `wall_ts_ns - oracle_ts_ns <= max_oracle_staleness_ns`. Stale oracle immediately pulls all BBO quotes to cancel/retreat—**NEVER synthesizes fake `OracleTick(0, 1)` frames.**
   * **Strict Type & Payload Guards:**
     * Rejects non-integer or $\le 0$ `last_trade_qty` with explicit `ValueError`.
     * Event router uses exact class identity / `Protocol` validation and raises loud `TypeError` on unknown or dual-imported event objects (eliminating silent event drops).
   * **Deterministic Replay Log:** Writes canonical JSONL event stream enabling bit-identical replay for post-trade audit and adversarial regression testing.

---

## 6. Critical Seams & Adversarial Reviewer (`astra`) Firewall

The worker (`main`) MUST build cleanly across these 8 seams; the adversarial reviewer (`astra`) MUST try to break every single one before sign-off.

| # | Seam | Hidden Failure Mode | Mandatory Invariant / Reviewer Attack Test |
|---|---|---|---|
| **S1** | `N4` $\to$ `B3Subset` $\to$ `V5` | Evaluating payouts after `V5` collapse (loses 50% of 2-venue clash region) OR pruning `K_rule` worlds as `K_fact` OR using Belnap $\land_t$. | **Attack:** Run the 2-world counterexamples from Prop. 10.3(3) and 50¢-split clash from Thm. 10.6. Verify `eval_precollapse` rejects `V5` at type level (`TypeError`) and recovers exact area $\frac{1+\overline{\delta}-\underline{\delta}}{2}$. |
| **S2** | `FactLedger` $\to$ `SolverRouter` | Conflating logical fact masking with Bayesian news conditioning; NAF `record ▷ source` reversing settled answers. | **Attack:** Assert compatible fact chain $F_1 \preceq F_2 \preceq F_3$ and verify monotone nested intervals $[\underline{V}_3, \overline{V}_3] \subseteq [\underline{V}_2, \overline{V}_2] \subseteq [\underline{V}_1, \overline{V}_1]$ and non-decreasing $V^*_{\text{arb}}$ (Thms. 2.4 & 4.4(3)). |
| **S3** | `VorobevLP` / `ColGen` $\to$ HiGHS | Setting `bounds=(0, 1)` instead of `bounds=(0, None)` causing degenerate dual corruption; epsilon-dropping `1e-13` support; discarding non-improving Z3 columns. | **Attack:** Degenerate simplex vertex test asserting `abs(primal_obj - dot(b, y_eq)) < 1e-10` and `min(reduced_costs_in_pool) >= -1e-9`; test sub-`1e-13` marginal preservation. |
| **S4** | `ColGen` $\to$ Pricing Oracle Timeout | Using MIP primal incumbent instead of proven dual bound `mip_dual_bound` when timing out (creates false arbitrage!). | **Attack:** Force 1ms timeout on a 12-node cyclic graph with *no* true arbitrage; assert `pi_cert <= 0` and decision is strictly `HOLD` across 500 random seeds. |
| **S5** | `CredalQuoteEnvelope` $\to$ `PassiveMM` | Simultaneous buy+sell fill breaching ruin floor $F_0$; credal band jump reversing equity; 0% fill rate on 1-tick book when `B_0 > 0`. | **Attack:** Fuzz 100,000 adversarial fill + simultaneous-fill + nested fact-collapse sequences; assert `E_t >= W_0 - B_0 - 1e-12` at every single tick, AND verify $>0\%$ uninformed fills on a 1-tick book with 3¢ symmetric band. |
| **S6** | `DualESRMonitor` $\to$ Cancel Path | Float64 underflow after $10^5$ null ticks causing $\Theta(\nu)$ late-onset delay; called-off tickets leaking stake into $S_n$. | **Attack:** Run $10^5$ stationary null ticks with $E_n = 0.5$ followed by regime shift $E_n = 2.0$; assert detection delay is $O(\log A)$ (identical to $\nu = 1$) and $\mathbb{E}[R_\tau - S_\tau] \le 0$ with 50% random called-off refunds. |
| **S7** | `OptionsLadder` $\to$ `PennanenDuality` | Using `trading/252` time hacks; gating 4-leg OPRA straddles leg-by-leg instead of COB; missing negative-PnL pocket between grid nodes. | **Attack:** Construct narrow negative-PnL pocket strictly between uniform grid points; verify `CredalCalendarGate` spatial B&B catches it (zero false positives) and terminates within $K_{\max}(\varepsilon)$ bisections. |
| **S8** | `ShadowHarness` 3-Clock Boundary | Synthetic `OracleTick(0,1)` hiding stale feeds; dual-imported dataclass silently failing `isinstance`; float `last_trade_qty`. | **Attack:** Inject expired oracle clock, float quantity `1.5`, and reloaded module event class; assert immediate cancel-all on stale oracle, `ValueError` on float qty, and loud `TypeError` on dual-import class. |

---

## 7. Lean 4 $\leftrightarrow$ Python Verification Bridge

Another reviewer will formalize Sections 2–10 in `semarb/lean/SemArb/`. To keep the proofs and production engine permanently locked in sync:

1. **Decidable Finite Tables Exported from Lean:**
   * `EpistemicAlgebra.lean` proves all monoid laws on `N4`, the exact 648-tuple `V5` McCarthy congruence, and the 8-subset `B3Subset` pre-collapse dominance by `decide`.
   * A Lean build task dumps canonical JSON truth tables (`lean_verified_tables.json`) into `tests/fixtures/`.
   * `tests/test_lean_sync.py` asserts bit-for-bit equality between `semarb/core/epistemic_algebra.py` and `lean_verified_tables.json` on every CI run.
2. **Dual Certificate Self-Checking (Runtime Proof Carrying):**
   * Every `ArbitrageCertificate` produced by Plane B carries its primal portfolio $w^*$ AND its proven payoff lower bound `v_lb` (plus binding worlds $S^*$).
   * Before Plane C sends any live order, a 20-line **Trusted Kernel Checker** (`verify_certificate(cert, live_books)`) independently recomputes exact discrete book cost $C(w^*)$ and checks `cert.certified_payoff_lb - C(w^*) > 0` in $<5\mu\text{s}$—making the execution gate immune to bugs in HiGHS, Z3, or the router.

---

## 8. Phased Worker (`main`) + Reviewer (`astra`) Execution Plan

Execute strictly in four milestone-gated waves. No wave starts until `astra` signs off on 100% of the prior wave's adversarial tests.

### Wave 1 — Algebraic Core & Exact LP Foundation (Days 1–3)
* **Deliverables:** `core/types.py`, `core/epistemic_algebra.py`, `core/math_utils.py`, `engine/fact_ledger.py`, `engine/vorobev_lp.py`, `engine/pennanen_duality.py`, `engine/inconsistency.py`.
* **Gate Criteria:**
  * `0/648` `V5` congruence violations; `0/125` associativity violations; `Prop. 10.3(3)` counterexamples verified.
  * Exact 6-decimal match against brute-force dense LP on 1,000 random coupled + partial-gate + world-conditioned programs (`bounds=(0, None)`).
  * Pennanen $C^*$ complementary slackness matches exact brute-force multi-level discrete book sweep across Kalshi + OPRA COB mock ladders.

### Wave 2 — Treewidth-Free Contextual & Clash Separation + Options B&B (Days 4–7)
* **Deliverables:** `engine/colgen_separator.py`, `engine/options_ladder.py`, `engine/solver_router.py`.
* **Gate Criteria:**
  * CHSH 4-cycle contextual arbitrage test: loopy pairwise relaxation returns `0.0` (blind), `colgen_separator.py` certifies exact $\mathcal{N}(\nu) = 0.25$ and outputs the Bell-type portfolio $u^*$ in $<5$ RMP iterations.
  * Two-venue 50¢-split clash test: certifies fractional hedge $w = (-0.5, +1)$ when $a_2 < 0.5 b_1$ and zero-cost free option $w = (+1, -1)$ on one-sided YES-clash (Thm. 10.6).
  * 500-seed 1ms timeout fuzz test: **0 false positives** under Any-Time Soundness Gate.
  * Options `deconvolve_calm_bg_vols` + `CredalCalendarGate` pass jump-invariant forward variance and hidden-pocket B&B adversarial tests.

### Wave 3 — 1-Tick Queue Maker, E-SR Toxicity Guard & 3-Clock Harness (Days 8–10)
* **Deliverables:** `execution/esr_monitor.py`, `execution/passive_mm.py`, `execution/taker_router.py`, `execution/shadow_harness.py`.
* **Gate Criteria:**
  * 100,000-tick adversarial fuzz test of `passive_mm.py`: **0 breaches** of $E_t \ge W_0 - B_0$, positive uninformed fill capture on 1-tick BBO inside a 3¢ symmetric band, and monotone cancel boundary $Q^*(L, t)$ verified across all $(L, t)$.
  * `DualESRMonitor` passes $10^5$-tick zero-underflow test, empirical $\text{ARL} \ge A$, and cash-conservation supermartingale test under 50% asynchronous called-off refunds.
  * `shadow_harness.py` passes all Seam S8 clock/staleness/dual-import/type-safety attacks and reproduces bit-identical PnL on replay.

### Wave 4 — Compiler, Concolic Verifier, Amendment Telescoping & Active Inquiry (Days 11–14)
* **Deliverables:** `compiler/ir_schema.py`, `compiler/rule_compiler.py`, `compiler/verifier.py`, `compiler/amendment_diff.py`, `compiler/proposer.py`, `engine/active_inquiry.py`.
* **Gate Criteria:**
  * Unified IR passes all 4 semantic laws (`d == 0` bypassed branch, `2+3 != 4` hybrid contradiction, standing `source` monotonicity, congruent `in_range`).
  * `amendment_diff.py` scores **0/8,192** failures across all 256 3-variable Boolean functions ($m = 2$ simultaneous scope changes) and emits exact witness worlds on live rulebook amendments.
  * `active_inquiry.py` scores **0 violations** against brute-force minimax scheduling and halts early on Arbitrage-Decisive certificate trigger.
  * End-to-end shadow simulation: synthetic breaking amendment $\to$ `amendment_diff` $\to$ `active_inquiry` prefill probe $\to$ `FactLedger` Galois collapse $\to$ `colgen_separator` certificate $\to$ Trusted Kernel Checker $\to$ `taker_router` fill, all in $<500\text{ms}$ wall clock with zero false arbitrages.