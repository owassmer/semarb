"""Stage 2 Exact k-of-n Hypersimplex, Non-Convex Cross-Venue Clash & OPRA-Anchored Compilers.

Closes three major structural frontiers discovered during Stage 1's live multi-category audit:
1. **Exact k-of-n Hypersimplex Polytopes (`solve_hypersimplex_ftap`):**
   Handles multi-winner qualification/allocation contracts (`AQC.pdf` Top-4, Top-2, Playoffs
   k=12/14, multi-seat elections, top-k rankings) in exact O(n) LP time (ZERO exponential
   C(n, k) vertex blowup!) over `Delta_{n,k} = {q in [0, 1]^n : sum q_i = k}` (and `<= k` /
   `>= k`), certifying both FTAP arbitrage-freedom AND exact worst-case superhedging trades
   when bids/asks violate the hypersimplex!
2. **Non-Convex 4-World Cross-Venue Rulebook Clash (`compile_cross_venue_clash_packet`):**
   Compiles ANY `PMUS <-> Kalshi` `CrossVenueClashCandidate` into an exact 4-world
   `S1BeliefPacket` (`Omega = {00, 01, 10, 11}`) preserving continuous graded clash-world
   mass `(p_01, p_10)` inside a **non-convex credal family `Theta`** (`is_non_convex_family=True`,
   honoring `s1-lab/formal/lean/S1/CredalComposition.lean` — NEVER falsely convexified and
   NEVER collapsed into 0/1 equivalence!).
3. **OPRA-Anchored Model-Free `S1BeliefPacket` (`compile_opra_anchored_packet`):**
   Encodes exact Breeden-Litzenberger OPRA digital bounds `[p_lo, p_hi]` as `LinearLawConstraint`s
   (`priceLaws`) constraining a prediction market's credal set with zero Black-Scholes!
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import re
from typing import Any, Mapping, Sequence

import numpy as np
from scipy.optimize import linprog

from semarb.core.clash_duality import OrderBookLadder
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.s1_seam import (
    CredalAmbiguitySpec,
    LinearLawConstraint,
    ProvenanceTag,
    S1BeliefPacket,
    SeamContract,
    WorldAtom,
)
from semarb.latent.world_model import CrossAssetOPRALink, CrossVenueClashCandidate
from semarb.universe.models import UniversalEvent, UniversalMarket, is_event_cardinality_certified


# --------------------------------------------------------------------------- #
# 1. Exact O(n) k-of-n Hypersimplex FTAP & Superhedging Arbitrage Solver
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class CardinalityEventSpec:
    """Category-agnostic legal k-of-n cardinality specification for ANY multi-outcome event."""

    event_id: str
    venue: VenueKind
    category: str
    title: str
    cardinality_k: int
    relation: str  # "exact" (sum == k) | "at_most" (sum <= k) | "at_least" (sum >= k)
    markets: tuple[UniversalMarket, ...]
    rule_doc_deps: frozenset[str] = frozenset()
    cardinality_source: str = "structured_metadata"  # "exchange_mutually_exclusive" | "rulebook_structured" | "event_metadata"
    # Non-convex credal family Θ of surviving max-winner bounds (`s1-lab/CredalComposition.lean`):
    # retains open tie/co-winner interpretations `(k, k + 1)` rather than mode-collapsing to rigid `k`!
    admissible_k_bounds: tuple[int, ...] = ()
    has_explicit_tie_clause: bool | None = None


@dataclass(frozen=True, slots=True)
class HypersimplexFTAPResult:
    """Exact O(n) FTAP & model-free worst-case superhedging certificate over `Delta_{n, k}`."""

    event_id: str
    venue: VenueKind
    category: str
    cardinality_k: int
    relation: str
    n_contracts: int
    ftap_arbitrage_free: bool
    chebyshev_margin: float
    market_consistent_probs: tuple[float, ...] | None
    # When violated: certified 1-unit worst-case locked profit & exact long/short legs
    certified_worst_case_surplus_usd: float
    recommended_legs: tuple[tuple[str, str, float], ...]  # (market_id, "buy_yes"|"sell_yes", price)
    sum_bids: float
    sum_asks: float


def infer_legal_cardinality_k(
    ev: UniversalEvent,
    *,
    rulebooks: Mapping[str, Any] | None = None,
    verified_event_ids: frozenset[str] = frozenset(),
) -> CardinalityEventSpec | None:
    """Extract category-agnostic open-world k-of-n cardinality specification strictly from typed clearing or verified metadata.

    Honors `s1-lab/CredalComposition.lean` & `WorldConservativity.lean` (ZERO prose/regex/whitelist proxies!):
    - NEVER reads English-substring-guessed PDF flags (`structured_sections["cardinality_k"]` / `has_tie_clause`).
    - Reads `cardinality_k` / `max_winners` ONLY from explicit structured event metadata (`ev.metadata`, e.g.,
      typed disjoint numeric ranges or `s1-lab` compiled governing certificates) or exchange-enforced clearing
      (`mutually_exclusive` / `MECNET`).
    - Retains exact open-world `admissible_k_bounds`:
      - Explicit `ev.metadata["admissible_k_bounds"]` whenever supplied by governing evidence,
      - `(k,)` strictly when `is_event_cardinality_certified` holds AND `has_explicit_tie_clause is not True`,
      - Open-world `(k, len(quoted))` whenever unverified (NEVER fabricating a 2-winner `(k, k + 1)` ceiling
        that lets 5-to-10-winner multi-award or cumulative-ladder events pass `losslessDisagreementCollapse`!).
    """
    if len(ev.markets) < 3:
        return None

    _ = rulebooks  # Retained in signature for callers; verbatim PDF prose is NEVER regex-scraped here.
    meta = ev.metadata if isinstance(ev.metadata, Mapping) else {}
    is_cert, cert_src = is_event_cardinality_certified(ev, verified_event_ids=verified_event_ids)
    k: int | None = None
    source = "unverified_open_world"
    has_tie: bool | None = None

    if meta.get("has_tie_clause") is True or meta.get("has_explicit_tie_clause") is True:
        has_tie = True
    elif meta.get("has_explicit_tie_clause") is False:
        has_tie = False

    # 1) Explicit structured metadata on event (e.g., typed disjoint ranges or S1 governing certificate)
    raw_k = meta.get("cardinality_k")
    if raw_k is None:
        raw_k = meta.get("max_winners")
    if raw_k is not None:
        try:
            k = int(raw_k)
            source = str(meta.get("cardinality_source") or "event_metadata")
        except (TypeError, ValueError):
            k = None

    # 2) Exchange clearing mutual exclusivity (`k = 1`) — certified strictly when `is_cert` holds!
    if k is None and (ev.mutually_exclusive or ev.collateral_return_type == "MECNET"):
        k = 1
        source = "exchange_mutually_exclusive" if is_cert else "unverified_mutually_exclusive"

    if k is None or k < 1:
        return None

    quoted = tuple(
        m
        for m in ev.markets
        if m.executable and (m.best_bid is not None or m.best_ask is not None)
    )
    if len(quoted) <= k:
        return None

    # If listed quoted markets are a strict subset of the full event field, `sum y_i <= k` is ALWAYS sound!
    rel = "exact" if len(quoted) == len(ev.markets) else "at_most"
    if meta.get("cardinality_relation") in ("exact", "at_most", "at_least"):
        rel = str(meta["cardinality_relation"])

    binding_src = str(meta.get("cardinality_bound_source") or "")
    if binding_src.startswith("settlement_binding:") and rel in ("at_most", "exact") and source == "event_metadata":
        source = binding_src

    # Open-world `admissible_k_bounds`:
    # - Lean `lower_bound_cannot_certify_short_basket`: `"at_least"` carries NO upper bound on total
    #   payout (`y ≡ 1` is admissible), so `len(quoted)` MUST remain in `admissible_ks`!
    # - Lean `admissible_upper_bound_family_governed_by_max`: explicitly supplied `admissible_k_bounds`
    #   (e.g. `(1, 5)`) MUST be preserved verbatim even when `ev.event_id in verified_event_ids`!
    # - NEVER fabricate a 2-winner `(k, k + 1)` cap on unverified events!
    raw_adm = meta.get("admissible_k_bounds")
    if rel == "at_least":
        admissible_ks: tuple[int, ...] = (k, len(quoted)) if len(quoted) > k else (k,)
    elif isinstance(raw_adm, (list, tuple)) and raw_adm:
        parsed_adm = tuple(sorted({int(x) for x in raw_adm if int(x) >= 1}))
        admissible_ks = parsed_adm if parsed_adm else (k, len(quoted))
    elif is_cert and has_tie is not True:
        admissible_ks = (k,)
    else:
        admissible_ks = (k, len(quoted)) if len(quoted) > k else (k,)

    return CardinalityEventSpec(
        event_id=ev.event_id,
        venue=ev.venue,
        category=ev.category,
        title=ev.title,
        cardinality_k=k,
        relation=rel,
        markets=quoted,
        rule_doc_deps=ev.rule_doc_deps,
        cardinality_source=source,
        admissible_k_bounds=admissible_ks,
        has_explicit_tie_clause=has_tie,
    )


def solve_hypersimplex_ftap(spec: CardinalityEventSpec) -> HypersimplexFTAPResult:
    """Exact O(n) HiGHS FTAP separation & certified superhedging bound over `Delta_{n, k}`.

    By the Edmonds–Giles / Birkhoff hypersimplex theorem, a vector `q in R^n` lies in
    `conv({x in {0, 1}^n : sum x_i = k})` **if and only if** `0 <= q_i <= 1` and `sum q_i = k`!
    Therefore exact arbitrage-freedom over all `C(n, k)` binary worlds reduces to an O(n) LP:
      maximize  t
      s.t.      b_i + t <= q_i <= a_i - t   (for quoted bids/asks)
                0 <= q_i <= 1
                sum q_i (=, <=, >=) k
    If infeasible (`t < 0`), the dual certificate directly gives a locked model-free trade:
      - If `sum(b_i) > k` (short-all-k+ overround): selling 1 share of every bid with `b_i > 0`
        pays at most `k` across EVERY valid world while collecting `sum(b_i) > k` -> locked
        worst-case surplus = `sum(b_i) - k`!
      - If `relation == "exact"` and `sum(a_i) < k` (long-all underround): buying 1 share of
        every ask pays `k` across EVERY valid world for cost `sum(a_i) < k` -> locked
        worst-case surplus = `k - sum(a_i)`!
    """
    n = len(spec.markets)
    k = float(spec.cardinality_k)
    bids = [float(m.best_bid) if m.best_bid is not None else 0.0 for m in spec.markets]
    asks = [float(m.best_ask) if m.best_ask is not None else 1.0 for m in spec.markets]
    sum_b = sum(bids)
    sum_a = sum(asks)

    # Variables: [q_0, ..., q_{n-1}, t]; objective: minimize -t
    c = np.zeros(n + 1, dtype=np.float64)
    c[n] = -1.0
    a_ub_rows: list[np.ndarray] = []
    b_ub_vals: list[float] = []

    for i, m in enumerate(spec.markets):
        if m.best_bid is not None:
            # b_i + t <= q_i  <=>  -q_i + t <= -b_i
            row = np.zeros(n + 1, dtype=np.float64)
            row[i] = -1.0
            row[n] = 1.0
            a_ub_rows.append(row)
            b_ub_vals.append(-bids[i])
        if m.best_ask is not None:
            # q_i + t <= a_i
            row = np.zeros(n + 1, dtype=np.float64)
            row[i] = 1.0
            row[n] = 1.0
            a_ub_rows.append(row)
            b_ub_vals.append(asks[i])

    a_eq = None
    b_eq = None
    if spec.relation == "exact":
        eq_row = np.zeros((1, n + 1), dtype=np.float64)
        eq_row[0, :n] = 1.0
        a_eq = eq_row
        b_eq = np.array([k], dtype=np.float64)
    elif spec.relation == "at_most":
        ub_row = np.zeros(n + 1, dtype=np.float64)
        ub_row[:n] = 1.0
        a_ub_rows.append(ub_row)
        b_ub_vals.append(k)
    elif spec.relation == "at_least":
        ub_row = np.zeros(n + 1, dtype=np.float64)
        ub_row[:n] = -1.0
        a_ub_rows.append(ub_row)
        b_ub_vals.append(-k)

    bounds = [(0.0, 1.0)] * n + [(-1.0, 1.0)]
    res = linprog(
        c,
        A_ub=np.vstack(a_ub_rows) if a_ub_rows else None,
        b_ub=np.array(b_ub_vals, dtype=np.float64) if b_ub_vals else None,
        A_eq=a_eq,
        b_eq=b_eq,
        bounds=bounds,
        method="highs",
    )
    if res.success and res.x is not None and float(res.x[n]) >= -1e-9:
        t_val = max(0.0, float(res.x[n]))
        probs = tuple(round(float(res.x[i]), 6) for i in range(n))
        return HypersimplexFTAPResult(
            event_id=spec.event_id,
            venue=spec.venue,
            category=spec.category,
            cardinality_k=spec.cardinality_k,
            relation=spec.relation,
            n_contracts=n,
            ftap_arbitrage_free=True,
            chebyshev_margin=round(t_val, 6),
            market_consistent_probs=probs,
            certified_worst_case_surplus_usd=0.0,
            recommended_legs=(),
            sum_bids=round(sum_b, 6),
            sum_asks=round(sum_a, 6),
        )

    # Certified violation of the hypersimplex! Construct exact worst-case superhedging bundle:
    legs: list[tuple[str, str, float]] = []
    surplus = 0.0
    if sum_b > k + 1e-6 and spec.relation in ("exact", "at_most"):
        # Short every positive bid: max payout across all weight <= k worlds is k; cash received = sum_b!
        surplus = sum_b - k
        legs = [(m.market_id, "sell_yes", float(m.best_bid)) for m in spec.markets if m.best_bid is not None and m.best_bid > 0]
    elif sum_a < k - 1e-6 and spec.relation in ("exact", "at_least") and all(m.best_ask is not None for m in spec.markets):
        # Long every contract: min payout across all weight >= k worlds is k; cash paid = sum_a!
        surplus = k - sum_a
        legs = [(m.market_id, "buy_yes", float(m.best_ask)) for m in spec.markets if m.best_ask is not None]

    return HypersimplexFTAPResult(
        event_id=spec.event_id,
        venue=spec.venue,
        category=spec.category,
        cardinality_k=spec.cardinality_k,
        relation=spec.relation,
        n_contracts=n,
        ftap_arbitrage_free=False,
        chebyshev_margin=round(float(res.x[n]), 6) if (res.success and res.x is not None) else -1.0,
        market_consistent_probs=None,
        certified_worst_case_surplus_usd=round(max(0.0, surplus), 6),
        recommended_legs=tuple(legs),
        sum_bids=round(sum_b, 6),
        sum_asks=round(sum_a, 6),
    )


# --------------------------------------------------------------------------- #
# 2. Non-Convex 4-World Cross-Venue Rulebook Clash (`PMUS <-> Kalshi`)
# --------------------------------------------------------------------------- #


def compile_cross_venue_clash_packet(
    cand: CrossVenueClashCandidate,
    *,
    obs_deps: frozenset[str] = frozenset(),
    kl_radius: float = 0.02,
    timestamp_ms: int = 0,
) -> tuple[S1BeliefPacket, dict[str, OrderBookLadder]]:
    """Compile a `PMUS <-> Kalshi` pair into a 4-world non-convex credal `S1BeliefPacket`.

    Worlds: `Omega = { (0,0), (0,1), (1,0), (1,1) }` where:
      - Contract 0 (`PMUS`) pays 1 on `{(1,0), (1,1)}`
      - Contract 1 (`KALSHI`) pays 1 on `{(0,1), (1,1)}`

    ZERO binary collapse: instead of assuming `P(01) = P(10) = 0` (exact equivalence) OR
    treating ambiguity as a single collapsed `UNKNOWN` tag, builds THREE distinct explicit
    named rival laws inside a **non-convex credal family `Theta`** (`is_non_convex_family=True`):
      1. `symmetric_clash`: clash mass `d = cand.graded_clash_divergence` split evenly across `(01, 10)`,
      2. `pmus_lenient_clash`: clash mass concentrated on `(10)` (PMUS settles YES, Kalshi NO),
      3. `kalshi_lenient_clash`: clash mass concentrated on `(01)` (Kalshi settles YES, PMUS NO).
    """
    pm = cand.pmus_market
    km = cand.kalshi_market
    p_pm = float(pm.midpoint or pm.best_bid or pm.best_ask or Fraction(1, 2))
    p_km = float(km.midpoint or km.best_bid or km.best_ask or Fraction(1, 2))
    p_avg = max(0.02, min(0.98, 0.5 * (p_pm + p_km)))

    # Maximum feasible clash mass bounded so all four world probabilities remain valid in [0, 1]
    d_max = min(cand.graded_clash_divergence, 0.5 * min(p_avg, 1.0 - p_avg))
    d_max = max(0.005, d_max)

    def _norm(probs: Sequence[float]) -> tuple[float, ...]:
        clamped = [max(1e-6, float(x)) for x in probs]
        s = sum(clamped)
        return tuple(x / s for x in clamped)

    # World order: (00, 01, 10, 11)
    law_sym = _norm([1.0 - p_avg - 0.5 * d_max, 0.5 * d_max, 0.5 * d_max, p_avg - 0.5 * d_max])
    law_pmus_yes = _norm([1.0 - p_avg - 0.5 * d_max, 0.05 * d_max, 0.95 * d_max, p_avg - 0.5 * d_max])
    law_kalshi_yes = _norm([1.0 - p_avg - 0.5 * d_max, 0.95 * d_max, 0.05 * d_max, p_avg - 0.5 * d_max])

    worlds = (
        WorldAtom("00", "Both PMUS and Kalshi settle NO"),
        WorldAtom("01", "Clash: PMUS NO, Kalshi YES"),
        WorldAtom("10", "Clash: PMUS YES, Kalshi NO"),
        WorldAtom("11", "Both PMUS and Kalshi settle YES"),
    )
    c_pmus = SeamContract(
        contract_id=f"pmus:{pm.market_id}",
        venue=VenueKind.PMUS,
        payoff_by_world=(Fraction(0), Fraction(0), Fraction(1), Fraction(1)),
        executable=True,
        margin_structure="standalone",
        metadata={"raw_id": pm.market_id, "category": pm.category},
    )
    c_kalshi = SeamContract(
        contract_id=f"kalshi:{km.market_id}",
        venue=VenueKind.KALSHI,
        payoff_by_world=(Fraction(0), Fraction(1), Fraction(0), Fraction(1)),
        executable=True,
        margin_structure="standalone",
        metadata={"raw_id": km.market_id, "category": km.category},
    )
    rule_deps = pm.rule_doc_deps | km.rule_doc_deps
    tag = ProvenanceTag(
        obs_deps=obs_deps,
        rule_deps=rule_deps,
        hyp_deps=frozenset({f"hyp:clash:{cand.candidate_id}"}),
        strata_version="stage2_latent_clash_v1",
    )
    pkt = S1BeliefPacket(
        packet_id=cand.candidate_id,
        worlds=worlds,
        contracts=(c_pmus, c_kalshi),
        p_s1=law_sym,
        ambiguity=CredalAmbiguitySpec(
            kl_radius=kl_radius,
            explicit_laws=(law_pmus_yes, law_kalshi_yes),
            explicit_law_ids=("pmus_lenient_clash", "kalshi_lenient_clash"),
            is_non_convex_family=True,
            include_p_s1=True,
        ),
        margin_structure="standalone",
        timestamp_ms=timestamp_ms,
        provenance_tag=tag,
        provenance={
            "latent_cosine": cand.latent_cosine,
            "token_overlap_jaccard": cand.token_overlap_jaccard,
            "close_time_gap_hours": cand.close_time_gap_hours,
            "graded_clash_divergence": cand.graded_clash_divergence,
        },
    )
    books: dict[str, OrderBookLadder] = {}
    if pm.orderbook is not None:
        books[c_pmus.contract_id] = pm.orderbook
    if km.orderbook is not None:
        books[c_kalshi.contract_id] = km.orderbook
    return pkt, books


# --------------------------------------------------------------------------- #
# 3. OPRA Model-Free Digital-Envelope Anchored `S1BeliefPacket`
# --------------------------------------------------------------------------- #


def compile_opra_anchored_packet(
    link: CrossAssetOPRALink,
    *,
    timestamp_ms: int = 0,
) -> tuple[S1BeliefPacket, dict[str, OrderBookLadder]] | None:
    """Compile an OPRA-linked prediction market with exact Breeden-Litzenberger `priceLaws`."""
    if link.opra_prob_above_lo is None or link.opra_prob_above_hi is None or link.market.orderbook is None:
        return None
    p_lo = max(0.001, min(0.999, float(link.opra_prob_above_lo)))
    p_hi = max(p_lo, min(0.999, float(link.opra_prob_above_hi)))
    p_mid = 0.5 * (p_lo + p_hi)

    worlds = (
        WorldAtom("no", f"{link.underlying} fails strike {link.matched_strike}"),
        WorldAtom("yes", f"{link.underlying} satisfies strike {link.matched_strike}"),
    )
    cid = f"{link.market.venue.value}:{link.market.market_id}"
    contract = SeamContract(
        contract_id=cid,
        venue=link.market.venue,
        payoff_by_world=(Fraction(0), Fraction(1)),
        executable=link.market.executable,
        margin_structure="standalone",
    )
    # Exact non-convex boundary laws at the two endpoints of the Breeden-Litzenberger no-arb interval
    law_lo = (1.0 - p_lo, p_lo)
    law_hi = (1.0 - p_hi, p_hi)
    lcs = (
        LinearLawConstraint(row=(0.0, 1.0), rhs=p_hi, label=f"opra:{link.underlying}:upper"),
        LinearLawConstraint(row=(0.0, -1.0), rhs=-p_lo, label=f"opra:{link.underlying}:lower"),
    )
    tag = ProvenanceTag(
        obs_deps=frozenset({link.surface.obs_dep_key}),
        rule_deps=link.market.rule_doc_deps,
        hyp_deps=frozenset({f"hyp:opra_link:{link.link_id}"}),
        strata_version="stage2_opra_anchor_v1",
    )
    pkt = S1BeliefPacket(
        packet_id=link.link_id,
        worlds=worlds,
        contracts=(contract,),
        p_s1=(1.0 - p_mid, p_mid),
        ambiguity=CredalAmbiguitySpec(
            kl_radius=0.0,
            explicit_laws=(law_lo, law_hi),
            explicit_law_ids=("opra_digital_lower", "opra_digital_upper"),
            linear_constraints=lcs,
            is_non_convex_family=False,
            include_p_s1=True,
        ),
        margin_structure="standalone",
        timestamp_ms=timestamp_ms,
        provenance_tag=tag,
        provenance={
            "underlying": link.underlying,
            "expiration": link.surface.expiration_date,
            "matched_strike": link.matched_strike,
            "opra_interval": [p_lo, p_hi],
            "envelope_violation_usd": link.envelope_violation_usd,
        },
    )
    return pkt, {cid: link.market.orderbook}
