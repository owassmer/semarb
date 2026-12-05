"""Canonical zero-proxy data models for Stage 1 Universal Multi-Asset & Rulebook Ingestion.

Zero category filters, zero regex-based semantic proxies, zero binary collapse of graded
settlement payoffs, and zero `UNEXAMINED` slow-reader triage states.

Every ingested legal rulebook (`contractTermsUrl` PDF, Kalshi CFTC rule text) and external
primary-source signal (SEC EDGAR filing, FRED macro series, NOAA/NWS observation, OPRA
option chain strip, PM_INTL governance clarification) carries a deterministic SHA-256 content
hash that plugs directly into `s1_seam.ProvenanceTag(obs_deps, rule_deps, hyp_deps)`.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
from typing import Any, Mapping, Sequence

from semarb.core.clash_duality import OrderBookLadder
from semarb.dynamic.dated_filtration import VenueKind


def sha256_canonical(payload: Any) -> str:
    """Deterministic SHA-256 hex digest for canonical provenance hashing."""
    if isinstance(payload, bytes):
        raw = payload
    elif isinstance(payload, str):
        raw = payload.encode("utf-8")
    else:
        raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), default=str).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


@dataclass(frozen=True, slots=True)
class VenueFeeSchedule:
    """Empirically calibrated per-venue fee, carry, and clearing-rule parameters.

    Defaults reflect the live production measurements verified on 2026-12-04:
    - PMUS API straight taker: upfront `0.0695 * C * p * (1 - p)` (70% API rebate
      settles out-of-band -> net `0.02085 * C * p * (1 - p)`).
    - PMUS straight maker (`participateDontInitiate=True`): `0` upfront (+ tiered rebates).
    - PMUS native combo maker: `0.03 * C * p * (1 - p)` (no maker rebate).
    - PMUS shared resting buying power: `per_instrument=True` (verified live across all
      categories and even distinct markets inside the same event).
    - PMUS collateral return: `collateral_return_enabled=False` until enabled on account.
    - Kalshi: taker `0.07 * C * p * (1 - p)` (ceil 1c), maker `0`, carry `3.50% APY`,
      explicit event-level `MECNET`/`DIRECNET` collateral return types.
    """

    venue: VenueKind
    taker_coeff_upfront: Fraction
    taker_coeff_net: Fraction
    maker_coeff: Fraction
    combo_maker_coeff: Fraction = Fraction(0)
    carry_apy: Fraction = Fraction(0)
    shared_per_instrument_bp: bool = False
    collateral_return_enabled: bool = False

    def taker_fee_upfront(self, price: Fraction, qty: Fraction = Fraction(1)) -> Fraction:
        return self.taker_coeff_upfront * qty * price * (Fraction(1) - price)

    def taker_fee_net(self, price: Fraction, qty: Fraction = Fraction(1)) -> Fraction:
        return self.taker_coeff_net * qty * price * (Fraction(1) - price)

    def maker_fee(self, price: Fraction, qty: Fraction = Fraction(1), *, is_combo: bool = False) -> Fraction:
        coeff = self.combo_maker_coeff if is_combo else self.maker_coeff
        return coeff * qty * price * (Fraction(1) - price)

    def fee_reserve(
        self, quantity: Fraction, price: Fraction, side: str, post_only: bool, is_combo: bool = False,
        *, taker_coefficient: Fraction | None = None,
    ) -> Fraction:
        """Native upper fee bound across prices the limit admits, including venue rounding."""
        lo, hi = (Fraction(0), price) if side == "buy_yes" else (price, Fraction(1))
        peak = max(lo, min(Fraction(1, 2), hi))
        if self.venue is VenueKind.PMUS:
            if post_only and not is_combo:
                return Fraction(0)
            if post_only:
                return 2 * self.maker_fee(peak, quantity, is_combo=True)
            coeff = self.taker_coeff_upfront if taker_coefficient is None else taker_coefficient
            fee = coeff * quantity * peak * (1 - peak)
            if is_combo:
                combo_peak = max(lo, min(Fraction(1, 5), hi))
                fee += quantity * Fraction(6, 100) * combo_peak * (1 - combo_peak) ** 4
                return 2 * fee
            return round(fee, 2)
        if self.venue is VenueKind.KALSHI:
            model = self.maker_fee(peak, quantity) if post_only else self.taker_fee_upfront(peak, quantity)
            return model + quantity / 10_000 + Fraction(1, 100)
        raise ValueError(f"No native fee reserve bound for {self.venue.value}")


PMUS_EMPIRICAL_FEES = VenueFeeSchedule(
    venue=VenueKind.PMUS,
    taker_coeff_upfront=Fraction(695, 10_000),
    taker_coeff_net=Fraction(2085, 100_000),
    maker_coeff=Fraction(0),
    combo_maker_coeff=Fraction(3, 100),
    carry_apy=Fraction(0),
    shared_per_instrument_bp=True,
    collateral_return_enabled=False,
)

KALSHI_EMPIRICAL_FEES = VenueFeeSchedule(
    venue=VenueKind.KALSHI,
    taker_coeff_upfront=Fraction(7, 100),
    taker_coeff_net=Fraction(7, 100),
    maker_coeff=Fraction(0),
    combo_maker_coeff=Fraction(0),
    carry_apy=Fraction(35, 1000),
    shared_per_instrument_bp=False,
    collateral_return_enabled=True,
)

PM_INTL_NON_EXEC_FEES = VenueFeeSchedule(
    venue=VenueKind.PM_INTL_SIGNAL,
    taker_coeff_upfront=Fraction(0),
    taker_coeff_net=Fraction(0),
    maker_coeff=Fraction(0),
    combo_maker_coeff=Fraction(0),
    carry_apy=Fraction(0),
    shared_per_instrument_bp=False,
    collateral_return_enabled=False,
)


@dataclass(frozen=True, slots=True)
class RulebookDocument:
    """Content-addressed authoritative legal rulebook or product specification.

    Feeds `s1_seam.ProvenanceTag.rule_deps` via `content_sha256` so any silent rulebook
    amendment triggers exact O(1) ATMS cache invalidation downstream.
    """

    doc_id: str
    source_kind: str  # "pmus_product_terms_pdf" | "kalshi_cftc_rules" | "external_statute"
    uri: str
    title: str
    raw_text: str
    content_sha256: str
    structured_sections: Mapping[str, str] = field(default_factory=dict)
    source_agencies: tuple[str, ...] = ()
    retrieved_at_ms: int = 0

    @property
    def rule_dep_key(self) -> str:
        return f"rule:{self.doc_id}:{self.content_sha256[:16]}"

    @property
    def version_id(self) -> str:
        return sha256_canonical((
            self.doc_id, self.content_sha256, self.source_kind, self.uri, self.title,
            sha256_canonical(self.raw_text), sha256_canonical(json.dumps(dict(self.structured_sections), sort_keys=True)),
            json.dumps(list(self.source_agencies)),
        ))


@dataclass(frozen=True, slots=True)
class ExternalSignalRecord:
    """Structured primary-source observation outside prediction markets.

    Covers SEC EDGAR filings (8-K/S-1/S-4/10-K/DEF 14A), FRED macro/Treasury series,
    NOAA/NWS station observations, OPRA model-free option-surface bounds, and
    PM_INTL non-executable clarification alerts.
    """

    signal_id: str
    source_family: str  # "sec_edgar" | "fred" | "noaa_nws" | "opra_options" | "pm_intl_clarification"
    entity_key: str
    observed_at_ms: int
    content_sha256: str
    payload: Mapping[str, Any] = field(default_factory=dict)
    uri: str = ""
    published_at_ms: int | None = None
    effective_at_ms: int | None = None
    revises: tuple[str, ...] = ()

    @property
    def obs_dep_key(self) -> str:
        return f"obs:{self.source_family}:{self.signal_id}:{self.content_sha256}"


@dataclass(frozen=True, slots=True)
class OPRADigitalBound:
    """Model-free Breeden-Litzenberger no-arbitrage digital probability interval `[p_lo, p_hi]`
    at strike `K` implied directly from adjacent US OPRA option quotes (zero Black-Scholes!).

    By convexity of European/forward call & put prices in strike:
      For strikes K_1 < K < K_2,
        (P(K) - P(K_1)) / (K - K_1) <= Q(S_T <= K) <= (P(K_2) - P(K)) / (K_2 - K)
      and therefore
        Q(S_T >= K) = 1 - Q(S_T < K) lies in [1 - slope_right, 1 - slope_left]
      (clipped to [0, 1] and discounted by exact forward factor).
    """

    underlying: str
    expiration_date: str
    strike: Fraction
    spot_price: Fraction
    risk_free_apy: Fraction
    prob_above_lo: Fraction
    prob_above_hi: Fraction
    left_strike: Fraction
    right_strike: Fraction
    dte_days: int


@dataclass(frozen=True, slots=True)
class OPRACrossAssetSnapshot:
    """Complete model-free US OPRA snapshot for one underlying (both ES tail bound and digital CDF bounds)."""

    underlying: str
    expiration_date: str
    spot_price: Fraction
    risk_free_apy: Fraction
    dte_days: int
    quotes_used: int
    es95_upper_bound_usd: Fraction | None
    es95_upper_bound_pct: float | None
    digital_bounds: tuple[OPRADigitalBound, ...]
    retrieved_at_ms: int
    content_sha256: str

    @property
    def obs_dep_key(self) -> str:
        return f"obs:opra:{self.underlying}:{self.expiration_date}:{self.content_sha256[:16]}"


@dataclass(frozen=True, slots=True)
class UniversalMarket:
    """Category-agnostic canonical contract representation across all venues."""

    venue: VenueKind
    market_id: str
    event_id: str
    category: str
    title: str
    executable: bool = True
    subcategory: str = ""
    subtitle: str = ""
    clearing_structure: str = "standalone"  # "standalone" | "mutually_exclusive" | "directional_ladder" | "native_combo"
    best_bid: Fraction | None = None
    best_ask: Fraction | None = None
    bid_qty: Fraction = Fraction(0)
    ask_qty: Fraction = Fraction(0)
    orderbook: OrderBookLadder | None = None
    close_time_ms: int | None = None
    first_seen_ms: int = 0
    is_novel_listing: bool = False
    fee_schedule: VenueFeeSchedule | None = None
    contract_terms_url: str = ""
    rules_text: str = ""
    settlement_sources: tuple[str, ...] = ()
    rule_doc_deps: frozenset[str] = frozenset()
    external_obs_deps: frozenset[str] = frozenset()
    numeric_threshold: Fraction | None = None
    threshold_direction: str = ""  # "above" | "below" | "range" | ""
    min_trade_qty: Fraction = Fraction(1, 100)
    combo_enabled_flag: bool = False
    metadata: Mapping[str, Any] = field(default_factory=dict)
    book_received_at_ms: int | None = None
    book_venue_at_ms: int | None = None

    def __post_init__(self) -> None:
        # Enforce hard US compliance invariant (`executable_subset_monotone`).
        if self.venue == VenueKind.PM_INTL_SIGNAL and self.executable:
            object.__setattr__(self, "executable", False)

    @property
    def spread(self) -> Fraction | None:
        if self.best_bid is not None and self.best_ask is not None and self.best_ask >= self.best_bid:
            return self.best_ask - self.best_bid
        return None

    @property
    def midpoint(self) -> Fraction | None:
        if self.best_bid is not None and self.best_ask is not None:
            return (self.best_bid + self.best_ask) / 2
        return None

    def listing_terms(self) -> dict[str, Any]:
        """Listing assertions that survive updates to books, positions, and exchange prints."""
        return {
            "title": self.title, "subtitle": self.subtitle, "subcategory": self.subcategory,
            "listing_description": self.metadata.get("listing_description"),
            "typed_terms": self.metadata.get("typed_terms"), "rule_deps": sorted(self.rule_doc_deps),
            "settlement_sources": list(self.settlement_sources), "terms_url": self.contract_terms_url,
            "close_time_ms": self.close_time_ms, "clearing_structure": self.clearing_structure,
            "numeric_threshold": str(self.numeric_threshold) if self.numeric_threshold is not None else None,
            "threshold_direction": self.threshold_direction, "min_trade_qty": str(self.min_trade_qty),
            "combo_enabled": self.combo_enabled_flag, "executable": self.executable,
        }

    def listing_version(
        self, terms: Mapping[str, Any], rulebook_version: str | None, inline_body: str | None,
    ) -> str:
        return sha256_canonical((self.venue.value, self.market_id, terms, rulebook_version, inline_body))


@dataclass(frozen=True, slots=True)
class UniversalEvent:
    """Single clearing event grouping all child `UniversalMarket` contracts."""

    venue: VenueKind
    event_id: str
    category: str
    title: str
    markets: tuple[UniversalMarket, ...]
    mutually_exclusive: bool = False
    collateral_return_type: str = ""  # "", "MECNET", "DIRECNET", "PMUS_ME", "PMUS_DIR"
    settlement_sources: tuple[str, ...] = ()
    rule_doc_deps: frozenset[str] = frozenset()
    first_seen_ms: int = 0
    is_novel_listing: bool = False
    metadata: Mapping[str, Any] = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class LiveRFQLeg:
    """Single leg of a Polymarket US native combo / RFQ."""

    market_id: str
    side: str  # "SIDE_BUY" | "SIDE_SELL"
    best_bid: Fraction | None = None
    best_ask: Fraction | None = None
    bid_qty: Fraction = Fraction(0)
    ask_qty: Fraction = Fraction(0)
    category: str = ""


@dataclass(frozen=True, slots=True)
class LiveRFQObservation:
    """Live customer RFQ streaming from `GET /v1/rfqs` with straight-leg books attached.

    NOTE (PMUS Rule 5.3(n)(ii)): Competing quotes on an RFQ are strictly private to the
    Requester and the Exchange. `existing_quote_count` reflects ONLY quotes visible to the
    authenticated participant (`quotes_queried=True`), NEVER competing market-maker quotes!
    """

    rfq_id: str
    combo_symbol: str
    cash_order_qty_usd: Fraction | None
    legs: tuple[LiveRFQLeg, ...]
    status: str
    tick_size: Fraction
    existing_quote_count: int
    best_existing_quote: Fraction | None
    created_at_ms: int
    observed_at_ms: int
    order_qty_contracts: Fraction | None = None
    quotes_queried: bool = False
    quote_visibility: str = "private_to_requester"


@dataclass(frozen=True, slots=True)
class PublicRFQTradePrint:
    """Anonymous public RFQ-originated fill from `GET /v1/rfqs/trades` (empirical demand evidence)."""

    trade_id: str
    combo_symbol: str
    price: Fraction
    qty_decimal: Fraction
    aggressor_side: str
    executed_at_ms: int
    matched_legs: tuple[tuple[str, str], ...] = ()


@dataclass(frozen=True, slots=True)
class CatalogCoverageCertificate:
    """Fail-closed completeness certificate for one captured snapshot (`s1-lab/CorpusClosure.lean`).

    Guarantees we NEVER silently treat a truncated catalog slice as the full exchange:
    `pmus_catalog_complete` / `kalshi_catalog_complete` are `True` **if and only if**
    pagination ran to natural exchange exhaustion (`len(batch) < limit` / `cursor is None`)
    with ZERO dropped/errored pages and ZERO artificial `max_events` cutoff.
    """

    pmus_catalog_complete: bool
    kalshi_catalog_complete: bool
    pmus_pages_fetched: int
    kalshi_pages_fetched: int
    pmus_total_active_events: int
    pmus_total_active_markets: int
    kalshi_total_active_events: int
    kalshi_total_active_markets: int
    rfqs_paginated_complete: bool = True
    rfq_pages_fetched: int = 1
    rfq_promoted_markets_count: int = 0
    pmus_ws_l2_hydrated_count: int = 0
    kalshi_batch_l2_hydrated_count: int = 0
    sound_screened_me_events_count: int = 0
    sound_screened_dir_events_count: int = 0
    catalog_served_from_cache: bool = False
    pmus_truncated_reason: str = ""
    kalshi_truncated_reason: str = ""
    public_trade_start_ms: int | None = None
    public_trade_end_ms: int | None = None
    public_trade_pages: int = 0
    public_trade_window_complete: bool = False
    public_trades_with_terms: int = 0
    capture_completed_at_ms: int | None = None
    external_source_coverage: Mapping[str, Any] = field(default_factory=dict)

    @property
    def is_complete(self) -> bool:
        return self.pmus_catalog_complete and self.kalshi_catalog_complete


def is_event_cardinality_certified(
    ev: UniversalEvent,
    *,
    verified_event_ids: frozenset[str] = frozenset(),
) -> tuple[bool, str]:
    """Single canonical governing-certification predicate shared across compiler, world model, and controller.

    Returns `(is_certified, certification_source)` strictly for certified payout **upper** bounds
    (`sum y_i <= k` or `sum y_i = k`):
    0. Hard reject (`False`, `"lower_bound_only_no_upper_bound"`) whenever
       `ev.metadata["cardinality_relation"] == "at_least"` (Lean `lower_bound_cannot_certify_short_basket`:
       a lower bound `sum y_i >= k` admits `y = 1` everywhere and NEVER certifies a short basket!).
    1. Explicit caller / `s1-lab` verified event ID (`ev.event_id in verified_event_ids`),
    2. Verified listing-scoped cryptographic settlement binding
       (`ev.metadata["cardinality_bound_source"].startswith("settlement_binding:")`),
    3. Explicit governing-semantics certificate in `ev.metadata["cardinality_verified"] == True`,
    4. Exchange-enforced Kalshi clearing mutual exclusivity (`KALSHI` + `mutually_exclusive` + `MECNET`),
    5. Mathematically verified PMUS pairwise strictly disjoint typed `assetPriceTerms` ranges
       (`PMUS` + `mutually_exclusive` + `typed_disjoint_ranges_verified == True`).

    NOTE: Certifying an event's identity NEVER collapses its surviving `admissible_k_bounds`
    family — every consumer must still size short liability against `max(admissible_k_bounds)`
    (Lean `admissible_upper_bound_family_governed_by_max`).
    NEVER certifies from English substring matching, slug heuristics, or hardcoded PDF whitelists.
    """
    meta = ev.metadata if isinstance(ev.metadata, Mapping) else {}
    if str(meta.get("cardinality_relation") or "") == "at_least":
        return False, "lower_bound_only_no_upper_bound"
    binding_src = str(meta.get("cardinality_bound_source") or "")
    if binding_src.startswith("settlement_binding:"):
        return True, binding_src
    if ev.event_id in verified_event_ids:
        return True, "explicit_verified_event_id"
    if bool(meta.get("cardinality_verified", False)):
        return True, str(meta.get("cardinality_source") or "explicit_governing_metadata")
    if (
        ev.venue is VenueKind.KALSHI
        and ev.mutually_exclusive
        and ev.collateral_return_type == "MECNET"
    ):
        return True, "kalshi_exchange_mecnet"
    if (
        ev.venue is VenueKind.PMUS
        and ev.mutually_exclusive
        and meta.get("typed_disjoint_ranges_verified") is True
    ):
        return True, "pmus_typed_disjoint_ranges"
    return False, "unverified_open_world"


def sound_me_event_has_potential_surplus(
    ev: UniversalEvent,
    *,
    fees: VenueFeeSchedule | None = None,
    cardinality_k: int = 1,
    include_fees: bool = False,
    check_long_partition: bool = True,
) -> tuple[bool, float, float]:
    """Exact O(n) lossless upper-bound screen for mutually-exclusive / top-k events.

    Because every sorted L2 ladder satisfies `bid_0 >= bid_1 >= ...` and `ask_0 <= ask_1 <= ...`,
    and for all exchange fee coefficients `c in [0, 1)` BOTH `p -> p - c p (1 - p)` and
    `p -> p + c p (1 - p)` are strictly increasing on `[0, 1]`, the top-of-book sums provide
    mathematically exact upper bounds on EVERY deeper L2 tier:
      - Short-YES sub-basket surplus > 0 implies `sum(effective_bid_i) > cardinality_k`.
      - Long-YES full-partition surplus > 0 implies every market has an ask AND
        `sum(effective_ask_i) < cardinality_k`.
    Returns `(can_have_surplus, raw_bid_sum, raw_ask_sum)` with ZERO false negatives (`TV = 0`).
    """
    raw_bid_sum = 0.0
    raw_ask_sum = 0.0
    eff_bid_sum = 0.0
    eff_ask_sum = 0.0
    all_have_ask = True
    any_crossed = False
    exec_count = 0

    for m in ev.markets:
        if not m.executable:
            all_have_ask = False
            continue
        exec_count += 1
        bb = m.best_bid
        ba = m.best_ask
        if bb is not None and ba is not None and bb > ba:
            any_crossed = True
        if bb is not None:
            fb = float(bb)
            raw_bid_sum += fb
            if include_fees and fees is not None:
                eff_bid_sum += max(0.0, float(bb - fees.taker_fee_upfront(bb)))
            else:
                eff_bid_sum += fb
        if ba is not None:
            fa = float(ba)
            raw_ask_sum += fa
            if include_fees and fees is not None:
                eff_ask_sum += float(ba + fees.taker_fee_upfront(ba))
            else:
                eff_ask_sum += fa
        else:
            all_have_ask = False

    if exec_count < 2:
        return False, raw_bid_sum, raw_ask_sum
    k_f = float(max(1, cardinality_k))
    short_possible = eff_bid_sum > k_f + 1e-9
    long_possible = check_long_partition and all_have_ask and (eff_ask_sum < k_f - 1e-9)
    return (any_crossed or short_possible or long_possible), raw_bid_sum, raw_ask_sum


def sound_ladder_has_monotone_violation(ev: UniversalEvent) -> bool:
    """Exact O(m log m) mathematical iff for directional / deadline monotone ladder arbitrage.

    Screens ALL THREE monotone orientations independently (`above`, `below`, and `PMUS_TIME_LADDER`
    — never silently dropping one orientation when both exist in the same event!), and aggregates
    `(max_bid(K), min_ask(K))` across ALL executable contracts sharing the SAME strike `K`
    (flagging same-strike cross-contract arbitrage `max_bid(K) > min_ask(K)` immediately too!).

    A monotone probability vector `1 >= p_0 >= p_1 >= ... >= p_{m-1} >= 0` satisfying
    `max_bid(K_i) <= p_i <= min_ask(K_i)` exists **if and only if** `max_bid(K_j) <= min_ask(K_i)`
    for every `i <= j` (equivalently `max_bid(K_j) <= prefix_min_ask_j`). Zero false negatives.
    """

    def _family_violated(keyed_markets: Sequence[tuple[Any, UniversalMarket]]) -> bool:
        if len(keyed_markets) < 2:
            return False
        # Aggregate (max_bid, min_ask) at each distinct threshold key so duplicate-strike contracts
        # are NEVER dropped and same-strike arb (`max_bid > min_ask`) is caught in O(1)!
        agg: dict[Any, tuple[Fraction | None, Fraction | None]] = {}
        for k_val, m in keyed_markets:
            prev_b, prev_a = agg.get(k_val, (None, None))
            nb = m.best_bid if (prev_b is None or (m.best_bid is not None and m.best_bid > prev_b)) else prev_b
            na = m.best_ask if (prev_a is None or (m.best_ask is not None and m.best_ask < prev_a)) else prev_a
            agg[k_val] = (nb, na)

        prefix_min_ask: Fraction | None = None
        for _, (max_b, min_a) in sorted(agg.items(), key=lambda kv: kv[0]):
            if min_a is not None:
                if prefix_min_ask is None or min_a < prefix_min_ask:
                    prefix_min_ask = min_a
            if max_b is not None and prefix_min_ask is not None and max_b > prefix_min_ask:
                return True
        return False

    above_pairs = [
        (m.numeric_threshold, m)
        for m in ev.markets
        if m.executable and m.numeric_threshold is not None and m.threshold_direction == "above"
        and (m.best_bid is not None or m.best_ask is not None)
    ]
    if _family_violated(above_pairs):
        return True

    below_pairs = [
        (-m.numeric_threshold, m)
        for m in ev.markets
        if m.executable and m.numeric_threshold is not None and m.threshold_direction == "below"
        and (m.best_bid is not None or m.best_ask is not None)
    ]
    if _family_violated(below_pairs):
        return True

    if ev.collateral_return_type == "PMUS_TIME_LADDER":
        time_pairs = [
            (-m.close_time_ms, m)
            for m in ev.markets
            if m.executable and m.close_time_ms is not None
            and (m.best_bid is not None or m.best_ask is not None)
        ]
        if _family_violated(time_pairs):
            return True

    return False


@dataclass(frozen=True, slots=True)
class UniversalSnapshot:
    """Complete point-in-time cross-venue, cross-category, cross-asset & external-rulebook snapshot."""

    snapshot_id: str
    captured_at_ms: int
    events: tuple[UniversalEvent, ...]
    rfqs: tuple[LiveRFQObservation, ...] = ()
    rfq_trades: tuple[PublicRFQTradePrint, ...] = ()
    rulebooks: Mapping[str, RulebookDocument] = field(default_factory=dict)
    external_signals: tuple[ExternalSignalRecord, ...] = ()
    opra_surfaces: Mapping[str, OPRACrossAssetSnapshot] = field(default_factory=dict)
    novel_event_ids: frozenset[str] = frozenset()
    novel_market_ids: frozenset[str] = frozenset()
    invalidated_rule_deps: frozenset[str] = frozenset()
    invalidated_obs_deps: frozenset[str] = frozenset()
    coverage: CatalogCoverageCertificate | None = None
    available_at_ms: int | None = None

    @property
    def as_of_ms(self) -> int:
        if self.available_at_ms is not None:
            return self.available_at_ms
        if self.coverage is not None and self.coverage.capture_completed_at_ms is not None:
            return self.coverage.capture_completed_at_ms
        return self.captured_at_ms

    @property
    def visible_external_signals(self) -> tuple[ExternalSignalRecord, ...]:
        return tuple(
            signal for signal in self.external_signals
            if signal.observed_at_ms <= self.as_of_ms
            and (signal.published_at_ms is None or signal.published_at_ms <= self.as_of_ms)
        )

    @property
    def observation_dependencies(self) -> frozenset[str]:
        return frozenset(s.obs_dep_key for s in self.visible_external_signals).union(
            surface.obs_dep_key for surface in self.opra_surfaces.values()
        )

    @property
    def all_markets(self) -> tuple[UniversalMarket, ...]:
        return tuple(m for ev in self.events for m in ev.markets)

    def listing_versions(
        self, keys: set[tuple[VenueKind, str]],
    ) -> dict[tuple[VenueKind, str], tuple[UniversalMarket, str]]:
        """Bind each named listing to the governing bytes visible at publication."""
        if not keys:
            return {}
        rulebooks: dict[str, tuple[RulebookDocument | None, str | None]] = {}
        result = {}
        for market in self.all_markets:
            key = (market.venue, market.market_id)
            if key not in keys:
                continue
            uri = market.contract_terms_url
            if uri not in rulebooks:
                doc = self.rulebooks.get(uri)
                if doc is not None and doc.retrieved_at_ms > self.as_of_ms:
                    doc = None
                rulebooks[uri] = (doc, doc.version_id if doc else None)
            doc, version = rulebooks[uri]
            inline_body = None if doc and market.rules_text == doc.raw_text else sha256_canonical(market.rules_text)
            result[key] = (market, market.listing_version(market.listing_terms(), version, inline_body))
        return result

    def category_summary(self) -> dict[str, dict[str, int]]:
        out: dict[str, dict[str, int]] = {}
        for ev in self.events:
            v_key = ev.venue.value
            bucket = out.setdefault(v_key, {})
            bucket[ev.category] = bucket.get(ev.category, 0) + len(ev.markets)
        return out
