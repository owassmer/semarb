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
from typing import Any, Mapping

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

    @property
    def obs_dep_key(self) -> str:
        return f"obs:{self.source_family}:{self.entity_key}:{self.content_sha256[:16]}"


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

    @property
    def all_markets(self) -> tuple[UniversalMarket, ...]:
        return tuple(m for ev in self.events for m in ev.markets)

    def category_summary(self) -> dict[str, dict[str, int]]:
        out: dict[str, dict[str, int]] = {}
        for ev in self.events:
            v_key = ev.venue.value
            bucket = out.setdefault(v_key, {})
            bucket[ev.category] = bucket.get(ev.category, 0) + len(ev.markets)
        return out
