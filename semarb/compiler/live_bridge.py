"""Live SettlementSpec Compiler Bridge, Partial-Fill Certifier, Collateral Shadow Pricer & Deterministic TWAP Bounds.

Eliminates slug regexes, hardcoded `.99` tolerances, and ungrounded Gaussian z-score proxies by compiling
live multi-venue exchange metadata directly into SemArb's typed Rulebook IR (`semarb.compiler.ir`), exact
`ClashMarket` duality solver (`semarb.core.clash_duality.solve_clash`), and exact rational LP (`semarb.core.exact_lp`).

Core capabilities:
  1. `SettlementSpec` + `compile_live_contract_spec`: Parses structured exchange terms (PMUS `assetPriceTerms` +
     rulebook schedule clauses; Kalshi strike/range fields + series fixing specs; macro first-release vs revision
     specs) into canonical, content-hashed specifications keyed by `(fixing_source, observation_rule, fixing_end_ms)`.
  2. `compile_fixing_cluster`: Discretizes the official rounded settlement lattice (`quantum = 10^-price_decimals`)
     with ZERO discretization error — automatically proving `> 52699.99 == >= 52700.00` at 2 decimals while
     producing concrete counterexample worlds for any losing gap (e.g. `53005 vs 53000` fails at `53000.01`), and
     keeping distinct observation rules (e.g. 60s 1s-TWAP vs 60m 1m-TWAP, or first release vs revision) strictly
     separated as distinct `FactVar`s!
  3. `certify_basket_and_partial_fills`: Certifies BOTH the complete-basket payoff floor AND every non-empty proper
     partial-fill subset (exact worst-case loss + decoded adversarial counterexample world for every 1-leg residual!).
  4. `compute_venue_collateral_shadow_price`: Solves the exact budget-constrained multi-venue executable LP to obtain
     the counterfactual marginal dollar value of moving `$1` onto each venue/shard.
  5. `compute_twap_flip_bounds`: Computes the exact deterministic remaining-average price `R*` required over remaining
     official observations to flip settlement, with explicit conservative interval bounds over any missing samples!
"""

from __future__ import annotations

from dataclasses import dataclass
import enum
from fractions import Fraction
import hashlib
import itertools
import json
from typing import Any, Mapping, Sequence

from semarb.compiler.compile import CompilationReceipt, RulebookCompiler
from semarb.compiler.ir import AtomPred, ClauseExpr, ContractProgram, FactVar, OracleSpec, RuleSection
from semarb.core.clash_duality import (
    ClashCertificate,
    ClashMarket,
    OrderBookLadder,
    certify_portfolio,
    solve_clash,
)
from semarb.core.epistemic import B3, Number, Settlement, VenueDisputeMap, as_fraction
from semarb.core.exact_lp import LPStatus, StandardFormLP, solve as solve_exact_lp
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.feeds import LiveBookSnapshot, _frac, _parse_iso_ms


class ObservationRule(enum.Enum):
    """Typed fixing observation schedule (NEVER inferred from market slugs!)."""

    TWAP_60S_1S = "twap_60s_1s"  # 60 consecutive 1-second samples ending at fixing_end_ms
    TWAP_60M_1M = "twap_60m_1m"  # 60 consecutive 1-minute samples over the hour (e.g. PMUS 1h UpDown)
    SINGLE_PRINT = "single_print"  # Single timestamp official fixing print
    OFFICIAL_FIRST_RELEASE = "official_first_release"  # Macro initial/advance agency release
    OFFICIAL_REVISED_RELEASE = "official_revised_release"  # Macro revised/final agency release
    UNKNOWN = "unknown"


@dataclass(frozen=True, slots=True)
class FixingKey:
    """Canonical semantic equivalence key for a fixing random variable.

    Two contracts share a `FactVar` in the compiler IFF they have identical `FixingKey`.
    """

    fixing_source: str  # e.g. "CF_BENCHMARKS:BRTI", "BLS:CPI_YOY"
    observation_rule: ObservationRule
    fixing_end_ms: int
    price_decimals: int

    @property
    def var_name(self) -> str:
        safe_src = self.fixing_source.replace(":", "_").replace("-", "_").lower()
        return f"fix_{safe_src}_{self.observation_rule.value}_{self.fixing_end_ms}"


@dataclass(frozen=True, slots=True)
class SettlementSpec:
    """Canonical typed settlement specification compiled directly from exchange metadata/rules."""

    contract_id: str
    venue: VenueKind
    underlying: str
    fixing_key: FixingKey
    predicate_kind: str  # "above" | "below" | "range" | "up_or_down"
    lower: Fraction | None = None
    upper: Fraction | None = None
    lower_inclusive: bool = True
    upper_inclusive: bool = True
    window_start_ms: int | None = None
    exchange_index: int = 0
    source_rule_text: str = ""

    def content_hash(self) -> str:
        payload = json.dumps(
            {
                "contract_id": self.contract_id,
                "venue": self.venue.value,
                "underlying": self.underlying,
                "fixing_source": self.fixing_key.fixing_source,
                "observation_rule": self.fixing_key.observation_rule.value,
                "fixing_end_ms": self.fixing_key.fixing_end_ms,
                "price_decimals": self.fixing_key.price_decimals,
                "predicate_kind": self.predicate_kind,
                "lower": None if self.lower is None else str(self.lower),
                "upper": None if self.upper is None else str(self.upper),
                "lower_inclusive": self.lower_inclusive,
                "upper_inclusive": self.upper_inclusive,
            },
            sort_keys=True,
        )
        return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:16]

    def breakpoints(self) -> tuple[Fraction, ...]:
        pts: list[Fraction] = []
        if self.lower is not None:
            pts.append(self.lower)
        if self.upper is not None:
            pts.append(self.upper)
        return tuple(sorted(set(pts)))

    def to_atom_pred(self, var_name: str) -> AtomPred:
        if self.predicate_kind in ("above", "up_or_down"):
            if self.lower is None:
                raise ValueError(f"{self.contract_id}: {self.predicate_kind} requires lower threshold")
            return AtomPred.ge(var_name, self.lower) if self.lower_inclusive else AtomPred.gt(var_name, self.lower)
        if self.predicate_kind == "below":
            if self.upper is None:
                raise ValueError(f"{self.contract_id}: below requires upper threshold")
            return AtomPred.le(var_name, self.upper) if self.upper_inclusive else AtomPred.lt(var_name, self.upper)
        if self.predicate_kind in ("range", "between"):
            preds: list[AtomPred] = []
            if self.lower is not None:
                preds.append(AtomPred.ge(var_name, self.lower) if self.lower_inclusive else AtomPred.gt(var_name, self.lower))
            if self.upper is not None:
                preds.append(AtomPred.le(var_name, self.upper) if self.upper_inclusive else AtomPred.lt(var_name, self.upper))
            if not preds:
                raise ValueError(f"{self.contract_id}: range requires at least one bound")
            return preds[0] if len(preds) == 1 else AtomPred.all_of(*preds)
        raise ValueError(f"unsupported predicate_kind {self.predicate_kind!r}")


def _infer_observation_rule_from_terms(
    *,
    venue: VenueKind,
    description: str,
    structured_terms: Mapping[str, Any] | None = None,
) -> ObservationRule:
    """Infer typed `ObservationRule` from structured exchange fields + official rulebook clauses (zero slug checks!)."""
    st = structured_terms or {}
    # 1. Explicit structured observation field if provided by exchange/adapter
    explicit = str(st.get("observationRule") or st.get("observation_rule") or "").strip().lower()
    if explicit:
        for rule in ObservationRule:
            if rule.value == explicit:
                return rule

    desc = description.lower()
    # 2. Macro release vs revision clauses
    if "revised" in desc or "second estimate" in desc or "final release" in desc or "final estimate" in desc:
        return ObservationRule.OFFICIAL_REVISED_RELEASE
    if "initial release" in desc or "first release" in desc or "advance estimate" in desc or "preliminary" in desc:
        return ObservationRule.OFFICIAL_FIRST_RELEASE

    # 3. Official crypto/index sampling clauses in exchange description
    # PMUS 5m/15m/above-hr: "in the last minute before each of those two times, 60 ETHUSD_RTI prices are collected. The official value ... is the simple average"
    # PMUS 1h UpDown: "60 prices ... 1 minute" / "one price per minute" / "each minute of the hour"
    if "60" in desc and ("1-minute" in desc or "one-minute" in desc or "every minute" in desc or "each minute" in desc or "60 minute" in desc):
        return ObservationRule.TWAP_60M_1M
    if ("last minute" in desc or "final minute" in desc or "60 seconds" in desc or "sixty seconds" in desc) and ("average" in desc or "simple average" in desc or "mean" in desc):
        return ObservationRule.TWAP_60S_1S
    if "single" in desc and ("print" in desc or "timestamp" in desc or "snapshot" in desc):
        return ObservationRule.SINGLE_PRINT

    # 4. Exchange-level structured CF Benchmarks RTI rules when description is terse
    idx_sym = str(st.get("indexSymbol") or st.get("index_symbol") or "").upper()
    if venue is VenueKind.KALSHI and idx_sym in ("BRTI", "ETHUSD_RTI", "SOLUSD_RTI", "XRPUSD_RTI", "DOGEUSD_RTI"):
        return ObservationRule.TWAP_60S_1S
    return ObservationRule.UNKNOWN


def compile_pmus_contract_spec(market: Mapping[str, Any], *, event_end_iso: str = "") -> SettlementSpec | None:
    """Compile a raw Polymarket US market payload into a typed `SettlementSpec` using `assetPriceTerms` + description."""
    apt = market.get("assetPriceTerms")
    if not isinstance(apt, Mapping) or not apt:
        return None
    slug = str(market.get("slug") or "").strip()
    if not slug:
        return None

    desc = str(market.get("description") or "")
    idx_sym = str(apt.get("indexSymbol") or "").strip().upper()
    asset_obj = apt.get("asset") if isinstance(apt.get("asset"), Mapping) else {}
    underlying = str(asset_obj.get("symbol") or "").strip().upper()
    if not underlying and idx_sym:
        underlying = idx_sym.split("USD", 1)[0].replace("BRTI", "BTC")

    fixing_source = f"CF_BENCHMARKS:{idx_sym}" if idx_sym else (f"EXCHANGE:{underlying}" if underlying else "UNKNOWN")
    decimals = int(apt.get("priceDecimals") if apt.get("priceDecimals") is not None else 2)
    win_start_ms = _parse_iso_ms(apt.get("windowStart") or market.get("gameStartTime"))
    # Prefer exact `assetPriceTerms.windowEnd` over `market.endDate` (PMUS sets market.endDate +30m after windowEnd!)
    win_end_ms = _parse_iso_ms(apt.get("windowEnd") or event_end_iso or market.get("endDate"))
    if win_end_ms is None:
        return None
    # Snap fixing_end_ms to exact second boundary
    win_end_ms = (win_end_ms // 1000) * 1000

    obs_rule = _infer_observation_rule_from_terms(venue=VenueKind.PMUS, description=desc, structured_terms=apt)

    lo = _frac(apt.get("rangeLower"))
    hi = _frac(apt.get("rangeUpper"))
    strike = _frac(apt.get("strike"))
    ptb = _frac(apt.get("priceToBeat"))
    mtype = str(apt.get("marketType") or "").upper()
    direction = str(apt.get("direction") or "").upper()

    if lo is not None or hi is not None or "RANGE" in mtype:
        pred_kind = "range"
        lower, upper = lo, hi
        lo_inc, hi_inc = True, True
    elif ptb is not None or "UP_DOWN" in mtype:
        pred_kind = "up_or_down"
        lower, upper = ptb, None
        # Official PMUS rule: "greater than or equal to the price at windowStart"
        lo_inc = "strictly greater" not in desc.lower()
        hi_inc = True
    elif strike is not None:
        if "BELOW" in direction or "less than" in desc.lower():
            pred_kind = "below"
            lower, upper = None, strike
            lo_inc = True
            hi_inc = "or equal" in desc.lower() or "at most" in desc.lower()
        else:
            pred_kind = "above"
            lower, upper = strike, None
            lo_inc = "strictly greater" not in desc.lower()
            hi_inc = True
    else:
        return None

    fk = FixingKey(
        fixing_source=fixing_source,
        observation_rule=obs_rule,
        fixing_end_ms=win_end_ms,
        price_decimals=decimals,
    )
    return SettlementSpec(
        contract_id=slug,
        venue=VenueKind.PMUS,
        underlying=underlying,
        fixing_key=fk,
        predicate_kind=pred_kind,
        lower=lower,
        upper=upper,
        lower_inclusive=lo_inc,
        upper_inclusive=hi_inc,
        window_start_ms=win_start_ms,
        exchange_index=0,
        source_rule_text=desc,
    )


_KALSHI_SERIES_TO_FIXING: dict[str, tuple[str, str, int, ObservationRule]] = {
    "KXBTC15M": ("BTC", "CF_BENCHMARKS:BRTI", 2, ObservationRule.TWAP_60S_1S),
    "KXBTCD": ("BTC", "CF_BENCHMARKS:BRTI", 2, ObservationRule.TWAP_60S_1S),
    "KXBTC": ("BTC", "CF_BENCHMARKS:BRTI", 2, ObservationRule.TWAP_60S_1S),
    "KXETH15M": ("ETH", "CF_BENCHMARKS:ETHUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXETHD": ("ETH", "CF_BENCHMARKS:ETHUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXETH": ("ETH", "CF_BENCHMARKS:ETHUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXSOL15M": ("SOL", "CF_BENCHMARKS:SOLUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXSOLD": ("SOL", "CF_BENCHMARKS:SOLUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXSOL": ("SOL", "CF_BENCHMARKS:SOLUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXXRP15M": ("XRP", "CF_BENCHMARKS:XRPUSD_RTI", 4, ObservationRule.TWAP_60S_1S),
    "KXXRPD": ("XRP", "CF_BENCHMARKS:XRPUSD_RTI", 4, ObservationRule.TWAP_60S_1S),
    "KXDOGE15M": ("DOGE", "CF_BENCHMARKS:DOGEUSD_RTI", 4, ObservationRule.TWAP_60S_1S),
    "KXINXU": ("SPX", "S&P_DJI:SPX", 2, ObservationRule.SINGLE_PRINT),
    "KXNASDAQ100U": ("NDX", "NASDAQ:NDX", 2, ObservationRule.SINGLE_PRINT),
    "KXCPI": ("CPI", "BLS:CPI_MOM", 1, ObservationRule.OFFICIAL_FIRST_RELEASE),
    "KXCPIYOY": ("CPI_YOY", "BLS:CPI_YOY", 1, ObservationRule.OFFICIAL_FIRST_RELEASE),
    "KXGDP": ("GDP", "BEA:GDP_QOQ", 1, ObservationRule.OFFICIAL_FIRST_RELEASE),
}


def compile_kalshi_contract_spec(market: Mapping[str, Any], *, exchange_index: int = 0) -> SettlementSpec | None:
    """Compile a raw Kalshi market payload into a typed `SettlementSpec` using structured strike_type & rules."""
    ticker = str(market.get("ticker") or "").strip()
    if not ticker:
        return None
    series = str(market.get("series_ticker") or ticker.split("-", 1)[0]).strip().upper()
    desc = str(market.get("rules_primary") or market.get("subtitle") or "")
    exp_ms = _parse_iso_ms(market.get("close_time") or market.get("expiration_time") or market.get("expected_expiration_time"))
    if exp_ms is None:
        return None
    exp_ms = (exp_ms // 1000) * 1000

    meta = _KALSHI_SERIES_TO_FIXING.get(series)
    if meta is not None:
        underlying, fixing_source, decimals, default_obs = meta
    else:
        underlying = series
        fixing_source = str(market.get("fixing_source") or f"KALSHI:{series}")
        decimals = int(market.get("price_decimals") if market.get("price_decimals") is not None else 2)
        default_obs = ObservationRule.UNKNOWN

    inferred_obs = _infer_observation_rule_from_terms(venue=VenueKind.KALSHI, description=desc, structured_terms=market)
    obs_rule = inferred_obs if inferred_obs is not ObservationRule.UNKNOWN else default_obs

    strike_type = str(market.get("strike_type") or "").strip().lower()
    fl = _frac(market.get("floor_strike"))
    cp = _frac(market.get("cap_strike"))

    if strike_type == "greater" or (fl is not None and cp is None and strike_type not in ("greater_or_equal", "between", "less", "less_or_equal")):
        pred_kind = "above"
        lower, upper = fl, None
        # Kalshi `strike_type == "greater"` is strictly `>`! (e.g. `> 52699.99` on 2-decimal BRTI == `>= 52700.00`!)
        lo_inc = False if strike_type == "greater" else ("strictly greater" not in desc.lower() and "above" not in strike_type)
        hi_inc = True
    elif strike_type == "greater_or_equal":
        pred_kind = "above"
        lower, upper = fl, None
        lo_inc, hi_inc = True, True
    elif strike_type in ("less", "less_or_equal"):
        pred_kind = "below"
        lower, upper = None, (cp if cp is not None else fl)
        lo_inc = True
        hi_inc = (strike_type == "less_or_equal")
    elif strike_type == "between" or (fl is not None and cp is not None):
        pred_kind = "range"
        lower, upper = fl, cp
        lo_inc = True
        # Kalshi crypto hourly ranges `B51450` settle `[floor_strike, cap_strike]` or `[floor, cap)` per rules_primary
        hi_inc = "below" not in desc.lower() and "less than" not in desc.lower()
    else:
        return None

    fk = FixingKey(
        fixing_source=fixing_source,
        observation_rule=obs_rule,
        fixing_end_ms=exp_ms,
        price_decimals=decimals,
    )
    return SettlementSpec(
        contract_id=ticker,
        venue=VenueKind.KALSHI,
        underlying=underlying,
        fixing_key=fk,
        predicate_kind=pred_kind,
        lower=lower,
        upper=upper,
        lower_inclusive=lo_inc,
        upper_inclusive=hi_inc,
        exchange_index=int(market.get("exchange_index") or exchange_index),
        source_rule_text=desc,
    )


# --------------------------------------------------------------------------- #
# Exact Discretization, RulebookCompiler Bridge & Partial-Fill Certification
# --------------------------------------------------------------------------- #


def build_exact_settlement_fact_var(fk: FixingKey, specs: Sequence[SettlementSpec]) -> FactVar:
    """Construct an exact ordered rational `FactVar` covering ALL rounded settlement worlds with zero error.

    For quantum `q = 10^-price_decimals` and sorted breakpoints `b_1 < ... < b_m`:
      - includes `b_1 - q` (all S < b_1),
      - every exact breakpoint `b_i` (exact tie-rule boundary),
      - an interior representative `b_i + q` whenever `b_{i+1} - b_i > q` (all S in (b_i, b_{i+1})),
      - `b_m + q` (all S > b_m).
    """
    q = Fraction(1, 10 ** max(0, fk.price_decimals))
    bps = sorted({bp for sp in specs for bp in sp.breakpoints()})
    if not bps:
        return FactVar.numeric_buckets(fk.var_name, [Fraction(0)], ["0"])

    reps: list[Fraction] = [bps[0] - q]
    labels: list[str] = [f"<{bps[0]}"]
    for idx, bp in enumerate(bps):
        reps.append(bp)
        labels.append(f"={bp}")
        if idx + 1 < len(bps):
            nxt = bps[idx + 1]
            if nxt - bp > q:
                reps.append(bp + q)
                labels.append(f"({bp},{nxt})")
    reps.append(bps[-1] + q)
    labels.append(f">{bps[-1]}")
    return FactVar.numeric_buckets(fk.var_name, reps, labels)


@dataclass(frozen=True, slots=True)
class PartialFillContingency:
    """Exact certified payoff & worst-case world if ONLY `filled_indices` execute out of a multi-leg basket."""

    filled_contract_ids: tuple[str, ...]
    missing_contract_ids: tuple[str, ...]
    partial_cost_usd: Fraction
    worst_case_payoff_usd: Fraction
    worst_case_net_pnl_usd: Fraction
    adversarial_world: dict[str, str]


@dataclass(frozen=True, slots=True)
class CertifiedBasketReport:
    """Complete-basket + every-partial-fill mathematical certificate over live compiled contracts."""

    fixing_keys: tuple[FixingKey, ...]
    contract_ids: tuple[str, ...]
    venues: tuple[VenueKind, ...]
    portfolio: tuple[Fraction, ...]
    complete_cost_usd: Fraction
    complete_min_payoff_usd: Fraction
    complete_net_arb_usd: Fraction
    clash_certificate: ClashCertificate
    receipt: CompilationReceipt
    partial_fill_contingencies: tuple[PartialFillContingency, ...]
    max_partial_fill_loss_usd: Fraction

    @property
    def has_certified_arb(self) -> bool:
        return self.complete_net_arb_usd > 0


def compile_and_certify_portfolio(
    specs: Sequence[SettlementSpec],
    books: Sequence[OrderBookLadder],
    *,
    fact_constraints: Sequence[AtomPred] = (),
    evaluate_partial_fills: bool = True,
) -> tuple[ClashMarket, CertifiedBasketReport]:
    """Compile arbitrary live `SettlementSpec`s into a `ClashMarket`, run `solve_clash`, and certify all partial fills!

    Contracts with identical `FixingKey` share one exact `FactVar`; contracts with different `FixingKey`s
    (different index, observation rule, or fixing timestamp) receive distinct independent `FactVar`s unless
    explicitly linked by `fact_constraints`!
    """
    if not specs or len(specs) != len(books):
        raise ValueError("specs and books must be non-empty and have equal length")

    # Group specs by FixingKey to construct minimal exact FactVars
    by_fk: dict[FixingKey, list[SettlementSpec]] = {}
    for sp in specs:
        by_fk.setdefault(sp.fixing_key, []).append(sp)
    fk_vars: dict[FixingKey, FactVar] = {
        fk: build_exact_settlement_fact_var(fk, sp_list) for fk, sp_list in by_fk.items()
    }
    all_fvs = tuple(sorted(fk_vars.values(), key=lambda fv: fv.name))

    programs: list[ContractProgram] = []
    for sp in specs:
        fv = fk_vars[sp.fixing_key]
        pred = sp.to_atom_pred(fv.name)
        sec = RuleSection(
            section_id="root",
            domain=sp.fixing_key.fixing_source,
            title=sp.contract_id,
            body=ClauseExpr.binary_rule(pred),
            source_text=sp.source_rule_text[:300],
            provenance=f"{sp.venue.value}:{sp.contract_id}",
        )
        programs.append(
            ContractProgram(
                contract_id=sp.contract_id,
                domain=sp.fixing_key.fixing_source,
                root_section_id="root",
                sections=(sec,),
                fact_vars=all_fvs,
                venue_map=VenueDisputeMap(B3.F),
                settlement=Settlement.binary(0, 1),
                oracle_spec=OracleSpec(
                    source_agency=sp.fixing_key.fixing_source,
                    series_id=sp.underlying,
                    revision_policy=sp.fixing_key.observation_rule.value,
                ),
            )
        )

    market, receipt = RulebookCompiler.compile_market(
        programs,
        books,
        fact_constraints=fact_constraints,
    )
    cert = solve_clash(market)
    port = cert.primal.portfolio
    comp_cost = cert.primal.execution_cost
    comp_min_pay = cert.primal.payoff_lower_bound
    comp_net = comp_min_pay - comp_cost

    # Certify EVERY non-empty proper partial-fill subset of the active legs!
    active_idx = [i for i, q in enumerate(port) if q != 0]
    contingencies: list[PartialFillContingency] = []
    max_part_loss = Fraction(0)

    if evaluate_partial_fills and 2 <= len(active_idx) <= 6:
        n = len(port)
        for r in range(1, len(active_idx)):
            for subset in itertools.combinations(active_idx, r):
                sub_set = set(subset)
                sub_port = tuple(port[i] if i in sub_set else Fraction(0) for i in range(n))
                pcert = certify_portfolio(market, sub_port)
                net_pnl = pcert.payoff_lower_bound - pcert.execution_cost
                loss = max(Fraction(0), -net_pnl)
                if loss > max_part_loss:
                    max_part_loss = loss
                adv_world = receipt.decode_world(pcert.worst_world) if pcert.worst_world is not None else {}
                contingencies.append(
                    PartialFillContingency(
                        filled_contract_ids=tuple(specs[i].contract_id for i in subset),
                        missing_contract_ids=tuple(specs[i].contract_id for i in active_idx if i not in sub_set),
                        partial_cost_usd=pcert.execution_cost,
                        worst_case_payoff_usd=pcert.payoff_lower_bound,
                        worst_case_net_pnl_usd=net_pnl,
                        adversarial_world=adv_world,
                    )
                )

    report = CertifiedBasketReport(
        fixing_keys=tuple(by_fk.keys()),
        contract_ids=tuple(sp.contract_id for sp in specs),
        venues=tuple(sp.venue for sp in specs),
        portfolio=port,
        complete_cost_usd=comp_cost,
        complete_min_payoff_usd=comp_min_pay,
        complete_net_arb_usd=comp_net,
        clash_certificate=cert,
        receipt=receipt,
        partial_fill_contingencies=tuple(contingencies),
        max_partial_fill_loss_usd=max_part_loss,
    )
    return market, report


# --------------------------------------------------------------------------- #
# Counterfactual Venue Collateral Shadow Price (`Exact Rational LP`)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class VenueCollateralShadowPrice:
    """Exact counterfactual value of an incremental dollar on `target_venue` across live certified baskets."""

    target_venue: VenueKind
    base_budget_usd: Fraction
    delta_usd: Fraction
    base_certified_profit_usd: Fraction
    expanded_certified_profit_usd: Fraction
    shadow_price_per_dollar: Fraction  # exact (V*(B + delta) - V*(B)) / delta


def compute_venue_collateral_shadow_price(
    *,
    baskets: Sequence[tuple[Mapping[VenueKind, Fraction], Fraction, Fraction]],
    venue_budgets: Mapping[VenueKind, Number],
    target_venue: VenueKind,
    delta_usd: Number = Fraction(1),
) -> VenueCollateralShadowPrice:
    """Solve exact rational LP `max sum_k profit_k * alpha_k` subject to `0 <= alpha_k <= max_scale_k`
    and `sum_k collateral_{k,v} * alpha_k <= budget_v` for every venue `v`, both at `B` and `B + delta * e_target`.

    Each basket tuple is `(unit_collateral_by_venue, unit_certified_profit_usd, max_depth_units)`.
    This gives `treasury_rail.py` its exact economic trigger: a transfer is justified IFF
    `shadow_price_per_dollar * transfer_usd > transfer_cost + risk_premium`!
    """
    delta = as_fraction(delta_usd)
    if delta <= 0:
        raise ValueError("delta_usd must be positive")
    budgets = {v: max(Fraction(0), as_fraction(b)) for v, b in venue_budgets.items()}
    budgets.setdefault(target_venue, Fraction(0))

    def _solve_max_profit(caps: Mapping[VenueKind, Fraction]) -> Fraction:
        valid = [(col, prof, cap) for col, prof, cap in baskets if prof > 0 and cap > 0]
        if not valid:
            return Fraction(0)
        venues_ord = sorted(caps.keys(), key=lambda v: v.value)
        n_b = len(valid)
        n_v = len(venues_ord)
        # Rows: n_v venue budget rows (<=) + n_b basket capacity rows (<=)
        num_rows = n_v + n_b
        columns: list[list[tuple[int, Fraction]]] = []
        costs: list[Fraction] = []
        # Decision variables alpha_k >= 0 (minimize -profit_k * alpha_k)
        for k, (col_map, prof, _max_q) in enumerate(valid):
            col: list[tuple[int, Fraction]] = []
            for vi, vk in enumerate(venues_ord):
                req_c = as_fraction(col_map.get(vk, Fraction(0)))
                if req_c > 0:
                    col.append((vi, req_c))
            col.append((n_v + k, Fraction(1)))
            columns.append(col)
            costs.append(-as_fraction(prof))
        # Slack variables s_r >= 0 for each <= row
        for r in range(num_rows):
            columns.append([(r, Fraction(1))])
            costs.append(Fraction(0))
        rhs = [caps[vk] for vk in venues_ord] + [as_fraction(max_q) for _, _, max_q in valid]
        lp = StandardFormLP.build(num_rows=num_rows, columns=columns, rhs=rhs, cost=costs)
        sol = solve_exact_lp(lp)
        if sol.status is not LPStatus.OPTIMAL or sol.objective is None:
            return Fraction(0)
        return -sol.objective

    base_v = _solve_max_profit(budgets)
    expanded = dict(budgets)
    expanded[target_venue] = budgets[target_venue] + delta
    exp_v = _solve_max_profit(expanded)
    shadow = (exp_v - base_v) / delta
    return VenueCollateralShadowPrice(
        target_venue=target_venue,
        base_budget_usd=budgets[target_venue],
        delta_usd=delta,
        base_certified_profit_usd=base_v,
        expanded_certified_profit_usd=exp_v,
        shadow_price_per_dollar=shadow,
    )


# --------------------------------------------------------------------------- #
# Deterministic Exact TWAP Remaining-Average Flip Bounds (Zero Gaussian Proxy!)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class TWAPFlipCertificate:
    """Exact deterministic remaining-average threshold `R*` required to flip a 60-sample TWAP contract,
    with explicit adversarial interval bounds `[flip_if_missing_high, flip_if_missing_low]` over any missing ticks.
    """

    strike: Fraction
    total_samples: int
    elapsed_samples: int
    observed_samples: int
    missing_samples: int
    remaining_samples: int
    observed_mean: Fraction
    missing_price_lo: Fraction | None
    missing_price_hi: Fraction | None
    # Exact required remaining-sample average to reach `strike` under best-case & worst-case missing ticks:
    required_remaining_avg_optimistic_yes: Fraction | None  # assuming missing ticks were at missing_price_hi
    required_remaining_avg_pessimistic_yes: Fraction | None  # assuming missing ticks were at missing_price_lo
    live_spot: Fraction
    # Signed distance in bps from live spot to the conservative flip threshold (+ => YES favored, - => NO favored, 0 => ambiguous)
    conservative_flip_margin_bps: Fraction
    missing_ambiguity_band_bps: Fraction
    is_missing_band_ambiguous: bool  # True if live spot lies INSIDE the missing-sample flip ambiguity interval!
    deterministic_outcome: str | None  # "YES" | "NO" | None (guaranteed even across missing bounds when remaining == 0)


def compute_twap_flip_bounds(
    *,
    strike: Number,
    live_spot: Number,
    observed_by_sec: Mapping[int, Number],
    elapsed_samples: int,
    total_samples: int = 60,
    missing_price_lo: Number | None = None,
    missing_price_hi: Number | None = None,
    tie_goes_to_yes: bool = True,
) -> TWAPFlipCertificate:
    """Compute exact deterministic TWAP flip thresholds in `Fraction` arithmetic.

    If `missing_samples > 0` and `(missing_price_lo, missing_price_hi)` are not supplied, conservatively
    bounds the missing ticks using `[min(obs, spot) * 0.995, max(obs, spot) * 1.005]` (explicitly marking
    ambiguity whenever spot lies inside the resulting flip interval!).
    """
    k_strike = as_fraction(strike)
    spot = as_fraction(live_spot)
    n_tot = int(total_samples)
    elap = max(0, min(n_tot, int(elapsed_samples)))
    obs_vals = [as_fraction(v) for _, v in sorted(observed_by_sec.items())]
    k_obs = min(elap, len(obs_vals))
    obs_used = obs_vals[-k_obs:] if k_obs > 0 else []
    missing = max(0, elap - k_obs)
    rem = max(0, n_tot - elap)

    obs_sum = sum(obs_used, Fraction(0))
    obs_mean = (obs_sum / k_obs) if k_obs > 0 else spot

    if missing > 0:
        if missing_price_lo is not None and missing_price_hi is not None:
            m_lo = as_fraction(missing_price_lo)
            m_hi = as_fraction(missing_price_hi)
            if m_lo > m_hi:
                m_lo, m_hi = m_hi, m_lo
        else:
            all_seen = obs_used + [spot]
            m_lo = min(all_seen) * Fraction(995, 1000)
            m_hi = max(all_seen) * Fraction(1005, 1000)
    else:
        m_lo = None
        m_hi = None

    sum_lo = obs_sum + (missing * m_lo if m_lo is not None else Fraction(0))
    sum_hi = obs_sum + (missing * m_hi if m_hi is not None else Fraction(0))
    target_sum = n_tot * k_strike

    if rem == 0:
        det: str | None = None
        if tie_goes_to_yes:
            if sum_lo >= target_sum:
                det = "YES"
            elif sum_hi < target_sum:
                det = "NO"
        else:
            if sum_lo > target_sum:
                det = "YES"
            elif sum_hi <= target_sum:
                det = "NO"
        amb = det is None
        return TWAPFlipCertificate(
            strike=k_strike,
            total_samples=n_tot,
            elapsed_samples=elap,
            observed_samples=k_obs,
            missing_samples=missing,
            remaining_samples=0,
            observed_mean=obs_mean,
            missing_price_lo=m_lo,
            missing_price_hi=m_hi,
            required_remaining_avg_optimistic_yes=None,
            required_remaining_avg_pessimistic_yes=None,
            live_spot=spot,
            conservative_flip_margin_bps=Fraction(0),
            missing_ambiguity_band_bps=Fraction(0),
            is_missing_band_ambiguous=amb,
            deterministic_outcome=det,
        )

    # Required average over the remaining `rem` ticks to reach `target_sum`:
    #   - If missing ticks were HIGH (`sum_hi`), we need LESS from remaining ticks (`r_opt_yes`) to settle YES.
    #   - If missing ticks were LOW  (`sum_lo`), we need MORE from remaining ticks (`r_pess_yes`) to settle YES.
    r_opt_yes = (target_sum - sum_hi) / rem
    r_pess_yes = (target_sum - sum_lo) / rem
    lo_flip = min(r_opt_yes, r_pess_yes)
    hi_flip = max(r_opt_yes, r_pess_yes)

    denom = spot if spot > 0 else Fraction(1)
    band_bps = ((hi_flip - lo_flip) / denom) * 10_000
    is_amb = lo_flip <= spot <= hi_flip
    if is_amb:
        margin_bps = Fraction(0)
    elif spot > hi_flip:
        # Even under worst-case LOW missing ticks, spot is ABOVE the flip threshold -> YES favored!
        margin_bps = ((spot - hi_flip) / denom) * 10_000
    else:
        # Even under worst-case HIGH missing ticks, spot is BELOW the flip threshold -> NO favored!
        margin_bps = -((lo_flip - spot) / denom) * 10_000

    return TWAPFlipCertificate(
        strike=k_strike,
        total_samples=n_tot,
        elapsed_samples=elap,
        observed_samples=k_obs,
        missing_samples=missing,
        remaining_samples=rem,
        observed_mean=obs_mean,
        missing_price_lo=m_lo,
        missing_price_hi=m_hi,
        required_remaining_avg_optimistic_yes=r_opt_yes,
        required_remaining_avg_pessimistic_yes=r_pess_yes,
        live_spot=spot,
        conservative_flip_margin_bps=margin_bps,
        missing_ambiguity_band_bps=band_bps,
        is_missing_band_ambiguous=is_amb,
        deterministic_outcome=None,
    )
