"""Wave 4B Live Digital-Option Surface, Realized Vol Estimator & Coinbase CFM Perp Delta-Hedger.

Computes analytical digital deltas for live `PMUS` + `Kalshi` numeric strike/range
contracts (`Above(K)`, `Range[L, U]`), tracks live realized volatility from 5Hz
CF Benchmarks `BRTI` ticks, and hedges net paper event-contract spot exposure using
US-regulated Coinbase Financial Markets (CFM) nano perpetual contracts (`BIP-20DEC30-CDE`
at `0.01 BTC`/contract, `ETP-20DEC30-CDE` at `0.10 ETH`/contract) in exact `Fraction`s.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Mapping

from semarb.core.epistemic import Number, as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.feeds import AssetPriceTerms


_SQRT_2PI = math.sqrt(2.0 * math.pi)
_SQRT_2 = math.sqrt(2.0)


def _norm_cdf(x: float) -> float:
    return 0.5 * (1.0 + math.erf(x / _SQRT_2))


def _norm_pdf(x: float) -> float:
    return math.exp(-0.5 * x * x) / _SQRT_2PI


def digital_above_price_and_delta(
    spot: float,
    strike: float,
    sigma_ann: float,
    tau_years: float,
) -> tuple[float, float]:
    """Black–Scholes zero-drift digital call `P(S_T >= K)` and exact spot delta `dP/dS`."""
    if spot <= 0.0 or strike <= 0.0:
        return (1.0 if spot >= strike else 0.0), 0.0
    if tau_years <= 1e-9 or sigma_ann <= 1e-9:
        return (1.0 if spot >= strike else 0.0), 0.0
    vol_sqrt_t = sigma_ann * math.sqrt(tau_years)
    d2 = (math.log(spot / strike) - 0.5 * vol_sqrt_t * vol_sqrt_t) / vol_sqrt_t
    prob = _norm_cdf(d2)
    delta = _norm_pdf(d2) / (spot * vol_sqrt_t)
    # Clamp delta conservatively near expiry to prevent infinite pin-risk over-hedging.
    max_delta = 1.0 / max(1.0, spot * 0.002)
    return prob, min(delta, max_delta)


def terms_fair_prob_and_delta(
    terms: AssetPriceTerms,
    spot: float,
    sigma_ann: float,
    tau_years: float,
) -> tuple[float, float]:
    """Fair probability and spot delta (per $1 payout contract) for any numeric `AssetPriceTerms`."""
    if terms.kind in ("above", "up_or_down") and terms.lower is not None:
        return digital_above_price_and_delta(spot, float(terms.lower), sigma_ann, tau_years)
    if terms.kind == "below" and terms.upper is not None:
        p, d = digital_above_price_and_delta(spot, float(terms.upper), sigma_ann, tau_years)
        return 1.0 - p, -d
    if terms.kind in ("range", "between"):
        p_lo, d_lo = (1.0, 0.0) if terms.lower is None else digital_above_price_and_delta(spot, float(terms.lower), sigma_ann, tau_years)
        p_hi, d_hi = (0.0, 0.0) if terms.upper is None else digital_above_price_and_delta(spot, float(terms.upper), sigma_ann, tau_years)
        return max(0.0, min(1.0, p_lo - p_hi)), d_lo - d_hi
    return 0.5, 0.0


class LiveDigitalSurface:
    """Tracks live 5Hz CF Benchmarks ticks to maintain an EWMA annualized realized volatility estimate."""

    def __init__(
        self,
        *,
        default_sigma_ann: float = 0.55,
        min_sigma_ann: float = 0.20,
        max_sigma_ann: float = 2.00,
        ewma_alpha: float = 0.08,
    ) -> None:
        self.sigma_ann = float(default_sigma_ann)
        self.min_sigma_ann = float(min_sigma_ann)
        self.max_sigma_ann = float(max_sigma_ann)
        self.ewma_alpha = float(ewma_alpha)
        self._last_ts_ms: int | None = None
        self._last_price: float | None = None
        self._ewma_var_per_sec: float = (default_sigma_ann ** 2) / (365.0 * 86400.0)
        self.samples: int = 0
        self.recent_prices: deque[tuple[int, float]] = deque(maxlen=600)

    def update(self, price: Number, ts_ms: int) -> float:
        px = float(price)
        if px <= 0.0:
            return self.sigma_ann
        self.recent_prices.append((ts_ms, px))
        if self._last_price is not None and self._last_ts_ms is not None and ts_ms > self._last_ts_ms:
            dt_s = max(0.1, (ts_ms - self._last_ts_ms) / 1000.0)
            log_ret = math.log(px / self._last_price)
            inst_var_per_sec = (log_ret * log_ret) / dt_s
            self._ewma_var_per_sec = (1.0 - self.ewma_alpha) * self._ewma_var_per_sec + self.ewma_alpha * inst_var_per_sec
            ann = math.sqrt(max(0.0, self._ewma_var_per_sec) * 365.0 * 86400.0)
            self.sigma_ann = max(self.min_sigma_ann, min(self.max_sigma_ann, ann))
            self.samples += 1
        self._last_price = px
        self._last_ts_ms = ts_ms
        return self.sigma_ann


@dataclass(frozen=True, slots=True)
class PerpHedgeTrade:
    """Auditable paper fill on a US-regulated Coinbase CFM nano perpetual contract."""

    product_id: str
    delta_contracts: int  # > 0 buy perp, < 0 sell perp
    contract_size_asset: Fraction  # e.g., 0.01 BTC per BIP-20DEC30-CDE contract
    exec_price: Fraction
    notional_usd: Fraction
    fee_usd: Fraction
    portfolio_delta_before_usd: float
    portfolio_delta_after_usd: float


class CoinbaseCFMPerpHedger:
    """Paper delta-hedger using US-regulated Coinbase CFM nano perps (`BIP-20DEC30-CDE`, `ETP-20DEC30-CDE`)."""

    def __init__(
        self,
        *,
        product_id: str = "BIP-20DEC30-CDE",
        contract_size_asset: Number = Fraction(1, 100),  # 0.01 BTC per nano contract
        taker_fee_rate: Number = Fraction(6, 10_000),  # 6 bps taker fee
        deadband_usd: Number = Fraction(250),
        min_binary_exposure_usd: Number = Fraction(250),  # Never churn $560 perp to hedge a $1 binary!
        min_tau_seconds_to_hedge: float = 600.0,  # Pin-gamma cutoff: stop delta-hedging inside final 10 min!
        max_abs_contracts: int = 10,
    ) -> None:
        self.product_id = product_id
        self.contract_size = as_fraction(contract_size_asset)
        self.taker_fee_rate = as_fraction(taker_fee_rate)
        self.deadband_usd = as_fraction(deadband_usd)
        self.min_binary_exposure_usd = as_fraction(min_binary_exposure_usd)
        self.min_tau_seconds_to_hedge = float(min_tau_seconds_to_hedge)
        self.max_abs_contracts = int(max_abs_contracts)

        self.net_contracts: int = 0
        self.avg_entry_price: Fraction = Fraction(0)
        self.realized_pnl_usd: Fraction = Fraction(0)
        self.total_fees_usd: Fraction = Fraction(0)
        self.trades: list[PerpHedgeTrade] = []

    def unrealized_pnl_usd(self, mark_price: Number) -> Fraction:
        if self.net_contracts == 0:
            return Fraction(0)
        mk = as_fraction(mark_price)
        return Fraction(self.net_contracts) * self.contract_size * (mk - self.avg_entry_price)

    def total_pnl_usd(self, mark_price: Number) -> Fraction:
        return self.realized_pnl_usd + self.unrealized_pnl_usd(mark_price) - self.total_fees_usd

    def compute_portfolio_delta_asset(
        self,
        positions: Mapping[tuple[VenueKind, str], Fraction],
        terms_by_key: Mapping[tuple[VenueKind, str], AssetPriceTerms],
        *,
        spot: float,
        sigma_ann: float,
        tau_years: float,
    ) -> float:
        """Compute total net asset delta (e.g., BTC) across all open event legs + current perp hedge."""
        event_delta = 0.0
        for key, qty in positions.items():
            if qty == 0:
                continue
            terms = terms_by_key.get(key)
            if terms is None:
                continue
            _, d = terms_fair_prob_and_delta(terms, spot, sigma_ann, tau_years)
            event_delta += float(qty) * d
        perp_delta = float(self.net_contracts) * float(self.contract_size)
        return event_delta + perp_delta

    def rebalance_if_needed(
        self,
        positions: Mapping[tuple[VenueKind, str], Fraction],
        terms_by_key: Mapping[tuple[VenueKind, str], AssetPriceTerms],
        *,
        spot_price: Number,
        perp_mark_price: Number,
        sigma_ann: float,
        tau_years: float,
    ) -> PerpHedgeTrade | None:
        """Rebalance CFM nano perp hedge whenever net USD delta exceeds `deadband_usd`,
        guarded by max-binary-payout exposure floor and pin-gamma expiry cutoff."""
        spot_f = float(spot_price)
        perp_px = as_fraction(perp_mark_price)
        tau_seconds = tau_years * 365.0 * 86400.0
        gross_binary_exposure = sum((abs(q) for q in positions.values()), Fraction(0))

        # Anti-churn guards learned directly from live 09:00Z burn-in:
        # 1) Never open/churn a $560+ nano perp to hedge tiny binary inventory (< min_binary_exposure_usd).
        # 2) Never delta-hedge pin-gamma inside the final `min_tau_seconds_to_hedge` window.
        if gross_binary_exposure < self.min_binary_exposure_usd or tau_seconds < self.min_tau_seconds_to_hedge:
            if self.net_contracts != 0:
                return self.flatten_at_settlement(perp_px)
            return None

        net_delta_asset = self.compute_portfolio_delta_asset(
            positions, terms_by_key, spot=spot_f, sigma_ann=sigma_ann, tau_years=tau_years
        )
        net_delta_usd = net_delta_asset * spot_f
        if abs(net_delta_usd) < float(self.deadband_usd):
            return None

        # Desired integer nano contract adjustment, capped so total perp notional never exceeds 2x binary exposure!
        contract_notional = float(self.contract_size) * spot_f
        if contract_notional <= 0.0:
            return None
        exposure_contract_cap = max(1, int(float(gross_binary_exposure) * 2.0 / contract_notional))
        eff_max = min(self.max_abs_contracts, exposure_contract_cap)
        desired_adj = int(round(-net_delta_usd / contract_notional))
        target_contracts = max(-eff_max, min(eff_max, self.net_contracts + desired_adj))
        adj = target_contracts - self.net_contracts
        if adj == 0:
            return None

        return self._apply_fill(adj, perp_px, net_delta_usd, net_delta_usd + adj * contract_notional)

    def flatten_at_settlement(self, mark_price: Number) -> PerpHedgeTrade | None:
        """Close all remaining perp hedge contracts at expiry settlement mark."""
        if self.net_contracts == 0:
            return None
        mk = as_fraction(mark_price)
        adj = -self.net_contracts
        before_usd = float(self.net_contracts) * float(self.contract_size) * float(mk)
        return self._apply_fill(adj, mk, before_usd, 0.0)

    def _apply_fill(
        self,
        adj: int,
        exec_price: Fraction,
        delta_before_usd: float,
        delta_after_usd: float,
    ) -> PerpHedgeTrade:
        notional = abs(Fraction(adj)) * self.contract_size * exec_price
        fee = notional * self.taker_fee_rate
        self.total_fees_usd += fee

        old_pos = self.net_contracts
        new_pos = old_pos + adj
        if old_pos == 0 or (old_pos > 0 and adj > 0) or (old_pos < 0 and adj < 0):
            # Opening or increasing position -> update weighted average entry price.
            total_abs = abs(old_pos) + abs(adj)
            self.avg_entry_price = (
                (Fraction(abs(old_pos)) * self.avg_entry_price + Fraction(abs(adj)) * exec_price)
                / Fraction(total_abs)
            )
        else:
            # Reducing or flipping position -> realize P&L on closed contracts.
            closed = min(abs(old_pos), abs(adj))
            sign_old = 1 if old_pos > 0 else -1
            self.realized_pnl_usd += Fraction(sign_old * closed) * self.contract_size * (exec_price - self.avg_entry_price)
            if new_pos == 0:
                self.avg_entry_price = Fraction(0)
            elif (old_pos > 0 and new_pos < 0) or (old_pos < 0 and new_pos > 0):
                self.avg_entry_price = exec_price
        self.net_contracts = new_pos

        tr = PerpHedgeTrade(
            product_id=self.product_id,
            delta_contracts=adj,
            contract_size_asset=self.contract_size,
            exec_price=exec_price,
            notional_usd=notional,
            fee_usd=fee,
            portfolio_delta_before_usd=round(delta_before_usd, 2),
            portfolio_delta_after_usd=round(delta_after_usd, 2),
        )
        self.trades.append(tr)
        return tr
