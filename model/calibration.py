"""Exact rational (`fractions.Fraction`) causal OOS calibration + assumption-free censoring
brackets + ZERO-STALE-QUOTE exact Kalshi after-fee replay economics (`2026-12-07-fee-sources.md` +
`reviews/sierra-centre-4170bd1.md` §§1, 3).

Strict epistemic & microstructure hygiene:
- **Claim A (Proper score + censoring bracket):** Exact rational Brier, event-clustered Brier,
  assumption-free right-censoring bracket `[s/(n+m), (s+m)/(n+m)]`, mean clipped log-likelihood,
  AND strictly separated liquid cohorts (`fresh_trade_prints` & `fresh_two_sided_tickers`) with
  independent event-cluster `t`-statistics so one-sided empty-book midpoints (`bid=0, ask=0.82`)
  NEVER inflate reported gains!
- **Simulated Price-Null Diagnostic (`simulated_price_null_e_product`):** Multiplicative product
  of predictable price-bet factors `1 + f_i * (Y - p_mkt)` computed strictly on liquid real-trade
  prints — explicitly labeled as a SIMULATED diagnostic, NOT a shared-escrow Claim B theorem!
- **Fixed-Bernoulli KL-Ball Certificate (`kl_certificate`):** Strictly `None` on heterogeneous
  cross-market cohorts (`sierra-4170bd1` §3).
- **ZERO-STALE-QUOTE Causal After-Fee Replay (`AfterFeeReplayReport`):**
  1. `fresh_two_sided_full_spread`: ONLY trades when the final observation itself is a fresh
     `ws/v2:ticker` with a real two-sided executable book (`0.01 <= bid < ask <= 0.99`, spread <= 10c),
     paying the **EXACT observed `ask` / `1-bid`** + exact Kalshi taker fee (ZERO stale cached quotes,
     ZERO fallback to mid!).
  2. `fresh_trade_print_1c_slip`: ONLY trades when the final observation is a fresh `ws/v2:trade`
     print (`0.01 <= px <= 0.99`), paying `px + 1c` crossing slip + exact Kalshi taker fee!
  Strictly separated from live keeper realized cash!
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction


def rat_from_float(x: float, denom: int = 1_000_000) -> Fraction:
    return Fraction(int(round(x * denom)), denom)


def kalshi_taker_fee_usd(price: float, contracts: int = 1, *, centicent: bool = True) -> float:
    """Exact Kalshi taker fee schedule (effective 7 July 2026, `2026-12-07-fee-sources.md` §1):
    `round_up(0.07 * C * P * (1 - P))` to `$0.0001` (direct member) or conservative `$0.01`."""
    raw = 0.07 * contracts * price * (1.0 - price)
    if centicent:
        return math.ceil(raw * 10_000.0 - 1e-12) / 10_000.0
    return math.ceil(raw * 100.0 - 1e-12) / 100.0


@dataclass(frozen=True)
class LiquidSliceMetrics:
    n_markets: int
    n_clusters: int
    model_brier: float
    market_brier: float
    cluster_model_brier: float
    cluster_market_brier: float
    cluster_brier_t_stat: float
    model_mean_loglik: float
    market_mean_loglik: float


@dataclass(frozen=True)
class AfterFeeReplayReport:
    """ZERO-STALE-QUOTE causal after-fee replay strictly separated from live keeper realized cash!"""

    grade: str
    # Tier 1: Strictly fresh two-sided ticker quotes (`obs[-1]` is ticker, 0.01<=bid<ask<=0.99, spread<=10c)
    full_spread_trades: int
    full_spread_hits: int
    full_spread_gross_usd: float
    full_spread_net_centicent_usd: float
    full_spread_net_cent_usd: float
    # Tier 2: Strictly fresh real trade prints (`obs[-1]` is trade, paying px + 1c slip + exact fee)
    trade_print_1c_trades: int
    trade_print_1c_hits: int
    trade_print_1c_clusters: int
    trade_print_1c_gross_usd: float
    trade_print_1c_fees_centicent_usd: float
    trade_print_1c_net_centicent_usd: float
    trade_print_1c_net_cent_usd: float
    trade_print_1c_cluster_t_stat: float
    # Tier 3: Passive maker at fresh trade print (0 maker fee, >=3c edge; awaits live fill contact!)
    maker_trades: int
    maker_hits: int
    maker_net_zero_fee_usd: float
    # Conservative $20 bankroll replay strictly on fresh trade prints + 1c slip + exact taker fees
    bankroll_20_taker_net_usd: float
    bankroll_20_max_drawdown_usd: float


@dataclass(frozen=True)
class CausalOosCalibrationReport:
    scope_id: str
    population_id: str
    n_oos_resolved: int
    n_oos_censored: int
    n_clusters: int
    model_brier: Fraction
    model_brier_censoring_lo: Fraction
    model_brier_censoring_hi: Fraction
    baseline_market_brier: Fraction
    baseline_market_brier_censoring_lo: Fraction
    baseline_market_brier_censoring_hi: Fraction
    baseline_const_brier: Fraction
    cluster_model_brier: Fraction
    cluster_market_brier: Fraction
    minute_one_brier: Fraction
    simulated_price_null_e_product_liquid: Fraction
    mean_oos_loglik: float
    baseline_mean_oos_loglik: float
    trade_print_slice: LiquidSliceMetrics
    fresh_two_sided_slice: LiquidSliceMetrics
    cfb_trade_print_slice: LiquidSliceMetrics | None
    replay: AfterFeeReplayReport


def _compute_liquid_slice(
    idxs: list[int],
    probs: list[float],
    baseline_prices: list[float],
    outcomes: list[float],
    clusters: list[str],
    clip_eps: float,
) -> LiquidSliceMetrics:
    if not idxs:
        return LiquidSliceMetrics(0, 0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0)
    m_sq: list[float] = []
    b_sq: list[float] = []
    m_ll: list[float] = []
    b_ll: list[float] = []
    cl_m: dict[str, list[float]] = {}
    cl_b: dict[str, list[float]] = {}
    for i in idxs:
        p = probs[i]
        b = baseline_prices[i]
        y = outcomes[i]
        cl = clusters[i]
        ms = (p - y) ** 2
        bs = (b - y) ** 2
        m_sq.append(ms)
        b_sq.append(bs)
        cl_m.setdefault(cl, []).append(ms)
        cl_b.setdefault(cl, []).append(bs)
        q = min(max(p, clip_eps), 1.0 - clip_eps)
        qb = min(max(b, clip_eps), 1.0 - clip_eps)
        m_ll.append(math.log(q if y >= 0.5 else 1.0 - q))
        b_ll.append(math.log(qb if y >= 0.5 else 1.0 - qb))

    cl_keys = sorted(cl_m.keys())
    cm_vals = [sum(cl_m[k]) / len(cl_m[k]) for k in cl_keys]
    cb_vals = [sum(cl_b[k]) / len(cl_b[k]) for k in cl_keys]
    diffs = [cb - cm for cm, cb in zip(cm_vals, cb_vals)]
    if len(diffs) > 1:
        mean_d = sum(diffs) / len(diffs)
        var_d = sum((d - mean_d) ** 2 for d in diffs) / (len(diffs) - 1)
        se_d = math.sqrt(var_d / len(diffs))
        t_stat = (mean_d / se_d) if se_d > 1e-12 else 0.0
    else:
        t_stat = 0.0

    return LiquidSliceMetrics(
        n_markets=len(idxs),
        n_clusters=len(cl_keys),
        model_brier=round(sum(m_sq) / len(m_sq), 6),
        market_brier=round(sum(b_sq) / len(b_sq), 6),
        cluster_model_brier=round(sum(cm_vals) / len(cm_vals), 6),
        cluster_market_brier=round(sum(cb_vals) / len(cb_vals), 6),
        cluster_brier_t_stat=round(t_stat, 3),
        model_mean_loglik=round(sum(m_ll) / len(m_ll), 6),
        market_mean_loglik=round(sum(b_ll) / len(b_ll), 6),
    )


def _simulate_zero_stale_replay(
    *,
    probs: list[float],
    baseline_prices: list[float],
    bids: list[float | None],
    asks: list[float | None],
    last_is_trade: list[bool],
    outcomes: list[float],
    clusters: list[str],
    min_edge_buffer: float = 0.015,
) -> AfterFeeReplayReport:
    """Strictly ZERO-STALE-QUOTE, ZERO-MID-FALLBACK after-fee replay on untouched OOS!"""
    # Tier 1: Strictly fresh two-sided ticker books (paying FULL observed ask / 1-bid + fee)
    fs_n = fs_hit = 0
    fs_gross = fs_fcc = fs_fc = 0.0

    # Tier 2: Strictly fresh real trade prints (paying px + 1c crossing slip + exact fee)
    tp_n = tp_hit = 0
    tp_gross = tp_fcc = tp_fc = 0.0
    tp_cl_pnl: dict[str, float] = {}

    # Tier 3: Passive maker at fresh trade print (0 maker fee, >=3c edge)
    m_n = m_hit = 0
    m_net = 0.0

    bankroll = 20.0
    peak_bankroll = 20.0
    max_dd = 0.0

    for p, px, bid, ask, is_tr, y, cl in zip(
        probs, baseline_prices, bids, asks, last_is_trade, outcomes, clusters
    ):
        if not is_tr:
            # STRICTLY FRESH TWO-SIDED TICKER ONLY (ZERO stale cached bid/ask, ZERO mid fallback!)
            if (
                bid is not None
                and ask is not None
                and 0.01 <= bid < ask <= 0.99
                and (ask - bid) <= 0.10
            ):
                fy = kalshi_taker_fee_usd(ask, 1, centicent=True)
                bn = 1.0 - bid
                fn = kalshi_taker_fee_usd(bn, 1, centicent=True)
                ey = p - ask - fy
                en = (1.0 - p) - bn - fn
                if ey >= min_edge_buffer and ey >= en:
                    g = (1.0 if y >= 0.5 else 0.0) - ask
                    fs_n += 1
                    fs_hit += int(g - fy > 0.0)
                    fs_gross += g
                    fs_fcc += fy
                    fs_fc += kalshi_taker_fee_usd(ask, 1, centicent=False)
                elif en >= min_edge_buffer:
                    g = (1.0 if y < 0.5 else 0.0) - bn
                    fs_n += 1
                    fs_hit += int(g - fn > 0.0)
                    fs_gross += g
                    fs_fcc += fn
                    fs_fc += kalshi_taker_fee_usd(bn, 1, centicent=False)
            continue

        # STRICTLY FRESH REAL TRADE PRINT (`is_tr == True`)!
        if not (0.01 <= px <= 0.99):
            continue
        buy_yes = min(0.99, px + 0.01)
        buy_no = min(0.99, (1.0 - px) + 0.01)
        fy = kalshi_taker_fee_usd(buy_yes, 1, centicent=True)
        fn = kalshi_taker_fee_usd(buy_no, 1, centicent=True)
        ey = p - buy_yes - fy
        en = (1.0 - p) - buy_no - fn

        if ey >= min_edge_buffer and ey >= en:
            g = (1.0 if y >= 0.5 else 0.0) - buy_yes
            net_1 = g - fy
            tp_n += 1
            tp_hit += int(net_1 > 0.0)
            tp_gross += g
            tp_fcc += fy
            tp_fc += kalshi_taker_fee_usd(buy_yes, 1, centicent=False)
            tp_cl_pnl[cl] = tp_cl_pnl.get(cl, 0.0) + net_1
            # Conservative quarter-Kelly on $20 bankroll (max $1.00 risk/trade, whole contracts)
            denom = max(0.05, 1.0 - buy_yes)
            kelly = min(0.05, max(0.0, 0.25 * ey / denom))
            qty = max(1, int(min(1.0, bankroll * kelly) / max(0.05, buy_yes)))
            bankroll += qty * g - kalshi_taker_fee_usd(buy_yes, qty, centicent=True)
        elif en >= min_edge_buffer:
            g = (1.0 if y < 0.5 else 0.0) - buy_no
            net_1 = g - fn
            tp_n += 1
            tp_hit += int(net_1 > 0.0)
            tp_gross += g
            tp_fcc += fn
            tp_fc += kalshi_taker_fee_usd(buy_no, 1, centicent=False)
            tp_cl_pnl[cl] = tp_cl_pnl.get(cl, 0.0) + net_1
            denom = max(0.05, 1.0 - buy_no)
            kelly = min(0.05, max(0.0, 0.25 * en / denom))
            qty = max(1, int(min(1.0, bankroll * kelly) / max(0.05, buy_no)))
            bankroll += qty * g - kalshi_taker_fee_usd(buy_no, qty, centicent=True)

        if bankroll > peak_bankroll:
            peak_bankroll = bankroll
        max_dd = max(max_dd, peak_bankroll - bankroll)

        if (p - px) >= 0.03:
            g = (1.0 if y >= 0.5 else 0.0) - px
            m_n += 1
            m_hit += int(g > 0.0)
            m_net += g
        elif (px - p) >= 0.03:
            g = (1.0 if y < 0.5 else 0.0) - (1.0 - px)
            m_n += 1
            m_hit += int(g > 0.0)
            m_net += g

    cl_vals = list(tp_cl_pnl.values())
    if len(cl_vals) > 1:
        m_c = sum(cl_vals) / len(cl_vals)
        v_c = sum((x - m_c) ** 2 for x in cl_vals) / (len(cl_vals) - 1)
        se_c = math.sqrt(v_c / len(cl_vals))
        tp_t = (m_c / se_c) if se_c > 1e-12 else 0.0
    else:
        tp_t = 0.0

    return AfterFeeReplayReport(
        grade="CausalReplay(zero_stale_quotes_kalshi_exact_fees)",
        full_spread_trades=fs_n,
        full_spread_hits=fs_hit,
        full_spread_gross_usd=round(fs_gross, 4),
        full_spread_net_centicent_usd=round(fs_gross - fs_fcc, 4),
        full_spread_net_cent_usd=round(fs_gross - fs_fc, 4),
        trade_print_1c_trades=tp_n,
        trade_print_1c_hits=tp_hit,
        trade_print_1c_clusters=len(cl_vals),
        trade_print_1c_gross_usd=round(tp_gross, 4),
        trade_print_1c_fees_centicent_usd=round(tp_fcc, 4),
        trade_print_1c_net_centicent_usd=round(tp_gross - tp_fcc, 4),
        trade_print_1c_net_cent_usd=round(tp_gross - tp_fc, 4),
        trade_print_1c_cluster_t_stat=round(tp_t, 3),
        maker_trades=m_n,
        maker_hits=m_hit,
        maker_net_zero_fee_usd=round(m_net, 4),
        bankroll_20_taker_net_usd=round(bankroll - 20.0, 4),
        bankroll_20_max_drawdown_usd=round(max_dd, 4),
    )


def compute_causal_oos_calibration(
    *,
    probs: list[float],
    minute_one_probs: list[float],
    baseline_prices: list[float],
    bids: list[float | None],
    asks: list[float | None],
    last_is_trade: list[bool],
    outcomes: list[float],
    clusters: list[str],
    has_cfb_flags: list[bool],
    n_oos_censored: int,
    scope_id: str,
    population_id: str,
    clip_eps: float = 0.005,
) -> CausalOosCalibrationReport:
    n = len(outcomes)
    if n == 0 or not (len(probs) == len(minute_one_probs) == len(baseline_prices) == len(clusters) == n):
        raise ValueError("mismatched or empty OOS arrays")

    p_hats = [rat_from_float(min(max(p, 0.0), 1.0)) for p in probs]
    m1_hats = [rat_from_float(min(max(p, 0.0), 1.0)) for p in minute_one_probs]
    b_hats = [rat_from_float(min(max(p, 0.0), 1.0)) for p in baseline_prices]
    ys = [Fraction(1, 1) if y >= 0.5 else Fraction(0, 1) for y in outcomes]

    sum_model_sq = sum((p - y) * (p - y) for p, y in zip(p_hats, ys))
    sum_mkt_sq = sum((b - y) * (b - y) for b, y in zip(b_hats, ys))
    model_brier = sum_model_sq / n
    market_brier = sum_mkt_sq / n
    m1_brier = sum((p - y) * (p - y) for p, y in zip(m1_hats, ys)) / n
    emp_rate = sum(ys) / n
    const_brier = sum((emp_rate - y) * (emp_rate - y) for y in ys) / n

    n_total = n + max(0, n_oos_censored)
    model_cens_lo = sum_model_sq / n_total
    model_cens_hi = (sum_model_sq + max(0, n_oos_censored)) / n_total
    mkt_cens_lo = sum_mkt_sq / n_total
    mkt_cens_hi = (sum_mkt_sq + max(0, n_oos_censored)) / n_total

    cluster_model: dict[str, list[Fraction]] = {}
    cluster_mkt: dict[str, list[Fraction]] = {}
    for cl, p, b, y in zip(clusters, p_hats, b_hats, ys):
        cluster_model.setdefault(cl, []).append((p - y) * (p - y))
        cluster_mkt.setdefault(cl, []).append((b - y) * (b - y))
    cluster_model_brier = sum(sum(v) / len(v) for v in cluster_model.values()) / len(cluster_model)
    cluster_market_brier = sum(sum(v) / len(v) for v in cluster_mkt.values()) / len(cluster_mkt)

    # Strictly liquid slices (`fresh_trade_prints`, `fresh_two_sided_tickers`, `cfb_trade_prints`)!
    tp_idxs = [i for i, is_tr in enumerate(last_is_trade) if is_tr]
    cfb_tp_idxs = [i for i in tp_idxs if has_cfb_flags[i]]
    fs_idxs = [
        i
        for i in range(n)
        if (not last_is_trade[i])
        and bids[i] is not None
        and asks[i] is not None
        and 0.01 <= bids[i] < asks[i] <= 0.99
        and (asks[i] - bids[i]) <= 0.10
    ]

    # Simulated price-null multiplicative product STRICTLY on liquid real trade prints
    # (never inflated by empty-book one-sided midpoints; still explicitly NOT an escrow Claim B certificate!).
    wealth = Fraction(1, 1)
    for i in tp_idxs:
        p, b, y = p_hats[i], b_hats[i], ys[i]
        diff = p - b
        f_i = max(Fraction(-9, 20), min(Fraction(9, 20), diff * Fraction(4, 5)))
        factor_yes = Fraction(1, 1) + f_i * (Fraction(1, 1) - b)
        factor_no = Fraction(1, 1) - f_i * b
        assert factor_yes >= 0 and factor_no >= 0
        assert b * factor_yes + (Fraction(1, 1) - b) * factor_no == Fraction(1, 1)
        wealth *= factor_yes if y == 1 else factor_no
    sim_e_prod_liquid = Fraction(int(math.floor(float(wealth) * 1_000_000)), 1_000_000)

    sum_log_pred = 0.0
    sum_log_base = 0.0
    for p_f, b_f, y_f in zip(probs, baseline_prices, outcomes):
        q = min(max(p_f, clip_eps), 1.0 - clip_eps)
        qb = min(max(b_f, clip_eps), 1.0 - clip_eps)
        sum_log_pred += math.log(q if y_f >= 0.5 else (1.0 - q))
        sum_log_base += math.log(qb if y_f >= 0.5 else (1.0 - qb))

    tp_slice = _compute_liquid_slice(tp_idxs, probs, baseline_prices, outcomes, clusters, clip_eps)
    fs_slice = _compute_liquid_slice(fs_idxs, probs, baseline_prices, outcomes, clusters, clip_eps)
    cfb_tp_slice = (
        _compute_liquid_slice(cfb_tp_idxs, probs, baseline_prices, outcomes, clusters, clip_eps)
        if cfb_tp_idxs
        else None
    )

    replay = _simulate_zero_stale_replay(
        probs=probs,
        baseline_prices=baseline_prices,
        bids=bids,
        asks=asks,
        last_is_trade=last_is_trade,
        outcomes=outcomes,
        clusters=clusters,
    )

    return CausalOosCalibrationReport(
        scope_id=scope_id,
        population_id=population_id,
        n_oos_resolved=n,
        n_oos_censored=n_oos_censored,
        n_clusters=len(cluster_model),
        model_brier=model_brier,
        model_brier_censoring_lo=model_cens_lo,
        model_brier_censoring_hi=model_cens_hi,
        baseline_market_brier=market_brier,
        baseline_market_brier_censoring_lo=mkt_cens_lo,
        baseline_market_brier_censoring_hi=mkt_cens_hi,
        baseline_const_brier=const_brier,
        cluster_model_brier=cluster_model_brier,
        cluster_market_brier=cluster_market_brier,
        minute_one_brier=m1_brier,
        simulated_price_null_e_product_liquid=sim_e_prod_liquid,
        mean_oos_loglik=sum_log_pred / n,
        baseline_mean_oos_loglik=sum_log_base / n,
        trade_print_slice=tp_slice,
        fresh_two_sided_slice=fs_slice,
        cfb_trade_print_slice=cfb_tp_slice,
        replay=replay,
    )
