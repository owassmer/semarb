"""Wave 4A offline unit tests: zero-leak signers, exact tick-discrete partition arb,
CF Benchmarks 60s final-minute fact-collapse filtration, live SQLite tape record/replay,
3-clock freshness guard, latency-penalized paper broker, FIFO passive MM, and safety gates.
"""

from __future__ import annotations

import base64
from fractions import Fraction
from pathlib import Path
import time

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric import ed25519, rsa
import jwt
import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live import (
    AssetPriceTerms,
    CoinbaseCDPSigner,
    CredentialBundle,
    ExecutionMode,
    FinalMinuteSettlementFilter,
    KalshiSigner,
    LiveBookSnapshot,
    LiveClarification,
    LiveIndexTick,
    LiveTapeRecorder,
    LiveTapeReplayer,
    LiveTradePrint,
    PaperTradingBroker,
    PolymarketUSSigner,
    ThreeClockGuard,
    certify_live_calendar_ladder,
    certify_numeric_partition_cluster,
    kalshi_fee_adjusted_ladder,
    pmus_fee_adjusted_ladder,
)


def _make_book(
    venue: VenueKind,
    market_id: str,
    asks: list[tuple[Fraction, Fraction]],
    bids: list[tuple[Fraction, Fraction]],
    *,
    terms: AssetPriceTerms | None = None,
    fee_coeff: Fraction = Fraction(0),
    carry_apy: Fraction = Fraction(0),
    mono_ns: int | None = None,
    executable: bool | None = None,
) -> LiveBookSnapshot:
    raw = OrderBookLadder(
        asks=tuple(PriceLevel(p, q) for p, q in asks),
        bids=tuple(PriceLevel(p, q) for p, q in bids),
    )
    if venue is VenueKind.PMUS:
        fee_l = pmus_fee_adjusted_ladder(raw, fee_coeff)
    elif venue is VenueKind.KALSHI:
        fee_l = kalshi_fee_adjusted_ladder(raw, fee_coeff)
    else:
        fee_l = raw
    is_exec = (venue is not VenueKind.PM_INTL_SIGNAL) if executable is None else executable
    now_ns = time.monotonic_ns() if mono_ns is None else mono_ns
    return LiveBookSnapshot(
        venue=venue,
        market_id=market_id,
        event_id="ev-test",
        title=market_id,
        raw_ladder=raw,
        fee_adjusted_ladder=fee_l,
        venue_ts_ms=1_796_286_900_000,
        recv_ts_ms=1_796_286_900_050,
        mono_ns=now_ns,
        executable=is_exec,
        carry_apy=carry_apy,
        fee_coeff=fee_coeff,
        price_terms=terms,
    )


def test_zero_leak_signers_and_cryptographic_verification() -> None:
    # 1. PMUS Ed25519 (raw 64-byte base64 secret: 32-byte seed + 32-byte public key)
    ed_priv = ed25519.Ed25519PrivateKey.generate()
    ed_pub = ed_priv.public_key()
    raw_seed = ed_priv.private_bytes(
        serialization.Encoding.Raw, serialization.PrivateFormat.Raw, serialization.NoEncryption()
    )
    raw_pub = ed_pub.public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
    b64_secret = base64.b64encode(raw_seed + raw_pub).decode("ascii")

    pmus_signer = PolymarketUSSigner("pmus-key-1234567890", b64_secret)
    hdrs = pmus_signer.sign_headers("GET", "/v1/ws/markets?foo=bar", timestamp_ms=1796286900000)
    assert hdrs["X-PM-Access-Key"] == "pmus-key-1234567890"
    assert hdrs["X-PM-Timestamp"] == "1796286900000"
    # Verify Ed25519 signature stripped query params!
    ed_pub.verify(base64.b64decode(hdrs["X-PM-Signature"]), b"1796286900000GET/v1/ws/markets")
    assert b64_secret not in repr(pmus_signer)
    assert "<REDACTED>" in repr(pmus_signer)

    # 2. Kalshi Ed25519 AND RSA-PSS signers
    ed_pem = ed_priv.private_bytes(
        serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()
    ).decode("utf-8")
    k_ed = KalshiSigner("kalshi-ed-9999", ed_pem)
    kh_ed = k_ed.sign_headers("GET", "/trade-api/ws/v2", timestamp_ms=1796286900111)
    ed_pub.verify(base64.b64decode(kh_ed["KALSHI-ACCESS-SIGNATURE"]), b"1796286900111GET/trade-api/ws/v2")
    assert ed_pem not in repr(k_ed)

    rsa_priv = rsa.generate_private_key(public_exponent=65537, key_size=2048)
    rsa_pem = rsa_priv.private_bytes(
        serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()
    ).decode("utf-8")
    k_rsa = KalshiSigner("kalshi-rsa-8888", rsa_pem)
    kh_rsa = k_rsa.sign_headers("GET", "/trade-api/v2/portfolio/balance", timestamp_ms=1796286900222)
    assert kh_rsa["KALSHI-ACCESS-KEY"] == "kalshi-rsa-8888"
    assert len(base64.b64decode(kh_rsa["KALSHI-ACCESS-SIGNATURE"])) == 256
    assert "BEGIN PRIVATE KEY" not in repr(k_rsa)

    # 3. Coinbase CDP raw 64-byte base64 Ed25519 JWT signer
    cb = CoinbaseCDPSigner("organizations/org-1/apiKeys/key-1", b64_secret)
    tok = cb.build_rest_jwt("GET", "api.coinbase.com", "/api/v3/brokerage/accounts?limit=5", now_seconds=1796286900)
    decoded = jwt.decode(tok, ed_pub, algorithms=["EdDSA"], options={"verify_exp": False, "verify_nbf": False})
    assert decoded["iss"] == "cdp"
    assert decoded["uri"] == "GET api.coinbase.com/api/v3/brokerage/accounts"
    assert b64_secret not in repr(cb)

    bundle = CredentialBundle(pmus=pmus_signer, kalshi=k_ed, coinbase=cb)
    assert bundle.execution_mode is ExecutionMode.PAPER_ONLY
    assert bundle.summary()["pmus_authenticated"] is True
    assert bundle.summary()["kalshi_authenticated"] is True
    assert bundle.summary()["coinbase_cdp_alg"] == "EdDSA"


def test_exact_tick_partition_range_above_and_cross_venue_arb() -> None:
    now_ns = time.monotonic_ns()
    # Exact PMUS .99 / .00 tick boundaries (price_decimals=2):
    #   below_52700: <= 52699.99  -> tick < 5270000
    #   band_52700_53000: [52700.00, 52999.99] -> [5270000, 5300000)
    #   above_52700: >= 52700.00 -> tick >= 5270000
    #   above_53000 (Kalshi!): >= 53000.00 -> tick >= 5300000
    # Notice: band_52700_53000 + above_53000 == above_52700 identically on EVERY cent!
    books = [
        _make_book(
            VenueKind.PMUS,
            "btc-range-below-52700",
            asks=[(Fraction(30, 100), Fraction(100))],
            bids=[(Fraction(25, 100), Fraction(100))],
            terms=AssetPriceTerms("range", lower=None, upper=Fraction(5269999, 100), asset="BTC", index_symbol="BRTI", price_decimals=2),
            fee_coeff=Fraction(1, 100),
            mono_ns=now_ns,
        ),
        _make_book(
            VenueKind.PMUS,
            "btc-range-52700-53000",
            asks=[(Fraction(20, 100), Fraction(50))],
            bids=[(Fraction(18, 100), Fraction(50))],
            terms=AssetPriceTerms("range", lower=Fraction(52700), upper=Fraction(5299999, 100), asset="BTC", index_symbol="BRTI", price_decimals=2),
            fee_coeff=Fraction(1, 100),
            mono_ns=now_ns,
        ),
        _make_book(
            VenueKind.PMUS,
            "btc-above-52700",
            asks=[(Fraction(75, 100), Fraction(50))],
            bids=[(Fraction(72, 100), Fraction(50))],  # Rich bid -> sell Above(52700), buy Band + Kalshi Above(53000)!
            terms=AssetPriceTerms("above", lower=Fraction(52700), asset="BTC", index_symbol="BRTI", price_decimals=2),
            fee_coeff=Fraction(1, 100),
            mono_ns=now_ns,
        ),
        _make_book(
            VenueKind.KALSHI,
            "KXBTC-T53000",
            asks=[(Fraction(44, 100), Fraction(60))],
            bids=[(Fraction(41, 100), Fraction(60))],
            terms=AssetPriceTerms("above", lower=Fraction(53000), asset="BTC", index_symbol="BRTI", price_decimals=2),
            fee_coeff=Fraction(7, 100),
            mono_ns=now_ns,
        ),
        # Inject an illegal PM_INTL_SIGNAL book with absurd 0.01 ask -> MUST be excluded!
        _make_book(
            VenueKind.PM_INTL_SIGNAL,
            "pm-intl-fake-cheap",
            asks=[(Fraction(1, 100), Fraction(1000))],
            bids=[],
            terms=AssetPriceTerms("above", lower=Fraction(53000), asset="BTC", index_symbol="BRTI", price_decimals=2),
            mono_ns=now_ns,
        ),
    ]

    sig = certify_numeric_partition_cluster(books, cluster_id="btc-cross-venue")
    assert sig is not None
    assert sig.n_instruments == 4  # PM_INTL_SIGNAL strictly excluded!
    assert sig.n_partition_worlds == 3  # Exact 3-region cent partition, zero phantom gap!
    assert sig.certificate.duality_gap == Fraction(0)
    assert sig.is_executable_arb is True
    assert sig.certified_surplus > Fraction(0)
    assert all(leg.venue is not VenueKind.PM_INTL_SIGNAL for leg in sig.legs)


def test_final_minute_settlement_filter_fact_collapse() -> None:
    expiry_ms = 1_796_287_200_000
    filt = FinalMinuteSettlementFilter("BRTI", expiry_ts_ms=expiry_ms, window_seconds=60, max_move_per_sqrt_sec=Fraction(1, 1000))

    # Observe 55 of 60 seconds at $56,000 -> remaining 5 seconds cannot drag average below ~$55,980!
    state = None
    for sec in range(55):
        ts = expiry_ms - (60 - sec) * 1000
        state = filt.observe(
            LiveIndexTick("kalshi_cfbenchmarks", "BRTI", Fraction(56_000), None, ts, ts + 15, time.monotonic_ns())
        )
    assert state is not None
    assert state.observed_seconds == 55
    assert state.remaining_seconds == 5
    assert state.deterministic_lower > Fraction(55_900)
    assert state.deterministic_upper < Fraction(56_100)

    # Stale ask at 0.85 for Above(55500) is now deterministic PAYS 1.00 under the fact-collapse envelope!
    now_ns = time.monotonic_ns()
    books = [
        _make_book(
            VenueKind.PMUS,
            "btc-above-55500",
            asks=[(Fraction(85, 100), Fraction(20))],
            bids=[(Fraction(80, 100), Fraction(20))],
            terms=AssetPriceTerms("above", lower=Fraction(55_500), asset="BTC", index_symbol="BRTI"),
            mono_ns=now_ns,
        ),
        _make_book(
            VenueKind.PMUS,
            "btc-above-56500",
            asks=[(Fraction(15, 100), Fraction(20))],
            bids=[(Fraction(10, 100), Fraction(20))],  # Deterministic PAYS 0.00!
            terms=AssetPriceTerms("above", lower=Fraction(56_500), asset="BTC", index_symbol="BRTI"),
            mono_ns=now_ns,
        ),
    ]
    sig = certify_numeric_partition_cluster(
        books,
        cluster_id="btc-final-minute",
        settlement_bounds=(state.deterministic_lower, state.deterministic_upper),
    )
    assert sig is not None
    assert sig.n_partition_worlds == 1  # Both strikes deterministically collapsed!
    # Buy 20 of Above(55500) at 0.85 (+3.00) + Sell 20 of Above(56500) at 0.10 (+2.00) = +5.00 exact!
    assert sig.certified_surplus == Fraction(5)
    assert sig.certificate.duality_gap == Fraction(0)


def test_live_calendar_ladder_and_pm_intl_rejection() -> None:
    now_ns = time.monotonic_ns()
    # Early deadline overpriced relative to later deadline -> exact positive funded NPV!
    b_early = _make_book(
        VenueKind.KALSHI,
        "KXRATE-M1",
        asks=[(Fraction(68, 100), Fraction(10))],
        bids=[(Fraction(65, 100), Fraction(10))],
        carry_apy=Fraction(35, 1000),
        mono_ns=now_ns,
    )
    b_late = _make_book(
        VenueKind.KALSHI,
        "KXRATE-M6",
        asks=[(Fraction(50, 100), Fraction(10))],
        bids=[(Fraction(46, 100), Fraction(10))],
        carry_apy=Fraction(35, 1000),
        mono_ns=now_ns,
    )
    cal = certify_live_calendar_ladder([b_early, b_late], [30, 180], series_id="KXRATE")
    assert cal is not None
    assert cal.funded_npv == cal.dual_npv
    assert cal.funded_npv > Fraction(0)

    b_intl = _make_book(VenueKind.PM_INTL_SIGNAL, "pm-intl-cal", asks=[(Fraction(10, 100), Fraction(10))], bids=[], mono_ns=now_ns)
    with pytest.raises(PermissionError):
        certify_live_calendar_ladder([b_intl, b_late], [30, 180])


def test_live_tape_record_replay_and_three_clock_guard(tmp_path: Path) -> None:
    tape_path = tmp_path / "session.sqlite"
    rec = LiveTapeRecorder(tape_path)
    t0_ns = 10_000_000_000
    snap = _make_book(
        VenueKind.PMUS,
        "btc-above-55000",
        asks=[(Fraction(61, 100), Fraction(25))],
        bids=[(Fraction(59, 100), Fraction(40))],
        terms=AssetPriceTerms("above", lower=Fraction(55000), asset="BTC", index_symbol="BRTI"),
        fee_coeff=Fraction(1, 100),
        mono_ns=t0_ns,
    )
    tick = LiveIndexTick("kalshi_cfbenchmarks", "BRTI", Fraction(5584394, 100), None, 1796286960600, 1796286960618, t0_ns + 500_000)
    tr = LiveTradePrint(VenueKind.PMUS, "btc-above-55000", Fraction(60, 100), Fraction(12), "buy", 1796286960700, 1796286960710, t0_ns + 1_000_000)
    cl = LiveClarification(VenueKind.PM_INTL_SIGNAL, "m-1", "e-1", "c-1", "Official BRTI source confirmed.", 1796286960800)

    rec.record_book(snap)
    rec.record_index(tick)
    rec.record_trade(tr)
    rec.record_clarification(cl)
    counts = rec.event_counts()
    rec.close()

    assert counts == {"book": 1, "index": 1, "trade": 1, "clarification": 1}

    replayed = list(LiveTapeReplayer(tape_path).iter_events())
    assert len(replayed) == 4
    assert isinstance(replayed[0], LiveBookSnapshot)
    assert replayed[0].best_ask == Fraction(61, 100)
    assert replayed[0].price_terms == snap.price_terms
    assert isinstance(replayed[1], LiveIndexTick) and replayed[1].value == Fraction(5584394, 100)
    assert isinstance(replayed[2], LiveTradePrint) and replayed[2].size == Fraction(12)

    guard = ThreeClockGuard(max_book_age_ms=500.0, max_cross_leg_skew_ms=200.0, max_oracle_age_ms=500.0)
    assert guard.check_cluster([snap], oracle_tick=tick, now_mono_ns=t0_ns + 100_000_000).fresh is True
    stale = guard.check_cluster([snap], oracle_tick=tick, now_mono_ns=t0_ns + 900_000_000)
    assert stale.fresh is False and stale.stale_reason is not None and "stale_book" in stale.stale_reason


def test_paper_broker_latency_survival_partial_unwind_fifo_mm_and_gates() -> None:
    t0 = 100_000_000_000
    terms_a = AssetPriceTerms("above", lower=Fraction(50000), asset="BTC", index_symbol="BRTI")
    terms_b = AssetPriceTerms("above", lower=Fraction(55000), asset="BTC", index_symbol="BRTI")
    # Classic monotonicity arb: Above(55000) bid 0.65 > Above(50000) ask 0.50!
    b_lo = _make_book(VenueKind.PMUS, "above-50k", asks=[(Fraction(50, 100), Fraction(10))], bids=[(Fraction(46, 100), Fraction(10))], terms=terms_a, mono_ns=t0)
    b_hi = _make_book(VenueKind.PMUS, "above-55k", asks=[(Fraction(68, 100), Fraction(10))], bids=[(Fraction(65, 100), Fraction(10))], terms=terms_b, mono_ns=t0)
    sig = certify_numeric_partition_cluster([b_lo, b_hi], cluster_id="mono-arb")
    assert sig is not None and sig.certified_surplus == Fraction(3, 2)  # 10 * (0.65 - 0.50) = 1.50

    broker = PaperTradingBroker(latency_ms=300.0, max_trade_notional=Fraction(500))

    # 1) Full survival after 300ms latency -> exact 100% capture!
    pending = broker.submit_numeric_signal(sig, [b_lo, b_hi], now_mono_ns=t0)
    assert hasattr(pending, "scheduled_exec_mono_ns")
    recs = broker.settle_pending_against_books(
        {(VenueKind.PMUS, "above-50k"): b_lo, (VenueKind.PMUS, "above-55k"): b_hi},
        now_mono_ns=t0 + 350_000_000,
    )
    assert len(recs) == 1
    assert recs[0].status == "filled"
    assert recs[0].realized_surplus == Fraction(3, 2)
    assert recs[0].unwind_loss == Fraction(0)

    # 2) Partial fill: thin leg fills, second leg vanishes during 300ms -> emergency unwind charges real spread loss!
    b_hi_gone = _make_book(VenueKind.PMUS, "above-55k", asks=[(Fraction(68, 100), Fraction(10))], bids=[], terms=terms_b, mono_ns=t0 + 400_000_000)
    b_lo_thin = _make_book(VenueKind.PMUS, "above-50k", asks=[(Fraction(50, 100), Fraction(4))], bids=[(Fraction(46, 100), Fraction(10))], terms=terms_a, mono_ns=t0 + 400_000_000)
    # Give b_lo slightly less depth than b_hi at signal time so b_lo executes first in fragility order, then b_hi vanishes!
    b_lo_s2 = _make_book(VenueKind.PMUS, "above-50k", asks=[(Fraction(50, 100), Fraction(8))], bids=[(Fraction(46, 100), Fraction(10))], terms=terms_a, mono_ns=t0 + 400_000_000)
    b_hi_s2 = _make_book(VenueKind.PMUS, "above-55k", asks=[(Fraction(68, 100), Fraction(10))], bids=[(Fraction(65, 100), Fraction(10))], terms=terms_b, mono_ns=t0 + 400_000_000)
    sig2 = certify_numeric_partition_cluster([b_lo_s2, b_hi_s2], cluster_id="mono-arb-2")
    assert sig2 is not None
    broker.submit_numeric_signal(sig2, [b_lo_s2, b_hi_s2], now_mono_ns=t0 + 400_000_000)
    # At t + 300ms: b_lo still has 4 ask, b_hi bid vanished -> b_hi has 0 liquidity so b_hi is thinnest (aborts cleanly!).
    recs2 = broker.settle_pending_against_books(
        {(VenueKind.PMUS, "above-50k"): b_lo_thin, (VenueKind.PMUS, "above-55k"): b_hi_gone},
        now_mono_ns=t0 + 750_000_000,
    )
    assert recs2[0].status == "missed_latency"
    assert recs2[0].unwind_loss == Fraction(0)

    # 3) FIFO Queue Passive MM simulation
    order = broker.place_passive_quote(b_lo, side="buy", price=Fraction(46, 100), quantity=Fraction(5), now_mono_ns=t0)
    assert order.queue_ahead == Fraction(10)  # 10 resting ahead at 0.46!
    fills_1 = broker.on_live_trade_print(LiveTradePrint(VenueKind.PMUS, "above-50k", Fraction(46, 100), Fraction(6), "sell", None, 0, t0))
    assert fills_1 == [] and order.queue_ahead == Fraction(4)
    fills_2 = broker.on_live_trade_print(LiveTradePrint(VenueKind.PMUS, "above-50k", Fraction(46, 100), Fraction(7), "sell", None, 0, t0))
    assert fills_2 == [(order.order_id, Fraction(3))]
    assert order.filled_qty == Fraction(3)

    # 4) Hard PM_INTL_SIGNAL execution block!
    b_intl = _make_book(VenueKind.PM_INTL_SIGNAL, "pm-intl-1", asks=[(Fraction(50, 100), Fraction(10))], bids=[(Fraction(45, 100), Fraction(10))], mono_ns=t0)
    with pytest.raises(PermissionError):
        broker.place_passive_quote(b_intl, side="buy", price=Fraction(45, 100), quantity=Fraction(1))
    assert broker.pm_intl_violations == 1

    # Fresh clean broker passes Gate 1 + Gate 2!
    clean_broker = PaperTradingBroker(latency_ms=300.0)
    clean_broker.submit_numeric_signal(sig, [b_lo, b_hi], now_mono_ns=t0)
    clean_broker.settle_pending_against_books(
        {(VenueKind.PMUS, "above-50k"): b_lo, (VenueKind.PMUS, "above-55k"): b_hi},
        now_mono_ns=t0 + 350_000_000,
    )
    gates = clean_broker.evaluate_graduation_gates()
    assert gates.gate1_safety_invariants is True
    assert gates.gate2_positive_net_edge is True
    assert gates.checks["pm_intl_violations"] == 0
    assert gates.checks["latency_capture_ratio"] == 1.0
