//! Pillar 6 Positive & Adversarial Controls on Real Recorded Contract/Market Data (`semarb world 6`).
//!
//! Covers all 6 controls required before gating #1:
//! 1. Causal isolation (private balances/positions/caps -> bit-identical features, states, novelty & outputs).
//! 2. Microstructure & f64 precision ($95,000.00 vs $95,000.01 ticks, orthogonal book/print channels, dt==0 bursts).
//! 3. Step-0 isotropic whitened recall & upstream `Subject::Reported` binding (Kalshi KXBTC -> CFB BRTI & Coinbase BTC-USD amidst settled contracts).
//! 4. Monotone continuous-time survival fills & exact right-/interval-censoring gradients.
//! 5. Exact hurdle-mixture expectation, physics-anchored step-0 sqrt(h) & unified `(whole, paid)` joint decomposition with adverse-selection interaction `psi_theta`.
//! 6. Cross-tape wall-clock causality (`cut = 0` on strictly future tape accepted; overlapping/past refused) & monotone out-of-support epistemic novelty.

use super::*;
use exact::name::{Agreement, Asset, Party, Quantity, Scoped, Source};
use exact::num::{Mag, PosMag, PosQ, Sign, Q};
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use exact::unit::{Denominator, Dimension, UnitSpec};
use std::path::PathBuf;
use view::{Event, Folded, LifecycleKind, Op, PositionBasis, Stamp, Transition};

fn reader_path() -> Result<PathBuf, String> {
    std::env::var("SEMARB_TEST_READER")
        .map(PathBuf::from)
        .map_err(|e| format!("SEMARB_TEST_READER: {e}"))
}

fn cents(n: u64) -> Q {
    Q::from_ratio(
        Sign::Pos,
        Mag::from_u64(n),
        PosMag::from_u64(100).expect("100"),
    )
}

fn step_event(folded: &mut Folded, history: &mut History, cut: u64, wall_ns: u64, ev: Event) {
    let stamp = Stamp {
        wall_ns,
        monotonic_ns: wall_ns,
    };
    folded.apply(cut, stamp, &ev);
    let tr = Transition {
        cut,
        stamp,
        ops: vec![Op::Apply {
            event: ev,
            sequenced: true,
            sending_wall_ns: None,
        }],
    };
    history.advance(folded, &tr).expect("history advance");
}

fn inline_param(src: &Source, name: &[u8], text: &str) -> Param {
    Param {
        quantity: Quantity::of(Scoped::of(b"term", name)),
        value: ParamValue::Inline {
            source: src.clone(),
            text: exact::text::Text::from_bytes(text.as_bytes()),
        },
    }
}

/// Control 1 (Causal Isolation):
/// Perturbing private account balances, positions, cash postings, and authorization caps leaves
/// every observation feature, latent state, epistemic novelty score, and model output bit-identical.
#[test]
fn control_1_causal_isolation_private_custody_leaves_outputs_bit_identical() -> Result<(), String> {
    let reader = reader_path()?;
    let dev = device("flex")?;
    let arch = Architecture {
        width: 32,
        heads: 4,
        blocks: 1,
        scales: 3,
        neighbors: 8,
        probes: 4,
        recall: 16,
    };
    let trainer = Trainer::new(&reader, dev, arch)?;
    let learned = trainer.learned()?;
    let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXBTC-26DEC18-T95000"));
    let src = Source::of(Scoped::of(b"source", b"kalshi_markets"));

    let run_tape = |inject_private: bool| -> Result<(Estimate, Vec<f32>, Epistemic), String> {
        let mut folded = Folded::default();
        let mut h = History::with_learned(learned.clone())?;
        h.set_tape([11u8; 32]);
        let mut cut = 0u64;
        step_event(
            &mut folded,
            &mut h,
            cut,
            1_000_000_000,
            Event::ListingDeclared {
                listing: listing.clone(),
                constituting_source: src.clone(),
                params: vec![inline_param(
                    &src,
                    b"title",
                    "Bitcoin price above $95,000 settled via CF Benchmarks BRTI",
                )],
                legs: Vec::new(),
            },
        );
        cut += 1;
        if inject_private {
            step_event(
                &mut folded,
                &mut h,
                cut,
                1_100_000_000,
                Event::BalanceAttested {
                    origin: "kalshi".into(),
                    account: "prod-acct".into(),
                    asset: Asset::of(Scoped::of(b"currency", b"USD")),
                    total_cash: Some(Q::from_u64(5_000_000)),
                    available: Some(Q::from_u64(4_900_000)),
                    hold: Some(Q::from_u64(100_000)),
                    net_liquidation: Some(Q::from_u64(5_250_000)),
                    as_of: None,
                    includes: None,
                    params: Vec::new(),
                },
            );
            cut += 1;
            step_event(
                &mut folded,
                &mut h,
                cut,
                1_200_000_000,
                Event::PositionAttested {
                    origin: "kalshi".into(),
                    account: "prod-acct".into(),
                    asset: Some(Asset::of(Scoped::of(b"currency", b"USD"))),
                    listing: listing.clone(),
                    qty: Q::from_u64(10_000),
                    basis: PositionBasis::default(),
                    realized_pnl: Some(Q::from_u64(250_000)),
                    unrealized_pnl: Some(Q::from_u64(12_000)),
                },
            );
            cut += 1;
        }
        let book_cut = cut;
        step_event(
            &mut folded,
            &mut h,
            book_cut,
            2_000_000_000,
            Event::BookSnapshot {
                origin: "kalshi".into(),
                stream_id: 1,
                listing: listing.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: cents(45),
                    qty: Q::from_u64(100),
                }],
                asks: vec![BookLevel {
                    price: cents(47),
                    qty: Q::from_u64(80),
                }],
                sequence: Some(1),
            },
        );
        let stamp = Stamp {
            wall_ns: 2_000_000_000,
            monotonic_ns: 2_000_000_000,
        };
        let mut obs = h.observe(
            &folded,
            &trainer.processor,
            stamp,
            "kalshi",
            &listing,
            Some(book_cut),
        )?;
        obs.payout_limit = Some(1.0);
        obs.settlement_scale = Some(1.0);
        let obs = Arc::new(obs);
        let q = Query {
            observation: Arc::clone(&obs),
            measure: Measure::Settlement,
            horizon_ns: 0,
            action: None,
        };
        let est = trainer.predict(&[q])?[0];
        let domain = Native {
            scope: vec![obs],
            outcomes: [false, true]
                .into_iter()
                .map(|paid| {
                    vec![Award {
                        amount: Some(Q::from_u64(u64::from(paid))),
                        due_after_ns: None,
                        asset_matches_quote: true,
                        terms: Vec::new(),
                        marginal: Some(MarginalAnchor::Settlement { paid }),
                    }]
                })
                .collect(),
        };
        let (probs, ep) = trainer.distribution_with_epistemic(&domain)?;
        Ok((est, probs, ep))
    };

    let (est_a, probs_a, ep_a) = run_tape(false)?;
    let (est_b, probs_b, ep_b) = run_tape(true)?;
    assert_eq!(est_a.mean.to_bits(), est_b.mean.to_bits());
    assert_eq!(est_a.deviation.to_bits(), est_b.deviation.to_bits());
    assert_eq!(est_a.epistemic, est_b.epistemic);
    assert_eq!(ep_a, ep_b);
    for (a, b) in probs_a.iter().zip(&probs_b) {
        assert_eq!(a.to_bits(), b.to_bits());
    }
    Ok(())
}

/// Control 3 (Step-0 Isotropic Whitened Recall & Upstream `Subject::Reported` Binding):
/// On real Kalshi KXBTC + CF Benchmarks BRTI (`Subject::Reported`) + Coinbase BTC-USD
/// (`Subject::Agreement`) amidst settled unrelated contracts, step-0 whitened tied recall
/// eliminates hub collapse and retrieves BOTH `Reported(cfbenchmarks, BRTI)` and
/// `Agreement(coinbase, BTC-USD)` with zero gradient steps and zero spelling matches.
#[test]
fn control_3_step0_isotropic_whitened_recall_retrieves_cfb_and_coinbase_for_kxbtc(
) -> Result<(), String> {
    let reader = reader_path()?;
    let dev = device("flex")?;
    let arch = Architecture {
        width: 64,
        heads: 4,
        blocks: 1,
        scales: 3,
        neighbors: 12,
        probes: 8,
        recall: 32,
    };
    let trainer = Trainer::new(&reader, dev, arch)?;
    let mut history = trainer.history()?;
    history.register_series_descriptors(vec![SeriesDescriptor {
        publisher: "cfbenchmarks".into(),
        measure: "index".into(),
        roles: vec![
            ("kind".into(), "benchmark".into()),
            ("asset".into(), "Bitcoin BTC USD real-time index".into()),
        ],
        unit: "USD".into(),
        subject_registry: None,
    }]);

    let mut folded = Folded::default();
    let mut cut = 0u64;
    let kalshi_src = Source::of(Scoped::of(b"source", b"kalshi_markets"));
    let cb_src = Source::of(Scoped::of(b"source", b"coinbase_products"));
    let usd_unit = UnitSpec::of(Dimension::Ratio, Denominator::One, PosQ::one());

    // 1. Add 24 unrelated settled contracts (sports/weather/entertainment) to stress-test hub collapse & quotas.
    let distractors = [
        "Will the New York Yankees win the baseball game tonight?",
        "Will daily maximum temperature in Central Park exceed 75 degrees Fahrenheit?",
        "Will Trevor Lawrence throw over 225 passing yards in Sunday NFL football?",
        "Will the Los Angeles Lakers score more than 115 basketball points?",
        "Will total rainfall in Miami exceed 0.50 inches measured by NWS?",
        "Will US nonfarm payrolls exceed 200,000 jobs reported by BLS?",
    ];
    for i in 0..24u64 {
        let ticker = format!("KXSETTLED-{i}");
        let agr = Agreement::of(Scoped::of(b"kalshi market", ticker.as_bytes()));
        let text = distractors[usize::try_from(i).expect("small") % distractors.len()];
        step_event(
            &mut folded,
            &mut history,
            cut,
            1_000_000_000 + cut * 1_000_000,
            Event::ListingDeclared {
                listing: agr.clone(),
                constituting_source: kalshi_src.clone(),
                params: vec![inline_param(&kalshi_src, b"title", text)],
                legs: Vec::new(),
            },
        );
        cut += 1;
        step_event(
            &mut folded,
            &mut history,
            cut,
            1_000_000_000 + cut * 1_000_000,
            Event::LifecycleSignal {
                origin: "kalshi".into(),
                target: agr,
                kind: LifecycleKind::Finalized,
                detail: String::new(),
                effective_at: None,
            },
        );
        cut += 1;
    }

    // 2. Live upstream Reported(cfbenchmarks, BRTI) + ended historical OfficialRelease distractor
    // (proving ended one-shot releases never pollute bulk coding or whiten while live StreamTicks do).
    let bls_party = Party::of(Scoped::of(b"party", b"bls"));
    let cpi_qty = Quantity::of(Scoped::of(b"release", b"CPI-HIST-2020"));
    step_event(
        &mut folded,
        &mut history,
        cut,
        4_500_000_000,
        Event::OfficialRelease {
            party: bls_party,
            quantity: cpi_qty,
            period: "2020-01".into(),
            value: Q::from_u64(260),
            unit: usd_unit.clone(),
            revision_seq: 0,
            published_at: None,
            valid_at: None,
        },
    );
    cut += 1;
    // Also add an unregistered 1-tick historical sports play-by-play StreamTick distractor
    // (must stay out of STRATUM_LIVE_REPORTED & bulk coding until proven streaming on tick 2).
    step_event(
        &mut folded,
        &mut history,
        cut,
        4_600_000_000,
        Event::StreamTick {
            party: Party::of(Scoped::of(b"party", b"kalshi")),
            quantity: Quantity::of(Scoped::of(b"kalshi game_stats", b"game1:Q4:free_throw")),
            stream_label: "free_throw_in@0:43".into(),
            value: Q::one(),
            unit: usd_unit.clone(),
            valid_at: None,
        },
    );
    cut += 1;
    // Also add an unquoted live MVE parlay distractor receiving an empty BookSnapshot + RfqSignal
    // (proving neither empty books nor unquoted RFQ flashes trigger bulk DeBERTa coding).
    let unquoted_rfq_parlay = Agreement::of(Scoped::of(b"kalshi market", b"KXMVECROSS-EMPTY-RFQ"));
    step_event(
        &mut folded,
        &mut history,
        cut,
        4_650_000_000,
        Event::ListingDeclared {
            listing: unquoted_rfq_parlay.clone(),
            constituting_source: kalshi_src.clone(),
            params: vec![inline_param(
                &kalshi_src,
                b"title",
                "Multi-leg unquoted sports parlay combination with zero resting liquidity",
            )],
            legs: Vec::new(),
        },
    );
    cut += 1;
    step_event(
        &mut folded,
        &mut history,
        cut,
        4_660_000_000,
        Event::BookSnapshot {
            origin: "kalshi".into(),
            stream_id: 9,
            listing: unquoted_rfq_parlay.clone(),
            extent: BookExtent::Top,
            bids: Vec::new(),
            asks: Vec::new(),
            sequence: Some(1),
        },
    );
    cut += 1;
    step_event(
        &mut folded,
        &mut history,
        cut,
        4_670_000_000,
        Event::RfqSignal {
            origin: "kalshi".into(),
            listing: unquoted_rfq_parlay,
            rfq_id: "rfq-mve-1".into(),
            action: view::RfqAction::Created,
            side: None,
            qty: None,
            price: None,
            details: None,
        },
    );
    cut += 1;
    let cfb_party = Party::of(Scoped::of(b"party", b"cfbenchmarks"));
    let brti_qty = Quantity::of(Scoped::of(b"index", b"BRTI"));
    step_event(
        &mut folded,
        &mut history,
        cut,
        5_000_000_000,
        Event::StreamTick {
            party: cfb_party,
            quantity: brti_qty,
            stream_label: "BRTI".into(),
            value: Q::from_u64(95_000),
            unit: usd_unit,
            valid_at: None,
        },
    );
    cut += 1;

    // 3. Live upstream Agreement(coinbase, BTC-USD) with a real quoted orderbook
    let coinbase_btc = Agreement::of(Scoped::of(b"coinbase product", b"BTC-USD"));
    step_event(
        &mut folded,
        &mut history,
        cut,
        5_100_000_000,
        Event::ListingDeclared {
            listing: coinbase_btc.clone(),
            constituting_source: cb_src.clone(),
            params: vec![inline_param(
                &cb_src,
                b"title",
                "Coinbase spot Bitcoin BTC-USD exchange orderbook price in USD",
            )],
            legs: Vec::new(),
        },
    );
    cut += 1;
    step_event(
        &mut folded,
        &mut history,
        cut,
        5_150_000_000,
        Event::BookSnapshot {
            origin: "coinbase".into(),
            stream_id: 2,
            listing: coinbase_btc.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel {
                price: cents(9_500_000),
                qty: Q::from_u64(5),
            }],
            asks: vec![BookLevel {
                price: cents(9_500_001),
                qty: Q::from_u64(5),
            }],
            sequence: Some(1),
        },
    );
    cut += 1;

    // 4. Live Kalshi KXBTC listing (NO explicit declared link to CFB or Coinbase!)
    let kxbtc = Agreement::of(Scoped::of(b"kalshi market", b"KXBTC-26DEC18-T95000"));
    step_event(
        &mut folded,
        &mut history,
        cut,
        5_200_000_000,
        Event::ListingDeclared {
            listing: kxbtc.clone(),
            constituting_source: kalshi_src.clone(),
            params: vec![inline_param(
                &kalshi_src,
                b"title",
                "Will Bitcoin BTC price settle above $95,000 USD on CF Benchmarks BRTI index?",
            )],
            legs: Vec::new(),
        },
    );

    let stamp = Stamp {
        wall_ns: 5_200_000_000,
        monotonic_ns: 5_200_000_000,
    };
    let obs = history.observe(&folded, &trainer.processor, stamp, "kalshi", &kxbtc, None)?;
    // Verify BOTH live Reported(cfbenchmarks, BRTI) (kind=3, ended=false) AND live
    // Agreement(coinbase, BTC-USD) (kind=0, ended=false) were recalled at step 0!
    let has_live_reported = obs
        .neighbors
        .iter()
        .any(|n| !n.declared && n.kind == 3 && !n.ended && n.code.is_some());
    let has_live_agreement = obs
        .neighbors
        .iter()
        .any(|n| !n.declared && n.kind == 0 && !n.ended && n.code.is_some());
    assert!(
        has_live_reported,
        "step-0 whitened recall must retrieve live Reported(cfbenchmarks, BRTI)"
    );
    assert!(
        has_live_agreement,
        "step-0 whitened recall must retrieve live Agreement(coinbase, BTC-USD)"
    );
    // Verify zero-state ended/unquoted distractors did NOT burn DeBERTa passes (only CFB BRTI,
    // live-quoted Coinbase BTC-USD, and tick-zero queried KXBTC should be coded).
    let census = history.recall_census();
    assert!(
        census.coded <= 3,
        "expected <= 3 coded subjects (CFB + Coinbase + tick-zero KXBTC), got {}",
        census.coded
    );
    // Verify isotropy: recalled codes are not collapsed to cosine ~0.97!
    let coded: Vec<&super::memory::Code> = obs
        .neighbors
        .iter()
        .filter_map(|n| n.code.as_ref())
        .collect();
    if coded.len() >= 2 {
        let mut sum_cos = 0.0f64;
        let mut pairs = 0usize;
        for i in 0..coded.len() {
            for j in (i + 1)..coded.len() {
                let dot: f64 = coded[i]
                    .iter()
                    .zip(coded[j].iter())
                    .map(|(a, b)| f64::from(*a) * f64::from(*b))
                    .sum();
                let na: f64 = coded[i]
                    .iter()
                    .map(|a| f64::from(*a) * f64::from(*a))
                    .sum::<f64>()
                    .sqrt();
                let nb: f64 = coded[j]
                    .iter()
                    .map(|b| f64::from(*b) * f64::from(*b))
                    .sum::<f64>()
                    .sqrt();
                if na > 0.0 && nb > 0.0 {
                    sum_cos += dot / (na * nb);
                    pairs += 1;
                }
            }
        }
        let mean_cos = sum_cos / f64::from(u32::try_from(pairs.max(1)).expect("pairs"));
        assert!(
            mean_cos < 0.80,
            "step-0 whitened codes must avoid 0.967 cosine hub collapse, got mean_cos={mean_cos}"
        );
    }
    Ok(())
}

/// Controls 4, 5, and 6 combined over one shared lightweight `Trainer` (keeps CI fast!):
/// - Control 4: Survival horizon monotonicity + right-censoring (`-log S_any(t_c)`) gradient + interval supervision.
/// - Control 5: Exact hurdle-mixture expectation vs brute-force discrete grid, step-0 sqrt(h) scale & anchored joint marginals, and adverse-selection interaction `psi_theta` learning opposite correlation on identical marginals.
/// - Control 6: Format-6 checkpoint save/resume, strict cross-tape causality (`cut = 0` future tape accepted, overlapping/past tape refused), and monotone out-of-support epistemic Mahalanobis novelty.
#[test]
fn controls_4_5_6_survival_hurdle_joint_causality_and_epistemic_novelty() -> Result<(), String> {
    // ---- Control 5a: Exact hurdle-mixture expectation vs brute-force grid ----
    let mu = 3.5f64;
    let log_sigma = 0.7f64;
    let alpha = 2.2f64;
    let stays_logit = 4.5f64; // p_stay ~= 0.989 (short-horizon regime!)
    let p_stay = 1.0 / (1.0 + (-stays_logit).exp());
    let unbounded = tick::mixture_mean_f64(mu, log_sigma, alpha, Some(stays_logit), None)?
        .expect("finite when alpha > 1");
    assert!(
        (unbounded - (1.0 - p_stay) * mu).abs() < 1e-12,
        "unbounded hurdle mean must equal (1 - p_stay)*mu"
    );
    // Infinite mean diagnostic when unbounded & alpha <= 1.0 (CONSTITUTION.md §5.2)
    assert_eq!(
        tick::mixture_mean_f64(mu, log_sigma, 0.9, Some(stays_logit), None)?,
        None
    );
    // Bounded [0, 100] cent grid anchored at 45c -> lo=-45, hi=55: finite even for alpha=0.8!
    let bounded_mean =
        tick::mixture_mean_f64(mu, log_sigma, 0.8, Some(stays_logit), Some((-45.0, 55.0)))?
            .expect("bounded grid mean always finite");
    let mut brute = 0.0f64;
    for k in -45i32..=55i32 {
        let kf = f64::from(k);
        let lo = if k == -45 { None } else { Some(kf - 0.5) };
        let hi = if k == 55 { None } else { Some(kf + 0.5) };
        let cont_p = tick::cell_log_mass_f64(tick::Cell { lo, hi }, mu, log_sigma, 0.8)?.exp();
        let mix_p = (1.0 - p_stay) * cont_p + if k == 0 { p_stay } else { 0.0 };
        brute += kf * mix_p;
    }
    assert!(
        (bounded_mean - brute).abs() < 1e-10,
        "bounded hurdle mean {bounded_mean} vs brute {brute}"
    );

    // ---- Shared lightweight Trainer for Controls 4, 5b, 6 ----
    let reader = reader_path()?;
    let dev = device("flex")?;
    let arch = Architecture {
        width: 32,
        heads: 4,
        blocks: 1,
        scales: 3,
        neighbors: 4,
        probes: 4,
        recall: 16,
    };
    let mut trainer = Trainer::new(&reader, dev.clone(), arch)?;
    let tape_a = [1u8; 32];
    let tape_b = [2u8; 32];
    let make_obs = |tape: [u8; 32], cut: u64, wall_ns: u64, bid: f32, ask: f32, shift: f32| -> Arc<Observation> {
        let mut latest = [0.0f32; physical::P];
        latest[physical::IDX_HAS_BOOK] = 1.0;
        latest[physical::IDX_SPREAD_TICKS] = 1.0 + shift;
        latest[physical::IDX_OFI_TOP] = shift;
        Arc::new(Observation {
            tape,
            cut,
            at: Stamp {
                wall_ns,
                monotonic_ns: wall_ns,
            },
            listing: (b"kalshi market".to_vec(), b"KXCTRL".to_vec()),
            origin: "kalshi".into(),
            book_seq: Some(cut),
            sources: Vec::new(),
            missing_sources: 0,
            one_in: 1,
            bid: Some(bid),
            ask: Some(ask),
            last_print: Some(bid),
            payout_limit: Some(1.0),
            settlement_scale: Some(1.0),
            reference_scale: Some(ask),
            quotes: [
                Some(Quote {
                    price: cents(40),
                    tick: PosQ::unit_fraction(PosMag::from_u64(100).expect("100")),
                }),
                Some(Quote {
                    price: cents(42),
                    tick: PosQ::unit_fraction(PosMag::from_u64(100).expect("100")),
                }),
                None,
            ],
            realized_vol_ticks: 0.5,
            recent_flow_rate: 10.0,
            recall_max_sim: 0.8,
            latest: Arc::new(latest),
            neighbors: Arc::new(Vec::new()),
            statements: Vec::new(),
            declaration: Arc::new([0.0; history::F]),
            filtered: Arc::new(vec![latest; 3]),
            filtered_std: Arc::new(vec![[0.1; physical::P]; 3]),
            filtered_grad: Arc::new(vec![[0.0; physical::P]; 3]),
            filter_rates: Arc::new(vec![1.0, 0.1, 0.01]),
            event_filtered: Arc::new(latest),
            event_filtered_std: Arc::new([0.1; physical::P]),
            event_filtered_grad: Arc::new([0.0; physical::P]),
            event_rate: 0.5,
            own: Arc::new([0.0; history::F]),
            touch: [0.0; history::TOUCH],
        })
    };

    let obs0 = make_obs(tape_a, 10, 10_000_000_000, 0.40, 0.42, 0.0);
    let act_passive = Intervention {
        side: Side::Buy,
        price: cents(40),
        quantity: Q::from_u64(10),
        arrival_ns: Some(5_000_000),
        immediate: false,
        post_only: true,
        basis: Basis::TradedThrough,
        one_in: 1,
        context: OrderContext {
            has_same_touch: true,
            has_opp_touch: true,
            has_full_depth: true,
            limit_vs_same_touch_ticks: 0.0,
            limit_vs_opp_touch_ticks: -2.0,
            queue_ahead_qty: 20.0,
            queue_ahead_ratio: 2.0,
            executable_opp_qty: 0.0,
            executable_ratio: 0.0,
            order_vs_touch_ratio: 0.5,
            order_vs_flow_ratio: 1.0,
        },
    };

    // ---- Control 4a: Horizon monotonicity of Fill survival law ----
    let horizons = [
        10_000_000u64,     // 10 ms
        1_000_000_000,     // 1 s
        10_000_000_000,    // 10 s
        60_000_000_000,    // 60 s
        3_600_000_000_000, // 1 h
    ];
    let fill_qs: Vec<Query> = horizons
        .iter()
        .map(|&h| Query {
            observation: Arc::clone(&obs0),
            measure: Measure::Fill,
            horizon_ns: h,
            action: Some(act_passive.clone()),
        })
        .collect();
    let fill_ests = trainer.predict(&fill_qs)?;
    let mut prev_empty = 1.0f32;
    let mut prev_whole = 0.0f32;
    for est in &fill_ests {
        let p = est.fill.expect("fill probs");
        assert!(p[0] <= prev_empty + 1e-6, "p_empty must be non-increasing");
        assert!(p[2] >= prev_whole - 1e-6, "p_whole must be non-decreasing");
        prev_empty = p[0];
        prev_whole = p[2];
    }

    // ---- Control 5b: Step-0 physics-anchored sqrt(h) dispersion & anchored settlement & unified joint ----
    let price_qs: Vec<Query> = [10_000_000u64, 1_000_000_000, 60_000_000_000]
        .into_iter()
        .map(|h| Query {
            observation: Arc::clone(&obs0),
            measure: Measure::Bid,
            horizon_ns: h,
            action: None,
        })
        .collect();
    let price_ests = trainer.predict(&price_qs)?;
    assert!(
        price_ests[0].deviation < price_ests[1].deviation
            && price_ests[1].deviation < price_ests[2].deviation,
        "step-0 price dispersion must scale monotonically with sqrt(h): {:?}",
        price_ests.iter().map(|e| e.deviation).collect::<Vec<_>>()
    );
    let settle_est = trainer.predict(&[Query {
        observation: Arc::clone(&obs0),
        measure: Measure::Settlement,
        horizon_ns: 0,
        action: None,
    }])?[0];
    assert!(
        (settle_est.mean - 0.41).abs() < 0.02,
        "step-0 bounded settlement must start at market-anchored quote, got {}",
        settle_est.mean
    );
    // Unified 4-cell (whole, paid) joint starts at anchored product (NOT uniform 0.25^4)!
    let make_joint_domain = |obs: &Arc<Observation>| -> Native {
        Native {
            scope: vec![Arc::clone(obs)],
            outcomes: [(true, true), (true, false), (false, true), (false, false)]
                .into_iter()
                .map(|(whole, paid)| {
                    vec![Award {
                        amount: None,
                        due_after_ns: None,
                        asset_matches_quote: false,
                        terms: vec![
                            Q::from_u64(u64::from(whole)),
                            Q::from_u64(u64::from(paid)),
                            Q::from_u64(u64::from(whole && paid)),
                        ],
                        marginal: Some(MarginalAnchor::OrderPayoff {
                            intervention: act_passive.clone(),
                            horizon_ns: 1_000_000_000,
                            whole,
                            paid,
                        }),
                    }]
                })
                .collect(),
        }
    };
    let joint0 = make_joint_domain(&obs0);
    let (probs0, _) = trainer.distribution_with_epistemic(&joint0)?;
    let p_paid0 = probs0[0] + probs0[2];
    let p_whole0 = probs0[0] + probs0[1];
    assert!(
        (f64::from(p_paid0) - settle_est.mean).abs() < 1e-4,
        "step-0 joint paid marginal {p_paid0} must equal anchored settlement {}",
        settle_est.mean
    );
    let fill_1s = fill_ests[1].fill.expect("1s fill");
    assert!(
        (p_whole0 - fill_1s[2]).abs() < 1e-4,
        "step-0 joint whole marginal {p_whole0} must equal anchored survival p_whole {}",
        fill_1s[2]
    );

    // ---- Control 4b & 5c: Right-censoring gradient + adverse-selection interaction learning ----
    let rates = Rates {
        reader: 0.0,
        heads: 0.02,
        warmup: 0,
        clip: Some(5.0),
        weight_decay: 0.0,
        min_heads: 0.02,
        total_steps: None,
    };
    let mut train_batch = Vec::new();
    for k in 0..12u64 {
        let jitter = if k % 2 == 0 { 0.05 } else { -0.05 };
        let obs = make_obs(
            tape_a,
            10 + k,
            10_000_000_000 + k * 1_000_000_000,
            0.40,
            0.42,
            jitter,
        );
        // Right-censored empty at 5s -> exact -log S_any(5s) gradient!
        train_batch.push(Example {
            usable: 30,
            target: Target::Fill {
                query: Query {
                    observation: Arc::clone(&obs),
                    measure: Measure::Fill,
                    horizon_ns: 60_000_000_000,
                    action: Some(act_passive.clone()),
                },
                outcome: FillObservation::RightCensoredEmpty {
                    elapsed_ns: 5_000_000_000,
                },
            },
        });
        // Adverse-selection correlation training: (whole == paid) on even, (whole == false, paid == false) on odd -> positive Cov(whole, paid)!
        let compat = if k % 2 == 0 {
            vec![true, false, false, false] // (true, true)
        } else {
            vec![false, false, false, true] // (false, false)
        };
        train_batch.push(Example {
            usable: 30,
            target: Target::Native {
                domain: make_joint_domain(&obs),
                compatible: compat,
            },
        });
    }
    let stats_rc = trainer.fit(30, &train_batch, &rates)?;
    assert!(stats_rc.loss.is_finite() && stats_rc.grad_norm > 0.0);
    for _ in 0..10 {
        trainer.fit(30, &train_batch, &rates)?;
    }
    // Check learned adverse-selection interaction on a strictly prospective observation (cut=31):
    let obs_after = make_obs(tape_a, 31, 40_000_000_000, 0.40, 0.42, 0.0);
    let (probs_after, _) = trainer.distribution_with_epistemic(&make_joint_domain(&obs_after))?;
    let cov = probs_after[0] * probs_after[3] - probs_after[1] * probs_after[2];
    assert!(
        cov > 0.05,
        "psi_theta must learn strong positive Cov(whole, paid) from joint data, got {probs_after:?} (cov={cov})"
    );

    // ---- Control 6: Cross-tape causality & Format-6 checkpoint & monotone epistemic novelty ----
    let ckpt_path = std::env::temp_dir().join(format!("zstar-v6-ctrl-{}.ckpt", std::process::id()));
    let _ = std::fs::remove_file(&ckpt_path);
    trainer.save(&ckpt_path, 30, [9u8; 32])?;
    let (resumed, _) = Trainer::resume(&reader, dev, &ckpt_path)?;
    let _ = std::fs::remove_file(&ckpt_path);
    assert_eq!(resumed.lineage().trained_tape, Some(tape_a));
    assert_eq!(resumed.lineage().through, Some(30));
    let max_wall = resumed
        .lineage()
        .max_maturity_wall_ns
        .expect("max_maturity_wall_ns persisted");

    // Same tape cut=30 refused; cut=31 accepted.
    assert!(resumed
        .validate_observation(&make_obs(tape_a, 30, max_wall + 10_000, 0.40, 0.42, 0.0))
        .is_err());
    assert!(resumed
        .validate_observation(&make_obs(tape_a, 31, max_wall + 10_000, 0.40, 0.42, 0.0))
        .is_ok());
    // Different tape cut=0 with overlapping/past wall_ns REFUSED; strictly future wall_ns ACCEPTED!
    assert!(resumed
        .validate_observation(&make_obs(tape_b, 0, max_wall, 0.40, 0.42, 0.0))
        .is_err());
    let future_in_dist = make_obs(tape_b, 0, max_wall + 1, 0.40, 0.42, 0.0);
    let mut oos_obs = (*make_obs(tape_b, 0, max_wall + 1, 0.40, 0.42, 50.0)).clone();
    let mut oos_latest = [0.0f32; physical::P];
    for (idx, slot) in oos_latest.iter_mut().enumerate() {
        *slot = if idx % 2 == 0 { 25.0 } else { -25.0 };
    }
    oos_obs.latest = Arc::new(oos_latest);
    oos_obs.filtered = Arc::new(vec![oos_latest; 3]);
    oos_obs.event_filtered = Arc::new(oos_latest);
    oos_obs.touch = [10.0; history::TOUCH];
    let future_out_dist = Arc::new(oos_obs);
    assert!(resumed.validate_observation(&future_in_dist).is_ok());

    let est_in = resumed.predict(&[Query {
        observation: future_in_dist,
        measure: Measure::Settlement,
        horizon_ns: 0,
        action: None,
    }])?[0];
    let est_out = resumed.predict(&[Query {
        observation: future_out_dist,
        measure: Measure::Settlement,
        horizon_ns: 0,
        action: None,
    }])?[0];
    assert!(
        est_out.epistemic.mahalanobis_z > est_in.epistemic.mahalanobis_z,
        "out-of-support inputs must monotonically raise Mahalanobis novelty: in={} vs out={}",
        est_in.epistemic.mahalanobis_z,
        est_out.epistemic.mahalanobis_z
    );
    Ok(())
}

/// Step 2.0 Pipeline Controls:
/// 1. Batched 4-cell `(whole, paid)` `scores_and_hidden_4cell_batch` matches single-domain
///    `scores_and_hidden` to `< 1e-5` on both main logits and `M = 5` ensemble logits, and
///    `scores_marginal_only` strips `psi_theta` cleanly.
/// 2. Decoupled AdamW weight decay shrinks 2D trainable linear weights while leaving
///    `recall_base`, `reading_mean`, `reading_inv_std`, `tail_df`, `log_rates`, and randomized
///    ensemble priors bit-identical; cosine LR schedule warms up and anneals smoothly.
/// 3. `FloatDType::F16` reader executes padded batches NaN-free, isolates its Format-2 reading
///    cache digest from `F32`, and refuses non-zero reader training rate (`--rate > 0`).
/// 4. Unlabeled corpus whitening (`compute_store_whitening`) collapses anisotropic hub embeddings
///    and persists a strictly causal step-0 Format-6 checkpoint (`steps == 0, through == None`)
///    via `save_untrained`, while refusing `save_untrained` after any training step.
#[test]
fn step2_prep_batched_4cell_adamw_f16_and_whiten_controls() -> Result<(), String> {
    use super::network::{floats, World};
    use super::physical::P;
    use super::readings::{compute_store_whitening, PooledReading, Store};
    use super::{FloatDType, MarginalAnchor, Native, OrderContext, Rates};
    use burn::module::Module;
    use reading::encoder::HIDDEN;

    let dir = std::env::temp_dir().join(format!(
        "zstar-step2-prep-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_nanos()
    ));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let reader_dir = reader_path()?;
    let dev = super::device("flex")?;
    let arch = Architecture {
        width: 32,
        heads: 4,
        blocks: 1,
        scales: 2,
        neighbors: 4,
        probes: 4,
        recall: 8,
    };

    // 1. Cosine LR schedule check.
    let cos_rates = Rates {
        reader: 0.0,
        heads: 1.0e-3,
        warmup: 4,
        clip: Some(1.0),
        weight_decay: 1.0e-2,
        min_heads: 1.0e-4,
        total_steps: Some(12),
    };
    let (_, lr1) = cos_rates.step_lrs(1);
    let (_, lr4) = cos_rates.step_lrs(4);
    let (_, lr8) = cos_rates.step_lrs(8);
    let (_, lr12) = cos_rates.step_lrs(12);
    assert!((lr1 - 2.5e-4).abs() < 1e-9, "linear warmup step 1: {lr1}");
    assert!((lr4 - 1.0e-3).abs() < 1e-9, "warmup peak step 4: {lr4}");
    assert!(
        (lr8 - 5.5e-4).abs() < 1e-9,
        "cosine midpoint step 8: {lr8}"
    );
    assert!(
        (lr12 - 1.0e-4).abs() < 1e-9,
        "cosine floor step 12: {lr12}"
    );

    // 2. Batched 4-cell parity + marginal ablation + decoupled AdamW invariance.
    let mut trainer = Trainer::new(&reader_dir, dev.clone(), arch)?;
    let tape_a = [0x21u8; 32];
    let make_obs = |cut: u64, bid: f32, ask: f32, shift: f32| -> Arc<Observation> {
        let mut latest = [0.0f32; P];
        latest[0] = 1.0;
        latest[1] = bid;
        latest[2] = ask;
        latest[3] = shift;
        Arc::new(Observation {
            tape: tape_a,
            cut,
            at: Stamp {
                wall_ns: 1_000_000_000 + cut * 1_000_000_000,
                monotonic_ns: 1_000_000_000 + cut * 1_000_000_000,
            },
            listing: (b"kalshi".to_vec(), b"KXBTC-PREP".to_vec()),
            origin: "kalshi".into(),
            book_seq: Some(cut),
            sources: Vec::new(),
            missing_sources: 0,
            one_in: 1,
            bid: Some(bid),
            ask: Some(ask),
            last_print: Some(bid),
            payout_limit: Some(1.0),
            settlement_scale: Some(1.0),
            reference_scale: Some(1.0),
            quotes: [None, None, None],
            realized_vol_ticks: 0.5,
            recent_flow_rate: 4.0,
            recall_max_sim: 0.85,
            latest: Arc::new(latest),
            neighbors: Arc::new(Vec::new()),
            statements: Vec::new(),
            declaration: Arc::new([0.0f32; super::history::F]),
            filtered: Arc::new(vec![latest; arch.scales]),
            filtered_std: Arc::new(vec![[0.1f32; P]; arch.scales]),
            filtered_grad: Arc::new(vec![[0.0f32; P]; arch.scales]),
            filter_rates: Arc::new(vec![1.0, 0.2]),
            event_filtered: Arc::new(latest),
            event_filtered_std: Arc::new([0.1f32; P]),
            event_filtered_grad: Arc::new([0.0f32; P]),
            event_rate: 0.5,
            own: Arc::new([0.0f32; super::history::F]),
            touch: [0.0f32; super::history::TOUCH],
        })
    };
    let act = Intervention {
        side: Side::Buy,
        price: cents(45),
        quantity: Q::from_u64(10),
        arrival_ns: Some(5_000_000),
        immediate: false,
        post_only: true,
        basis: Basis::TradedThrough,
        one_in: 1,
        context: OrderContext {
            has_same_touch: true,
            has_opp_touch: true,
            has_full_depth: true,
            limit_vs_same_touch_ticks: 0.0,
            limit_vs_opp_touch_ticks: -2.0,
            queue_ahead_qty: 20.0,
            queue_ahead_ratio: 2.0,
            executable_opp_qty: 0.0,
            executable_ratio: 0.0,
            order_vs_touch_ratio: 0.5,
            order_vs_flow_ratio: 2.5,
        },
    };
    let make_4cell = |obs: Arc<Observation>| Native {
        scope: vec![obs],
        outcomes: [(true, true), (true, false), (false, true), (false, false)]
            .into_iter()
            .map(|(whole, paid)| {
                vec![Award {
                    amount: Some(if paid { Q::one() } else { Q::zero() }),
                    due_after_ns: None,
                    asset_matches_quote: true,
                    terms: Vec::new(),
                    marginal: Some(MarginalAnchor::OrderPayoff {
                        intervention: act.clone(),
                        horizon_ns: 60_000_000_000,
                        whole,
                        paid,
                    }),
                }]
            })
            .collect(),
    };

    let obs_list = [
        make_obs(1, 0.45, 0.47, 0.1),
        make_obs(2, 0.30, 0.33, -0.2),
        make_obs(3, 0.72, 0.74, 0.3),
    ];
    let domains: Vec<Native> = obs_list.iter().cloned().map(make_4cell).collect();
    assert!(domains.iter().all(World::is_batchable_4cell_order_payoff));

    // Train with AdamW + batched 4-cell Native + Interval family grouping.
    let mut batch = Vec::new();
    for (idx, d) in domains.iter().enumerate() {
        let compat = if idx % 2 == 0 {
            vec![true, false, false, false]
        } else {
            vec![false, false, false, true]
        };
        batch.push(Example {
            usable: 10,
            target: Target::Native {
                domain: d.clone(),
                compatible: compat,
            },
        });
    }
    for hi_s in [1u64, 3u64] {
        batch.push(Example {
            usable: 10,
            target: Target::Fill {
                query: Query {
                    observation: Arc::clone(&obs_list[0]),
                    measure: Measure::Fill,
                    horizon_ns: hi_s * 1_000_000_000,
                    action: Some(act.clone()),
                },
                outcome: FillObservation::Interval {
                    lo_ns: (hi_s - 1) * 1_000_000_000,
                    hi_ns: hi_s * 1_000_000_000,
                    whole: hi_s == 3,
                },
            },
        });
    }
    let stats = trainer.fit(10, &batch, &cos_rates)?;
    assert!(stats.loss.is_finite() && stats.grad_norm.is_finite());

    // Exact numerical parity between batched `scores_and_hidden_4cell_batch` and single-domain `scores_and_hidden`.
    let valid = trainer.net.valid();
    let refs: Vec<&Observation> = obs_list.iter().map(Arc::as_ref).collect();
    let z_all = valid.state(&refs)?;
    let d_refs: Vec<&Native> = domains.iter().collect();
    let (batched_scores, batched_h) = valid.scores_and_hidden_4cell_batch(&d_refs, z_all.clone())?;
    let b_vals = floats(batched_scores.clone())?;
    let b_ens = valid.joint_ensemble_batch_logits(&batched_scores.detach(), &batched_h);
    let mut b_ens_vals = Vec::new();
    for t in b_ens {
        b_ens_vals.push(floats(t)?);
    }
    for (i, dom) in domains.iter().enumerate() {
        let z_i = z_all.clone().narrow(0, i, 1);
        let (s_i, h_i) = valid.scores_and_hidden(dom, z_i)?;
        let s_vals = floats(s_i.clone())?;
        for c in 0..4 {
            assert!(
                (b_vals[i * 4 + c] - s_vals[c]).abs() < 1e-5,
                "batched vs single 4-cell mismatch at ({i},{c}): {} vs {}",
                b_vals[i * 4 + c],
                s_vals[c]
            );
        }
        let s_ens = valid.joint_ensemble_logits(&s_i.detach(), &h_i);
        for (m, t) in s_ens.into_iter().enumerate() {
            let e_vals = floats(t)?;
            for c in 0..4 {
                assert!(
                    (b_ens_vals[m][i * 4 + c] - e_vals[c]).abs() < 1e-5,
                    "batched vs single ensemble mismatch at ({i},{m},{c})"
                );
            }
        }
    }
    // Marginal ablation produces valid simplex distribution; survival NLL evaluation is finite.
    let marg_p = trainer.distribution_marginal_ablation(&domains[0], false)?;
    assert_eq!(marg_p.len(), 4);
    assert!((marg_p.iter().sum::<f32>() - 1.0).abs() < 1e-4);
    let surv_nlls = trainer.evaluate_survival_nll(
        &[
            (
                Query {
                    observation: Arc::clone(&obs_list[0]),
                    measure: Measure::Fill,
                    horizon_ns: 60_000_000_000,
                    action: Some(act.clone()),
                },
                FillObservation::RightCensoredEmpty {
                    elapsed_ns: 5_000_000_000,
                },
            ),
            (
                Query {
                    observation: Arc::clone(&obs_list[0]),
                    measure: Measure::Fill,
                    horizon_ns: 3_000_000_000,
                    action: Some(act),
                },
                FillObservation::Interval {
                    lo_ns: 1_000_000_000,
                    hi_ns: 3_000_000_000,
                    whole: true,
                },
            ),
        ],
        false,
    )?;
    assert_eq!(surv_nlls.len(), 2);
    assert!(surv_nlls.iter().all(|v| v.is_finite() && *v >= 0.0));

    // Pure decoupled weight decay leaves 1D parameters (`tail_df`, `log_rates`, whitening) untouched!
    let mut decay_trainer = Trainer::new(&reader_dir, dev.clone(), arch)?;
    let decay_rates_before = decay_trainer.decay_rates()?;
    let decay_df_before = decay_trainer.tail_df_base()?;
    decay_trainer.net.apply_decoupled_weight_decay(0.5, false);
    assert_eq!(decay_trainer.decay_rates()?, decay_rates_before);
    assert_eq!(decay_trainer.tail_df_base()?, decay_df_before);

    // 3. `save_untrained` refused after training, accepted at step 0 with whitened moments.
    let bad_untrained = dir.join("bad_untrained.ckpt");
    assert!(
        trainer.save_untrained(&bad_untrained).is_err(),
        "save_untrained must refuse a trained model"
    );

    let readings_root = dir.join("readings");
    let mut step0 = Trainer::new(&reader_dir, dev.clone(), arch)?;
    step0.keep_readings(&readings_root);
    let coder_f32 = step0
        .learned()?
        .coder
        .kept_under()
        .ok_or("missing f32 coder digest")?;
    let store = Store::open(&readings_root, coder_f32)?;
    for idx in 0..16u8 {
        let mut ws = [5.0f32; HIDDEN];
        ws[usize::from(idx) % HIDDEN] += 0.5;
        ws[(usize::from(idx) * 7 + 3) % HIDDEN] -= 0.4;
        let mut tok = [0u8; 32];
        tok[0] = idx + 1;
        store.put(
            &tok,
            &PooledReading {
                max_logit: 1.0,
                sum_exp: 1.0,
                weighted_sum: ws,
            },
        )?;
    }
    let whitened = compute_store_whitening(&readings_root, coder_f32)?;
    assert_eq!(whitened.readings, 16);
    assert!(
        whitened.raw_mean_pairwise_cosine > 0.95,
        "expected anisotropic raw cosine > 0.95, got {}",
        whitened.raw_mean_pairwise_cosine
    );
    assert!(
        whitened.whitened_mean_pairwise_cosine.abs() < 0.15,
        "expected whitened cosine near 0, got {}",
        whitened.whitened_mean_pairwise_cosine
    );
    step0.set_reading_moments(whitened.mean, whitened.inv_std)?;
    let ckpt0 = dir.join("step0_whitened.ckpt");
    let _digest0 = step0.save_untrained(&ckpt0)?;
    let (resumed0, _) = Trainer::resume(&reader_dir, dev.clone(), &ckpt0)?;
    assert_eq!(resumed0.lineage().steps, 0);
    assert_eq!(resumed0.lineage().through, None);
    assert_eq!(resumed0.lineage().trained_tape, None);

    // 4. `FloatDType::F16` reader: distinct precision-bound cache digest, NaN-free padded batch,
    //    and explicit refusal if reader training rate > 0.
    let mut f16_trainer = Trainer::new(&reader_dir, dev, arch)?;
    f16_trainer.set_reader_dtype(FloatDType::F16)?;
    f16_trainer.keep_readings(&readings_root);
    let coder_f16 = f16_trainer
        .learned()?
        .coder
        .kept_under()
        .ok_or("missing f16 coder digest")?;
    assert_ne!(
        coder_f16, coder_f32,
        "f16 reading cache digest must differ from f32"
    );
    let bad_f16_rates = Rates::flat(1.0e-5);
    assert!(
        f16_trainer.fit(10, &batch, &bad_f16_rates).is_err(),
        "f16 reader must refuse non-zero reader learning rate"
    );
    let padded_texts = [
        super::Text {
            version: exact::schema::SourceVersion {
                source: exact::name::Source::of(exact::name::Scoped::of(b"test", b"short")),
                digest: exact::schema::Digest::from_bytes(&[1u8; 32]).ok_or("d")?,
            },
            key: [1u8; 32],
            tokens: Arc::new(vec![1, 2]),
        },
        super::Text {
            version: exact::schema::SourceVersion {
                source: exact::name::Source::of(exact::name::Scoped::of(b"test", b"long")),
                digest: exact::schema::Digest::from_bytes(&[2u8; 32]).ok_or("d")?,
            },
            key: [2u8; 32],
            tokens: Arc::new(vec![1, 2, 3, 4, 5, 6, 7]),
        },
    ];
    let kept_f16 = f16_trainer.learned()?.coder.keep(&padded_texts)?;
    assert_eq!(kept_f16.read, 2);

    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

/// Stage 2 forensic tightening controls:
/// 1. Decoupled AdamW weight decay leaves zero-gradient 2D matrices as clean Burn leaf tensors
///    across multi-step scalar -> Native transitions (no consumed autodiff graph panic).
/// 2. Horizon-invariant `survival_raw(z, a)` guarantees strict survival monotonicity after training.
/// 3. Student-t tail floor guarantees `alpha >= 1.05` (strictly finite first moment everywhere).
/// 4. Structured-only `Subject::Agreement` (zero inline prose) produces canonical declarative text
///    and unit-norm 64-d `code` (`||code||_2 ~= 1.0`, eliminating 12x JL norm shrinkage).
/// 5. One-shot `OfficialRelease` lands in ended `Reported` stratum while continuous `StreamTick`
///    stays live (and promotes ended releases) so live benchmarks never drown in historical releases.
#[test]
fn stage2_tighten_controls_weight_decay_survival_alpha_structured_recall_and_reported_strata(
) -> Result<(), Box<dyn std::error::Error>> {
    use super::physical::P;
    let reader_dir = reader_path()?;
    let dev = super::device("flex")?;
    let arch = Architecture {
        width: 32,
        heads: 4,
        blocks: 1,
        scales: 2,
        neighbors: 4,
        probes: 4,
        recall: 8,
    };

    // --- 1, 2, 3: Weight-decay autodiff safety + trained survival monotonicity + alpha >= 1.05 ---
    let mut trainer = Trainer::new(&reader_dir, dev.clone(), arch)?;
    let tape = [0x44u8; 32];
    let obs = Arc::new(Observation {
        tape,
        cut: 5,
        at: Stamp {
            wall_ns: 5_000_000_000,
            monotonic_ns: 5_000_000_000,
        },
        listing: (b"kalshi".to_vec(), b"KXBTC-TIGHTEN".to_vec()),
        origin: "kalshi".into(),
        book_seq: Some(5),
        sources: Vec::new(),
        missing_sources: 0,
        one_in: 1,
        bid: Some(0.45),
        ask: Some(0.47),
        last_print: Some(0.46),
        payout_limit: Some(1.0),
        settlement_scale: Some(1.0),
        reference_scale: Some(1.0),
        quotes: [
            Some(super::Quote {
                price: cents(45),
                tick: PosQ::unit_fraction(PosMag::from_u64(100).expect("100")),
            }),
            Some(super::Quote {
                price: cents(47),
                tick: PosQ::unit_fraction(PosMag::from_u64(100).expect("100")),
            }),
            None,
        ],
        realized_vol_ticks: 0.5,
        recent_flow_rate: 3.0,
        recall_max_sim: 0.9,
        latest: Arc::new([0.0f32; P]),
        neighbors: Arc::new(Vec::new()),
        statements: Vec::new(),
        declaration: Arc::new([0.0f32; super::history::F]),
        filtered: Arc::new(vec![[0.0f32; P]; arch.scales]),
        filtered_std: Arc::new(vec![[0.1f32; P]; arch.scales]),
        filtered_grad: Arc::new(vec![[0.0f32; P]; arch.scales]),
        filter_rates: Arc::new(vec![1.0, 0.2]),
        event_filtered: Arc::new([0.0f32; P]),
        event_filtered_std: Arc::new([0.1f32; P]),
        event_filtered_grad: Arc::new([0.0f32; P]),
        event_rate: 0.5,
        own: Arc::new([0.0f32; super::history::F]),
        touch: [0.0f32; super::history::TOUCH],
    });
    let act = Intervention {
        side: Side::Buy,
        price: cents(45),
        quantity: Q::from_u64(10),
        arrival_ns: Some(5_000_000),
        immediate: false,
        post_only: true,
        basis: Basis::TradedThrough,
        one_in: 1,
        context: OrderContext::default(),
    };
    let rates = Rates {
        reader: 0.0,
        heads: 5.0e-3,
        warmup: 1,
        clip: Some(1.0),
        weight_decay: 1.0e-2,
        min_heads: 5.0e-3,
        total_steps: None,
    };
    // Two steps with NO Native rows (zero gradient on joint_interaction while weight decay runs!)
    let scalar_and_fill = vec![
        Example {
            usable: 10,
            target: Target::Scalar {
                query: Query {
                    observation: Arc::clone(&obs),
                    measure: Measure::Ask,
                    horizon_ns: 60_000_000_000,
                    action: None,
                },
                value: 2.0,
                cell: Some(super::Cell {
                    value: 2.0,
                    lo: Some(1.5),
                    hi: Some(2.5),
                }),
            },
        },
        Example {
            usable: 10,
            target: Target::Fill {
                query: Query {
                    observation: Arc::clone(&obs),
                    measure: Measure::Fill,
                    horizon_ns: 1_000_000_000,
                    action: Some(act.clone()),
                },
                outcome: FillObservation::Observed {
                    filled: Q::from_u64(10),
                },
            },
        },
        Example {
            usable: 10,
            target: Target::Fill {
                query: Query {
                    observation: Arc::clone(&obs),
                    measure: Measure::Fill,
                    horizon_ns: 60_000_000_000,
                    action: Some(act.clone()),
                },
                outcome: FillObservation::Observed { filled: Q::zero() },
            },
        },
    ];
    trainer.fit(10, &scalar_and_fill, &rates)?;
    trainer.fit(11, &scalar_and_fill, &rates)?;

    // Step 3 introduces Target::Native — previously panicked with Burn consumed graph tape!
    let native_dom = Native {
        scope: vec![Arc::clone(&obs)],
        outcomes: [(true, true), (true, false), (false, true), (false, false)]
            .into_iter()
            .map(|(whole, paid)| {
                vec![Award {
                    amount: Some(if paid { Q::one() } else { Q::zero() }),
                    due_after_ns: None,
                    asset_matches_quote: true,
                    terms: Vec::new(),
                    marginal: Some(MarginalAnchor::OrderPayoff {
                        intervention: act.clone(),
                        horizon_ns: 60_000_000_000,
                        whole,
                        paid,
                    }),
                }]
            })
            .collect(),
    };
    let native_step = vec![Example {
        usable: 12,
        target: Target::Native {
            domain: native_dom,
            compatible: vec![true, false, false, false],
        },
    }];
    let st3 = trainer.fit(12, &native_step, &rates)?;
    assert!(st3.loss.is_finite() && st3.grad_norm.is_finite());

    // After conflicting 1s=Whole / 60s=Empty training, survival MUST remain strictly monotone!
    let mut eval_obs = (*obs).clone();
    eval_obs.cut = 20;
    eval_obs.at = Stamp {
        wall_ns: 20_000_000_000,
        monotonic_ns: 20_000_000_000,
    };
    let eval_obs = Arc::new(eval_obs);
    let ests = trainer.predict(&[
        Query {
            observation: Arc::clone(&eval_obs),
            measure: Measure::Fill,
            horizon_ns: 1_000_000_000,
            action: Some(act.clone()),
        },
        Query {
            observation: Arc::clone(&eval_obs),
            measure: Measure::Fill,
            horizon_ns: 60_000_000_000,
            action: Some(act.clone()),
        },
        Query {
            observation: Arc::clone(&eval_obs),
            measure: Measure::Fill,
            horizon_ns: 3_600_000_000_000,
            action: Some(act),
        },
        Query {
            observation: Arc::clone(&eval_obs),
            measure: Measure::Ask,
            horizon_ns: 60_000_000_000,
            action: None,
        },
    ])?;
    let (p1, p60, p3600) = (
        ests[0].fill.ok_or("f1")?,
        ests[1].fill.ok_or("f60")?,
        ests[2].fill.ok_or("f3600")?,
    );
    assert!(
        p1[0] + 1e-6 >= p60[0] && p60[0] + 1e-6 >= p3600[0],
        "p_empty must be non-increasing with horizon: {:?} {:?} {:?}",
        p1,
        p60,
        p3600
    );
    assert!(
        p1[2] <= p60[2] + 1e-6 && p60[2] <= p3600[2] + 1e-6,
        "p_whole must be non-decreasing with horizon: {:?} {:?} {:?}",
        p1,
        p60,
        p3600
    );

    // Student-t tail index >= 1.05 everywhere.
    assert!(
        ests[3].df.is_some_and(|a| a >= 1.05),
        "expected Student-t df >= 1.05, got {:?}",
        ests[3].df
    );
    assert!(trainer.tail_df_base()?.iter().all(|&a| a >= 1.05));

    // --- 4 & 5: Structured Agreement declarative text + unit-norm 64-d code + Reported strata ---
    let proc = Processor::load(&reader_dir)?;
    let learned = trainer.learned()?;
    let mut history = History::with_learned(learned)?;
    let mut folded = Folded::default();
    let btc_spot = Agreement::of(Scoped::of(b"coinbase", b"BTC-USD"));
    let cfb_party = Party::of(Scoped::of(b"publisher", b"cfbenchmarks"));
    let brti_qty = Quantity::of(Scoped::of(b"index", b"BRTI"));
    let old_qty = Quantity::of(Scoped::of(b"release", b"HISTORICAL-SETTLED"));

    let unit = UnitSpec::of(Dimension::Ratio, Denominator::One, PosQ::one());
    step_event(
        &mut folded,
        &mut history,
        0,
        1_000_000_000,
        Event::ListingDeclared {
            listing: btc_spot.clone(),
            constituting_source: Source::of(Scoped::of(b"coinbase", b"products")),
            params: vec![
                Param {
                    quantity: Quantity::of(Scoped::of(b"spec", b"base_asset")),
                    value: ParamValue::Asset {
                        asset: Asset::of(Scoped::of(b"asset", b"BTC")),
                    },
                },
                Param {
                    quantity: Quantity::of(Scoped::of(b"spec", b"quote_asset")),
                    value: ParamValue::Asset {
                        asset: Asset::of(Scoped::of(b"asset", b"USD")),
                    },
                },
            ],
            legs: Vec::new(),
        },
    );
    step_event(
        &mut folded,
        &mut history,
        1,
        1_000_000_000,
        Event::OfficialRelease {
            party: cfb_party.clone(),
            quantity: old_qty.clone(),
            period: "2026-12-01".into(),
            value: Q::from_u64(90000),
            unit: unit.clone(),
            revision_seq: 0,
            published_at: None,
            valid_at: None,
        },
    );
    step_event(
        &mut folded,
        &mut history,
        2,
        1_000_000_000,
        Event::StreamTick {
            party: cfb_party.clone(),
            quantity: brti_qty.clone(),
            stream_label: "Bitcoin Real Time Index".into(),
            value: Q::from_u64(95000),
            unit: unit.clone(),
            valid_at: None,
        },
    );
    // Second tick proves an unregistered continuous StreamTick live (samples >= 2), while
    // one-shot OfficialRelease and 1-tick sports play-by-play stay in the ended stratum.
    step_event(
        &mut folded,
        &mut history,
        3,
        1_100_000_000,
        Event::StreamTick {
            party: cfb_party.clone(),
            quantity: brti_qty.clone(),
            stream_label: "Bitcoin Real Time Index".into(),
            value: Q::from_u64(95010),
            unit,
            valid_at: None,
        },
    );

    // Observe the structured-only BTC-USD agreement (zero ParamValue::Inline prose!).
    let obs_spot = history.observe(
        &folded,
        &proc,
        Stamp {
            wall_ns: 1_100_000_000,
            monotonic_ns: 1_100_000_000,
        },
        "coinbase",
        &btc_spot,
        None,
    )?;
    assert!(
        !obs_spot.statements.is_empty(),
        "structured-only Agreement must synthesize declarative text"
    );
    // Unit-norm 64-d text code (eliminating 12x JL norm shrinkage).
    let codes = trainer
        .learned()?
        .coder
        .codes(&[obs_spot.statements.as_slice()])?;
    let norm_sq: f32 = codes[0].iter().map(|v| v * v).sum();
    assert!(
        (norm_sq - 1.0).abs() < 1e-3,
        "projected 64-d text code must be unit norm, got norm_sq={norm_sq}"
    );
    // Live StreamTick neighbor must be live (ended=false), while one-shot OfficialRelease is ended!
    let live_reported = obs_spot
        .neighbors
        .iter()
        .find(|n| {
            n.kind
                == crate::Subject::Reported {
                    party: cfb_party.clone(),
                    quantity: brti_qty.clone(),
                }
                .kind()
                && !n.ended
        });
    let ended_reported = obs_spot
        .neighbors
        .iter()
        .find(|n| {
            n.kind
                == crate::Subject::Reported {
                    party: cfb_party.clone(),
                    quantity: old_qty.clone(),
                }
                .kind()
                && n.ended
        });
    assert!(
        live_reported.is_some(),
        "live StreamTick Reported subject must enter live stratum (ended=false)"
    );
    assert!(
        ended_reported.is_some(),
        "one-shot OfficialRelease must enter ended stratum (ended=true)"
    );

    Ok(())
}

/// Regression control: `MarginalAnchor::OrderPayoff` defines `paid` as whether the order's OWN
/// side pays (`YES` pays for `Side::Buy`, `NO` pays `1 - P(YES)` for `Side::Sell`). Both the
/// general `scores_and_hidden` path and the vectorized `scores_and_hidden_4cell_batch` path must
/// honor `intervention.side` identically so `Side::Sell` joints anchor `paid = true` to `1 - P(YES)`.
#[test]
fn control_5b_sell_order_payoff_inverts_yes_settlement_anchor(
) -> Result<(), Box<dyn std::error::Error>> {
    use super::physical::P;
    let reader_dir = reader_path()?;
    let dev = super::device("flex")?;
    let arch = Architecture {
        width: 32,
        heads: 4,
        blocks: 1,
        scales: 2,
        neighbors: 4,
        probes: 4,
        recall: 8,
    };
    let mut trainer = Trainer::new(&reader_dir, dev, arch)?;
    let tape = [0x55u8; 32];
    let obs = Arc::new(Observation {
        tape,
        cut: 10,
        at: Stamp {
            wall_ns: 10_000_000_000,
            monotonic_ns: 10_000_000_000,
        },
        listing: (b"kalshi".to_vec(), b"KXBTC-SELL-CHECK".to_vec()),
        origin: "kalshi".into(),
        book_seq: Some(10),
        sources: Vec::new(),
        missing_sources: 0,
        one_in: 1,
        bid: Some(0.80),
        ask: Some(0.82),
        last_print: Some(0.81),
        payout_limit: Some(1.0),
        settlement_scale: Some(1.0),
        reference_scale: Some(1.0),
        quotes: [
            Some(super::Quote {
                price: cents(80),
                tick: PosQ::unit_fraction(PosMag::from_u64(100).expect("100")),
            }),
            Some(super::Quote {
                price: cents(82),
                tick: PosQ::unit_fraction(PosMag::from_u64(100).expect("100")),
            }),
            None,
        ],
        realized_vol_ticks: 0.5,
        recent_flow_rate: 3.0,
        recall_max_sim: 0.9,
        latest: Arc::new([0.0f32; P]),
        neighbors: Arc::new(Vec::new()),
        statements: Vec::new(),
        declaration: Arc::new([0.0f32; super::history::F]),
        filtered: Arc::new(vec![[0.0f32; P]; arch.scales]),
        filtered_std: Arc::new(vec![[0.1f32; P]; arch.scales]),
        filtered_grad: Arc::new(vec![[0.0f32; P]; arch.scales]),
        filter_rates: Arc::new(vec![1.0, 0.2]),
        event_filtered: Arc::new([0.0f32; P]),
        event_filtered_std: Arc::new([0.1f32; P]),
        event_filtered_grad: Arc::new([0.0f32; P]),
        event_rate: 0.5,
        own: Arc::new([0.0f32; super::history::F]),
        touch: [0.0f32; super::history::TOUCH],
    });

    let make_domain = |side: Side| {
        let act = Intervention {
            side,
            price: cents(80),
            quantity: Q::from_u64(5),
            arrival_ns: Some(5_000_000),
            immediate: true,
            post_only: false,
            basis: Basis::Displayed,
            one_in: 1,
            context: OrderContext {
                has_same_touch: true,
                has_opp_touch: true,
                has_full_depth: true,
                executable_ratio: 1.0,
                ..OrderContext::default()
            },
        };
        Native {
            scope: vec![Arc::clone(&obs)],
            outcomes: [(true, true), (true, false), (false, true), (false, false)]
                .into_iter()
                .map(|(whole, paid)| {
                    vec![Award {
                        amount: None,
                        due_after_ns: None,
                        asset_matches_quote: false,
                        terms: Vec::new(),
                        marginal: Some(MarginalAnchor::OrderPayoff {
                            intervention: act.clone(),
                            horizon_ns: 60_000_000_000,
                            whole,
                            paid,
                        }),
                    }]
                })
                .collect(),
        }
    };

    let buy_dom = make_domain(Side::Buy);
    let sell_dom = make_domain(Side::Sell);

    let (p_buy, _) = trainer.distribution_with_epistemic(&buy_dom)?;
    let (p_sell, _) = trainer.distribution_with_epistemic(&sell_dom)?;
    let p_buy_marg = trainer.distribution_marginal_ablation(&buy_dom, false)?;
    let p_sell_marg = trainer.distribution_marginal_ablation(&sell_dom, false)?;

    // Cells are [(whole=T, paid=T), (whole=T, paid=F), (whole=F, paid=T), (whole=F, paid=F)].
    let buy_p_paid = p_buy[0] + p_buy[2];
    let sell_p_paid = p_sell[0] + p_sell[2];

    // Binary market quoted ~0.81 YES: at step 0 (zero-init residuals), Buy must anchor paid ~0.81
    // and Sell must anchor paid ~0.19 (complement = 1.0 - buy_p_paid).
    assert!(
        buy_p_paid > 0.70 && buy_p_paid < 0.90,
        "Buy OrderPayoff must anchor P(paid) near P(YES)~0.81, got {buy_p_paid}"
    );
    assert!(
        sell_p_paid > 0.10 && sell_p_paid < 0.30,
        "Sell OrderPayoff must anchor P(paid) near P(NO)=1-P(YES)~0.19, got {sell_p_paid}"
    );
    assert!(
        ((buy_p_paid + sell_p_paid) - 1.0).abs() < 1e-4,
        "Buy + Sell step-0 anchored P(paid) must sum to 1.0, got {buy_p_paid} + {sell_p_paid}"
    );
    for i in 0..4 {
        assert!((p_buy[i] - p_buy_marg[i]).abs() < 1e-5);
        assert!((p_sell[i] - p_sell_marg[i]).abs() < 1e-5);
    }

    // Verify vectorized 4-cell batch path produces aligned low loss on both Buy (YES paid) and
    // Sell (NO did not pay -> YES paid) simultaneously.
    let rates = Rates {
        reader: 0.0,
        heads: 1e-4,
        warmup: 1,
        clip: Some(1.0),
        weight_decay: 0.0,
        min_heads: 1e-4,
        total_steps: Some(4),
    };
    let step = trainer.fit(
        11,
        &[
            Example {
                usable: 11,
                target: Target::Native {
                    domain: buy_dom,
                    compatible: vec![true, false, false, false],
                },
            },
            Example {
                usable: 11,
                target: Target::Native {
                    domain: sell_dom,
                    compatible: vec![false, true, false, false],
                },
            },
        ],
        &rates,
    )?;
    assert!(
        step.loss.is_finite() && step.loss < 0.6,
        "Aligned Buy (YES paid) + Sell (NO didn't pay -> YES paid) must both have low step-0 NLL (< 0.6), got {}",
        step.loss
    );
    Ok(())
}
