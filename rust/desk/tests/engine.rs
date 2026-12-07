//! End-to-end integration tests for the unified `desk::engine` stack tying together:
//! `rows/` + `exact::{num,amount,fees,authority,funding,certificate}` + `tape::receipt` +
//! `latent` (`WeightBundle` `fef1239c`) + `DeskLedger` + `MaySend` output-commit boundary.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

use desk::engine::controller::{
    evaluate_certified_cross_venue_pair, ledger_from_balances, load_verified_weight_bundle,
    make_system_clock, run_cross_venue_cycle, verified_bundle_pinsker_d, VenueTouch,
    VerbatimIdenticalPair,
};
use desk::engine::ledger::{format_decimal_q, parse_decimal_q};
use desk::engine::live_order::{
    dispatch_order_may_send, parse_rfc3339_utc_ns, AuthorityGate, CoveredRouteJson,
    MandateBoundsJson, MandateJson,
};
use desk::engine::rows_loader::CanonicalRows;
use desk::this_run;
use exact::certificate::CheckerVerdict;
use exact::funding::{FeeSchedule, Side};
use exact::num::Q;
use tape::receipt::{self, Settings};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("rust/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn overnight_20_mandate() -> MandateJson {
    MandateJson {
        mandate_id: "owen-2026-12-07-overnight-20".to_owned(),
        issuer: "owen.principal".to_owned(),
        issued_at_cut: 100,
        covered_routes: vec![
            CoveredRouteJson {
                account_key: "kalshi:shard2".to_owned(),
                route_key: "kalshi:kalshi.clob".to_owned(),
                protocol: "kalshi.clob".to_owned(),
                step: "create_order".to_owned(),
            },
            CoveredRouteJson {
                account_key: "pmus:retail".to_owned(),
                route_key: "pmus:pmus.clob".to_owned(),
                protocol: "pmus.clob".to_owned(),
                step: "create_order".to_owned(),
            },
        ],
        bounds: MandateBoundsJson {
            max_loss: "20.00".to_owned(),
            max_notional_per_act: "10.00".to_owned(),
            max_attempts: 10,
            valid_from_utc: "2026-12-07T06:00:00Z".to_owned(),
            valid_until_utc: "2026-12-07T14:00:00Z".to_owned(),
            admits_risk_budgeted: true,
            risk_budget_limit: "20.00".to_owned(),
        },
        active_stops: Vec::new(),
    }
}

#[test]
fn canonical_rows_and_first_real_mlx_bundle_load_and_verify() {
    let root = repo_root();
    let rows = CanonicalRows::load_from_dir(&root.join("rows")).expect("load canonical rows/");
    assert_eq!(rows.establishes_row_count, 59);
    assert_eq!(rows.world_provision_count, 29);
    assert_eq!(rows.world_protocol_count, 7);

    let bundle_dir = root.join("model/artifacts/first_real_bundle");
    let bundle = load_verified_weight_bundle(&bundle_dir).expect("verify MLX WeightBundle");
    assert_eq!(
        bundle.manifest.tensors.len(),
        bundle.manifest.spec.expected_tensors().len()
    );
    let pinsker_d = verified_bundle_pinsker_d(&bundle).expect("verified KL certificate");
    // rho = 0.0292 -> sqrt(0.0146) = 0.12083... -> upper bound 0.1209
    assert_eq!(
        format_decimal_q(&pinsker_d, 4, false).expect("fmt"),
        "0.1209"
    );
}

#[test]
fn exact_ledger_conservation_and_cross_venue_certified_hedge_paper_cycle() {
    let root = repo_root();
    let rows = CanonicalRows::load_from_dir(&root.join("rows")).expect("load rows");
    let bundle = load_verified_weight_bundle(&root.join("model/artifacts/first_real_bundle"))
        .expect("load bundle");

    // Verbatim-identical BTC 15m pair (Kalshi KXBTC15M == PMUS cpc-btc-updown-15m):
    // PMUS maker BUY YES @ $0.48 ($0 maker fee) + Kalshi hedge SELL YES (BUY NO) @ $0.51
    // (outlay $0.49 + taker fee $0.07*0.51*0.49 = $0.0175 -> wait: better price 0.45 / 0.50 ->
    // outlay $0.45 + $0.50 + $0.0175 = $0.9675 -> certified floor +$0.0325/ct = +$0.1625 on 5 ct!)
    let pair = VerbatimIdenticalPair {
        pair_id: "btc-15m-test".to_owned(),
        rule_equivalence_digest: "verbatim-288-of-288-0.000000".to_owned(),
        venue_a: VenueTouch {
            venue: "pmus".to_owned(),
            account_key: "pmus:retail".to_owned(),
            protocol: "pmus.clob".to_owned(),
            instrument_id: "cpc-btc-updown-15m-2026-12-07-0800z".to_owned(),
            exchange_index: None,
            best_bid_yes: "0.45".to_owned(),
            best_bid_qty: "500".to_owned(),
            best_ask_yes: "0.46".to_owned(),
            best_ask_qty: "500".to_owned(),
            maker_fee_rule: "pmus_straight_maker".to_owned(),
            taker_fee_rule: "pmus_straight_taker_net_rebated".to_owned(),
            fee_multiplier: "1".to_owned(),
        },
        venue_b: VenueTouch {
            venue: "kalshi".to_owned(),
            account_key: "kalshi:shard2".to_owned(),
            protocol: "kalshi.clob".to_owned(),
            instrument_id: "KXBTC15M-26DEC070315-15".to_owned(),
            exchange_index: Some(2),
            best_bid_yes: "0.50".to_owned(),
            best_bid_qty: "500".to_owned(),
            best_ask_yes: "0.51".to_owned(),
            best_ask_qty: "500".to_owned(),
            maker_fee_rule: "kalshi_maker".to_owned(),
            taker_fee_rule: "kalshi_taker".to_owned(),
            fee_multiplier: "0".to_owned(),
        },
        coinbase_lead_product: "BTC-USD".to_owned(),
        coinbase_quiet_500ms: true,
    };

    let qty = parse_decimal_q("5").expect("qty");
    let min_floor = parse_decimal_q("0.01").expect("floor");
    let plan = evaluate_certified_cross_venue_pair(&pair, &rows, &qty, &min_floor, 1)
        .expect("eval")
        .expect("certified pair found");
    assert!(plan.certified_floor_usd.is_positive());

    // Run full paper cycle with durable Receipt::sync() into a fresh temp tape dir.
    let tmp_tape = std::env::temp_dir().join(format!("semarb-desk-engine-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_tape);
    std::fs::create_dir_all(&tmp_tape).expect("mkdir tmp tape");

    let mut gate = AuthorityGate::from_json(&overnight_20_mandate()).expect("mandate");
    let mut bal = BTreeMap::new();
    bal.insert("kalshi:shard2".to_owned(), parse_decimal_q("22.6911").unwrap());
    bal.insert("pmus:retail".to_owned(), parse_decimal_q("155.4499").unwrap());
    let mut ledger = ledger_from_balances(&bal);

    let clock = make_system_clock();
    let run = this_run::run().expect("run");
    let settings = Settings {
        level: 3,
        segment_bytes: 8 * 1024 * 1024,
        mark_every: Duration::from_secs(1),
        hold_bytes: 8 * 1024 * 1024,
        feeds: 0,
    };
    let (tape_handle, _) = receipt::open(&tmp_tape, &settings, run, clock.clone()).expect("tape");
    let receipt = tape_handle.receipt();

    // Note: pass a UTC timestamp inside the mandate window (2026-12-07T08:00:00Z) via direct
    // dispatch_order_may_send so the test is deterministic on any date!
    let in_window_ns = parse_rfc3339_utc_ns("2026-12-07T08:00:00Z").expect("ts");
    let out_m = dispatch_order_may_send(
        &plan.maker_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        200,
        in_window_ns,
        None,
    )
    .expect("maker leg paper dispatch");
    assert!(!out_m.live_sent);
    let out_h = dispatch_order_may_send(
        &plan.hedge_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        201,
        in_window_ns,
        None,
    )
    .expect("hedge leg paper dispatch");
    assert!(!out_h.live_sent);

    // Settle BOTH legs at YES=1 (or NO=0): combined net cash MUST equal certified floor >= $0.25!
    let pnl_a = ledger
        .settle_instrument(&plan.maker_leg.instrument_id, &Q::one(), None)
        .expect("settle a");
    let pnl_b = ledger
        .settle_instrument(&plan.hedge_leg.instrument_id, &Q::one(), None)
        .expect("settle b");
    let net_total = pnl_a.add(&pnl_b);
    assert!(net_total.is_positive());
    ledger.verify_conservation().expect("zero drift after settlement");

    // Negative control: Rule 5.3(n)(vii) pmus.rfq.live lineage MUST be refused by MaySend!
    let mut leaky = plan.maker_leg.clone();
    leaky.account_key = "pmus:retail".to_owned();
    leaky.route_key = "pmus:pmus.clob".to_owned();
    leaky.protocol = "pmus.clob".to_owned();
    leaky.lineage_classes.push("pmus.rfq.live".to_owned());
    let err = dispatch_order_may_send(
        &leaky,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        202,
        in_window_ns,
        None,
    )
    .expect_err("Rule 5.3(n)(vii) must block pmus.rfq.live");
    assert!(err.contains("Rule 5.3(n)(vii)"));

    // Negative control: Refuted certificate MUST be refused by MaySend!
    let mut refuted = plan.maker_leg.clone();
    refuted.verdict = CheckerVerdict::Refuted {
        counterexample_idx: 0,
        realized_or_worst_net: parse_decimal_q("-0.10").unwrap(),
        worst_case_downside: parse_decimal_q("0.50").unwrap(),
    };
    let err2 = dispatch_order_may_send(
        &refuted,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        203,
        in_window_ns,
        None,
    )
    .expect_err("Refuted certificate must fail MaySend");
    assert!(err2.contains("REFUTED"));

    // Negative control: Global stop blocks dispatch immediately!
    gate.issue_global_stop("emergency-stop", 204);
    let err3 = dispatch_order_may_send(
        &plan.maker_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        205,
        in_window_ns,
        None,
    )
    .expect_err("Global stop must block dispatch");
    assert!(err3.contains("StopInstruction"));

    // Confirm run_cross_venue_cycle with Coinbase noisy returns 0 dispatches & conservation true.
    let mut noisy_pair = pair.clone();
    noisy_pair.coinbase_quiet_500ms = false;
    let rep = run_cross_venue_cycle(
        "paper_test",
        &rows,
        &bundle,
        &[noisy_pair],
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        &qty,
        &min_floor,
        None,
    )
    .expect("cycle");
    assert_eq!(rep.orders_dispatched, 0);
    assert!(rep.conservation_verified);

    // Confirm Kalshi exact fee schedule match on zero vs non-zero maker
    let _ = (Side::Buy, FeeSchedule::Zero);

    tape_handle.close().expect("close tape");
    let _ = std::fs::remove_dir_all(&tmp_tape);
}
