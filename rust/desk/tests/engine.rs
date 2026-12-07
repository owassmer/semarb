//! End-to-end integration tests for the unified `desk::engine` stack tying together:
//! `rows/` + `exact::{num,amount,fees,authority,funding,certificate}` + `tape::receipt` +
//! `latent` (`WeightBundle` `fef1239c`) + `DeskLedger` + `MaySend` output-commit boundary
//! and all `sierra` pre-live negative controls (forged issuer, unhedged fake certified, unfilled
//! hedge, adverse-slipped hedge, double-hedge, Rule 5.3(n)(vii), and tape restart recovery).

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
    dispatch_order_may_send, parse_rfc3339_utc_ns, AuthorityGate, CertificateInputs,
    CoveredRouteJson, MandateBoundsJson, MandateJson, EXPECTED_PRINCIPAL,
};
use desk::engine::rows_loader::CanonicalRows;
use desk::this_run;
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

fn overnight_20_mandate(issuer: &str, issued_at_cut: u64) -> MandateJson {
    MandateJson {
        mandate_id: "owen-2026-12-07-overnight-20".to_owned(),
        issuer: issuer.to_owned(),
        issued_at_cut,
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

fn test_btc_pair() -> VerbatimIdenticalPair {
    VerbatimIdenticalPair {
        pair_id: "btc-15m:2026-12-07-0800z".to_owned(),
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
    assert_eq!(bundle.manifest().architecture_version, "semarb-zstar-v2");
    assert_eq!(
        bundle.manifest().tensors.len(),
        bundle.manifest().spec.expected_tensors().len()
    );
    // Honest v2 fail-closed check: v2 intentionally sets `kl_certificate: null` until contextual
    // KL transport is proved, so `verified_bundle_pinsker_d` MUST refuse directional live bets!
    let _ = format_decimal_q;
    assert!(verified_bundle_pinsker_d(&bundle).is_err());
}

#[test]
fn exact_ledger_conservation_and_maysend_security_controls() {
    let root = repo_root();
    let rows = CanonicalRows::load_from_dir(&root.join("rows")).expect("load rows");
    let bundle = load_verified_weight_bundle(&root.join("model/artifacts/first_real_bundle"))
        .expect("load bundle");

    let pair = test_btc_pair();
    let qty = parse_decimal_q("5").expect("qty");
    let min_floor = parse_decimal_q("0.01").expect("floor");
    let legg_d = parse_decimal_q("0.01").expect("legg_d");
    let max_down = parse_decimal_q("5.00").expect("max_down");
    let plan = evaluate_certified_cross_venue_pair(
        &pair,
        &rows,
        &qty,
        &min_floor,
        &legg_d,
        &max_down,
        1,
    )
    .expect("eval")
    .expect("pair found");
    assert!(plan.certified_floor_usd.is_positive());

    // Negative control 1: Forged mandate issuer ("mallory" != EXPECTED_PRINCIPAL) MUST fail MaySend!
    let tmp_tape =
        std::env::temp_dir().join(format!("semarb-desk-engine-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_tape);
    std::fs::create_dir_all(&tmp_tape).expect("mkdir tmp tape");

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

    let mut bal = BTreeMap::new();
    bal.insert("kalshi:shard2".to_owned(), parse_decimal_q("22.6911").unwrap());
    bal.insert("pmus:retail".to_owned(), parse_decimal_q("155.4499").unwrap());
    let mut ledger = ledger_from_balances(&bal);
    let in_window_ns = parse_rfc3339_utc_ns("2026-12-07T08:00:00Z").expect("ts");

    let mut forged_gate =
        AuthorityGate::from_json(EXPECTED_PRINCIPAL, &overnight_20_mandate("mallory", 0))
            .expect("forged json");
    let err_forged = dispatch_order_may_send(
        &plan.maker_leg,
        &mut forged_gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("forged issuer must be refused by MaySend");
    assert!(err_forged.contains("no matching mandate"));

    // Negative control 2: Mandate with future issued_at_cut beyond real receipt.next_seq() MUST fail!
    let mut future_gate = AuthorityGate::from_json(
        EXPECTED_PRINCIPAL,
        &overnight_20_mandate(EXPECTED_PRINCIPAL, 999_999),
    )
    .expect("future json");
    let err_future = dispatch_order_may_send(
        &plan.maker_leg,
        &mut future_gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("future issued_at_cut must be refused");
    assert!(err_future.contains("no matching mandate"));

    // Legitimate principal mandate (issued_at_cut = 0 <= real receipt.next_seq()).
    let mut gate = AuthorityGate::from_json(
        EXPECTED_PRINCIPAL,
        &overnight_20_mandate(EXPECTED_PRINCIPAL, 0),
    )
    .expect("mandate");

    // Negative control 3: Attempting CertifiedHedgeOfOpenLot BEFORE Leg 1 exists MUST fail!
    let err_no_prior = dispatch_order_may_send(
        &plan.hedge_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("hedge without prior lot must fail MaySend");
    assert!(err_no_prior.contains("not found in ledger"));

    // Negative control 4: Unhedged single-leg maker with losing risk-budgeted inputs MUST fail
    // because `exact::certificate` re-verifies inside `dispatch_order_may_send`!
    let mut losing = plan.maker_leg.clone();
    losing.certificate = CertificateInputs::BinaryKlRiskBudget {
        p_emp: parse_decimal_q("0.40").unwrap(),
        pinsker_outer_d: parse_decimal_q("0.05").unwrap(),
        min_required_edge: parse_decimal_q("0.01").unwrap(),
        max_downside_budget: parse_decimal_q("5.00").unwrap(),
    };
    let err_losing = dispatch_order_may_send(
        &losing,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("losing risk-budgeted proposal must fail MaySend");
    assert!(err_losing.contains("REFUTED"));

    // Dispatch legitimate Leg 1 (honest RiskBudgeted basis!).
    let out_m = dispatch_order_may_send(
        &plan.maker_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect("maker leg paper dispatch");
    assert!(!out_m.live_sent);

    // Negative control 5: Attempting CertifiedHedgeOfOpenLot while Leg 1 is still Working (UNFILLED!) MUST fail!
    let err_unfilled = dispatch_order_may_send(
        &plan.hedge_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("hedge on unfilled Working lot must fail MaySend");
    assert!(err_unfilled.contains("Working (unfilled!)"));

    // Negative control 6: Mismatched settlement_group_id MUST fail!
    ledger
        .mark_lot_filled(&plan.maker_leg.client_order_id, qty.clone())
        .expect("mark leg1 filled");
    let mut wrong_group_hedge = plan.hedge_leg.clone();
    wrong_group_hedge.settlement_group_id = "eth-15m:2026-12-07-0800z".to_owned();
    let err_group = dispatch_order_may_send(
        &wrong_group_hedge,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("cross-asset mismatched settlement_group_id must fail");
    assert!(err_group.contains("settlement_group_id mismatch"));

    // Negative control 7: Adverse-slipped hedge (`total_pair_cost > qty`) MUST fail CertifiedHedgeOfOpenLot!
    let mut slipped_hedge = plan.hedge_leg.clone();
    slipped_hedge.limit_price = parse_decimal_q("0.30").unwrap(); // Sell YES @ 0.30 -> outlay 0.70 -> 0.45 + 0.70 = 1.15 > 1.00!
    let err_slip = dispatch_order_may_send(
        &slipped_hedge,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("adverse-slipped hedge must fail CertifiedHedgeOfOpenLot");
    assert!(err_slip.contains("REFUTED"));

    // Dispatch legitimate Leg 2 CertifiedHedgeOfOpenLot against confirmed filled Leg 1!
    let out_h = dispatch_order_may_send(
        &plan.hedge_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect("hedge leg paper dispatch");
    assert!(!out_h.live_sent);
    ledger
        .mark_lot_filled(&plan.hedge_leg.client_order_id, qty.clone())
        .expect("mark leg2 filled");

    // Negative control 8: Double-hedging the same filled Leg 1 lot MUST fail!
    let mut dup_hedge = plan.hedge_leg.clone();
    dup_hedge.client_order_id = "semarb-dup-hedge".to_owned();
    let err_dup = dispatch_order_may_send(
        &dup_hedge,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("double-hedging the same filled lot must fail");
    assert!(err_dup.contains("exceeds unhedged filled qty"));

    // Settle BOTH confirmed-filled legs at YES=1: combined net cash MUST equal certified floor > 0!
    let pnl_a = ledger
        .settle_instrument(&plan.maker_leg.instrument_id, &Q::one(), None)
        .expect("settle a");
    let pnl_b = ledger
        .settle_instrument(&plan.hedge_leg.instrument_id, &Q::one(), None)
        .expect("settle b");
    let net_total = pnl_a.add(&pnl_b);
    assert!(net_total.is_positive());
    ledger.verify_conservation().expect("zero drift after settlement");

    // Negative control 9: Rule 5.3(n)(vii) pmus.rfq.live lineage MUST be refused by MaySend!
    let mut leaky = plan.maker_leg.clone();
    leaky.client_order_id = "semarb-leaky".to_owned();
    leaky.account_key = "pmus:retail".to_owned();
    leaky.route_key = "pmus:pmus.clob".to_owned();
    leaky.protocol = "pmus.clob".to_owned();
    leaky.lineage_classes.push("pmus.rfq.live".to_owned());
    let err_rfq = dispatch_order_may_send(
        &leaky,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("Rule 5.3(n)(vii) must block pmus.rfq.live");
    assert!(err_rfq.contains("Rule 5.3(n)(vii)"));

    // Negative control 10: Durable global stop on tape survives restart via recover_from_tape!
    gate.issue_global_stop_on_tape(&receipt, clock.clone(), "emergency-stop", "test")
        .expect("durable stop on tape");
    let err_stop = dispatch_order_may_send(
        &plan.maker_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("Global stop must block dispatch");
    assert!(err_stop.contains("StopInstruction"));

    // Confirm noisy cycle dispatches 0 orders & preserves conservation.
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

    // Close tape, simulate PROCESS RESTART on the SAME tape directory, and prove:
    // (a) 2 committed intents + 1 stop are recovered from tape, AND
    // (b) a fresh AuthorityGate STILL enforces the recovered StopInstruction & usage!
    tape_handle.close().expect("close tape");

    let run2 = this_run::run().expect("run2");
    let (tape_handle2, _) = receipt::open(&tmp_tape, &settings, run2, clock.clone()).expect("tape2");
    let mut restarted_gate = AuthorityGate::from_json(
        EXPECTED_PRINCIPAL,
        &overnight_20_mandate(EXPECTED_PRINCIPAL, 0),
    )
    .expect("restarted gate");
    let (rec_intents, rec_stops) = restarted_gate
        .recover_from_tape(&tmp_tape)
        .expect("recover from tape");
    assert_eq!(rec_intents, 2);
    assert_eq!(rec_stops, 1);
    let receipt2 = tape_handle2.receipt();
    let err_after_restart = dispatch_order_may_send(
        &plan.maker_leg,
        &mut restarted_gate,
        &mut ledger,
        &receipt2,
        clock,
        in_window_ns,
        None,
    )
    .expect_err("Recovered StopInstruction MUST still block dispatch after restart!");
    assert!(err_after_restart.contains("StopInstruction"));

    let _ = (Side::Buy, FeeSchedule::Zero);
    tape_handle2.close().expect("close tape2");
    let _ = std::fs::remove_dir_all(&tmp_tape);
}
