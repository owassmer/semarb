//! End-to-end integration tests for the unified `desk::engine` stack tying together:
//! `rows/` + `exact::{num,amount,fees,authority,funding,certificate}` + `tape::receipt` +
//! `latent` (`WeightBundle` v2 `8cd354df`) + `DeskLedger` + `MaySend` output-commit boundary
//! and every `sierra-prelive-0f4e914.md` pre-live negative control (thin depth, forged issuer,
//! future cut, off-grid price, unsupported `reduce_only`, shard mismatch, unfilled hedge,
//! terminal zero-fill hedge recovery, double-hedge, Rule 5.3(n)(vii) on create & cancel,
//! authorized cancel under stop, true monotonic clock, and tape restart recovery).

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
    dispatch_cancel_may_send, dispatch_order_may_send, parse_rfc3339_utc_ns, AuthorityGate,
    CancelRequest, CertificateInputs, CoveredRouteJson, MandateBoundsJson, MandateJson,
    EXPECTED_PRINCIPAL,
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
                account_key: "kalshi:shard2".to_owned(),
                route_key: "kalshi:kalshi.clob".to_owned(),
                protocol: "kalshi.clob".to_owned(),
                step: "cancel_order".to_owned(),
            },
            CoveredRouteJson {
                account_key: "pmus:retail".to_owned(),
                route_key: "pmus:pmus.clob".to_owned(),
                protocol: "pmus.clob".to_owned(),
                step: "create_order".to_owned(),
            },
            CoveredRouteJson {
                account_key: "pmus:retail".to_owned(),
                route_key: "pmus:pmus.clob".to_owned(),
                protocol: "pmus.clob".to_owned(),
                step: "cancel_order".to_owned(),
            },
        ],
        bounds: MandateBoundsJson {
            max_loss: "20.00".to_owned(),
            max_notional_per_act: "10.00".to_owned(),
            max_attempts: 20,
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
        rule_equivalence_digest:
            "92b13134514736669570f4c145ba60c99909d0290c9f149161f29ea09d24c53d".to_owned(),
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
            maker_fee_multiplier: "1".to_owned(),
            taker_fee_rule: "pmus_straight_taker".to_owned(),
            taker_fee_multiplier: "1".to_owned(),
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
            maker_fee_multiplier: "0".to_owned(),
            taker_fee_rule: "kalshi_taker".to_owned(),
            taker_fee_multiplier: "1".to_owned(),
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
    // Gross-only PMUS fee discipline: `pmus_straight_taker_net_rebated` MUST NOT exist!
    assert!(rows
        .fee_schedule("pmus_straight_taker_net_rebated", &Q::one())
        .is_err());

    let bundle_dir = root.join("model/artifacts/first_real_bundle");
    let bundle = load_verified_weight_bundle(&bundle_dir).expect("verify MLX WeightBundle");
    assert_eq!(bundle.manifest().architecture_version, "semarb-zstar-v2");
    assert_eq!(
        bundle.manifest().tensors.len(),
        bundle.manifest().spec.expected_tensors().len()
    );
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
    let legg_d = parse_decimal_q("0.005").expect("legg_d");
    let max_down = parse_decimal_q("5.00").expect("max_down");
    let min_opp_depth = parse_decimal_q("50").expect("depth");
    let plan = evaluate_certified_cross_venue_pair(
        &pair,
        &rows,
        &qty,
        &min_floor,
        &legg_d,
        &max_down,
        &min_opp_depth,
        true,
        1,
    )
    .expect("eval")
    .expect("pair found");
    assert_eq!(plan.maker_leg.account_key, "pmus:retail");
    assert_eq!(plan.hedge_leg.account_key, "kalshi:shard2");
    assert!(plan.certified_floor_usd.is_positive());

    // Control 0: Thin opposite depth (< 50 contracts) AND empty rule_equivalence_digest MUST be rejected!
    let mut empty_equiv = pair.clone();
    empty_equiv.rule_equivalence_digest.clear();
    assert!(evaluate_certified_cross_venue_pair(
        &empty_equiv,
        &rows,
        &qty,
        &min_floor,
        &legg_d,
        &max_down,
        &min_opp_depth,
        true,
        2,
    )
    .expect("empty equiv eval")
    .is_none());

    let mut thin_pair = pair.clone();
    thin_pair.venue_b.best_bid_qty = "12".to_owned();
    thin_pair.venue_b.best_ask_qty = "12".to_owned();
    assert!(evaluate_certified_cross_venue_pair(
        &thin_pair,
        &rows,
        &qty,
        &min_floor,
        &legg_d,
        &max_down,
        &min_opp_depth,
        true,
        2,
    )
    .expect("thin eval")
    .is_none());

    // Control 0b: True monotonic clock is distinct from Unix wall clock!
    let clock = make_system_clock();
    let st1 = clock();
    let st2 = clock();
    assert!(st2.monotonic_ns >= st1.monotonic_ns);
    assert!(st1.monotonic_ns < st1.wall_ns);

    let tmp_tape =
        std::env::temp_dir().join(format!("semarb-desk-engine-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_tape);
    std::fs::create_dir_all(&tmp_tape).expect("mkdir tmp tape");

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

    // Control 1: Forged mandate issuer ("mallory" != EXPECTED_PRINCIPAL) MUST fail MaySend!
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

    // Control 2: Future issued_at_cut beyond real receipt.next_seq() MUST fail!
    let mut future_gate = AuthorityGate::from_json(
        EXPECTED_PRINCIPAL,
        &overnight_20_mandate(EXPECTED_PRINCIPAL, 999_999),
    )
    .expect("future json");
    assert!(dispatch_order_may_send(
        &plan.maker_leg,
        &mut future_gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .is_err());

    let mut gate = AuthorityGate::from_json(
        EXPECTED_PRINCIPAL,
        &overnight_20_mandate(EXPECTED_PRINCIPAL, 0),
    )
    .expect("mandate");

    // Control 2b (sierra §4): Off-grid PMUS limit price `$0.54321` refused BEFORE funding/wire!
    let mut off_grid = plan.maker_leg.clone();
    off_grid.limit_price = parse_decimal_q("0.54321").unwrap();
    let err_grid = dispatch_order_may_send(
        &off_grid,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("off-grid 5dp PMUS price must be refused");
    assert!(err_grid.contains("4dp grid"));

    // Control 2c (sierra §2): PMUS unsupported `reduce_only: true` refused!
    let mut pmus_ro = plan.maker_leg.clone();
    pmus_ro.reduce_only = true;
    let err_ro = dispatch_order_may_send(
        &pmus_ro,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("PMUS reduce_only must be refused");
    assert!(err_ro.contains("reduce_only"));

    // Control 2d (sierra §2): Account/exchange_index mismatch (`kalshi:shard2` with `Some(1)`) refused!
    let mut bad_shard = plan.hedge_leg.clone();
    bad_shard.exchange_index = Some(1);
    let err_shard = dispatch_order_may_send(
        &bad_shard,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect_err("shard mismatch must be refused");
    assert!(err_shard.contains("mismatch"));

    // Control 3: Hedge without prior lot MUST fail!
    assert!(dispatch_order_may_send(
        &plan.hedge_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .is_err());

    // Control 4: Losing risk-budgeted proposal fails MaySend because exact::certificate re-verifies!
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

    // Dispatch legitimate Leg 1.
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
    assert_eq!(ledger.filled_count, 0); // Reserve does NOT increment filled_count!

    // Control 5: Hedge while Leg 1 is still Working (UNFILLED!) MUST fail!
    assert!(dispatch_order_may_send(
        &plan.hedge_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .is_err());

    ledger
        .mark_lot_filled(&plan.maker_leg.client_order_id, qty.clone())
        .expect("mark leg1 filled");
    assert_eq!(ledger.filled_count, 1);

    // Control 6 (sierra §6): Terminal ZERO-FILL IOC hedge MUST free all 5 pending_hedge_qty so a
    // replacement hedge succeeds cleanly!
    let mut first_ioc_hedge = plan.hedge_leg.clone();
    first_ioc_hedge.client_order_id = "semarb-hedge-zerofill".to_owned();
    dispatch_order_may_send(
        &first_ioc_hedge,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect("first IOC hedge dispatch");
    assert!(ledger
        .unhedged_filled_qty(&plan.maker_leg.client_order_id)
        .is_zero());
    // Venue reports terminal 0-fill on IOC hedge -> finalize_hedge_lot releases pending_hedge_qty!
    ledger
        .finalize_hedge_lot(&first_ioc_hedge.client_order_id, Q::zero())
        .expect("finalize 0-fill hedge");
    assert!(ledger.unhedged_filled_qty(&plan.maker_leg.client_order_id) == qty);
    ledger
        .verify_conservation()
        .expect("conservation after 0-fill hedge release");

    // Control 7: Mismatched settlement_group_id MUST fail!
    let mut wrong_group_hedge = plan.hedge_leg.clone();
    wrong_group_hedge.settlement_group_id = "eth-15m:2026-12-07-0800z".to_owned();
    assert!(dispatch_order_may_send(
        &wrong_group_hedge,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .is_err());

    // Control 8: Adverse-slipped hedge (`total_pair_cost > qty`) MUST fail CertifiedHedgeOfOpenLot!
    let mut slipped_hedge = plan.hedge_leg.clone();
    slipped_hedge.limit_price = parse_decimal_q("0.30").unwrap();
    assert!(dispatch_order_may_send(
        &slipped_hedge,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .is_err());

    // Replacement Leg-2 hedge SUCCEEDS after earlier zero-fill hedge was released!
    let out_h = dispatch_order_may_send(
        &plan.hedge_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .expect("replacement hedge paper dispatch");
    assert!(!out_h.live_sent);
    ledger
        .finalize_hedge_lot(&plan.hedge_leg.client_order_id, qty.clone())
        .expect("finalize filled hedge");

    // Control 9: Double-hedging the already-hedged Leg 1 lot MUST fail!
    let mut dup_hedge = plan.hedge_leg.clone();
    dup_hedge.client_order_id = "semarb-dup-hedge".to_owned();
    assert!(dispatch_order_may_send(
        &dup_hedge,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .is_err());

    // Settle BOTH confirmed-filled legs at YES=1: combined net cash > 0 & zero conservation drift!
    let pnl_a = ledger
        .settle_instrument(&plan.maker_leg.instrument_id, &Q::one(), None)
        .expect("settle a");
    let pnl_b = ledger
        .settle_instrument(&plan.hedge_leg.instrument_id, &Q::one(), None)
        .expect("settle b");
    assert!(pnl_a.add(&pnl_b).is_positive());
    ledger.verify_conservation().expect("zero drift after settlement");

    // Control 10: Rule 5.3(n)(vii) blocks pmus.rfq.live on BOTH create_order AND cancel_order!
    let mut leaky = plan.maker_leg.clone();
    leaky.client_order_id = "semarb-leaky".to_owned();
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
    .expect_err("Rule 5.3(n)(vii) must block pmus.rfq.live create_order");
    assert!(err_rfq.contains("Rule 5.3(n)(vii)"));

    let leaky_cancel = CancelRequest {
        account_key: "pmus:retail".to_owned(),
        route_key: "pmus:pmus.clob".to_owned(),
        protocol: "pmus.clob".to_owned(),
        venue_order_id: "ord-1".to_owned(),
        instrument_id: plan.maker_leg.instrument_id.clone(),
        lineage_classes: vec!["pmus.rfq.live".to_owned()],
    };
    let err_cancel_rfq =
        dispatch_cancel_may_send(&leaky_cancel, &gate, &receipt, clock.clone(), in_window_ns, None)
            .expect_err("Rule 5.3(n)(vii) must block pmus.rfq.live cancel_order");
    assert!(err_cancel_rfq.contains("Rule 5.3(n)(vii)"));

    // Control 11: Durable global stop blocks new creates, while clean risk-reducing cancel STILL passes authority!
    gate.issue_global_stop_on_tape(&receipt, clock.clone(), "emergency-stop", "test")
        .expect("durable stop on tape");
    assert!(dispatch_order_may_send(
        &plan.maker_leg,
        &mut gate,
        &mut ledger,
        &receipt,
        clock.clone(),
        in_window_ns,
        None,
    )
    .is_err());
    let clean_cancel = CancelRequest {
        account_key: "pmus:retail".to_owned(),
        route_key: "pmus:pmus.clob".to_owned(),
        protocol: "pmus.clob".to_owned(),
        venue_order_id: "ord-1".to_owned(),
        instrument_id: plan.maker_leg.instrument_id.clone(),
        lineage_classes: vec!["public.market_data".to_owned()],
    };
    dispatch_cancel_may_send(&clean_cancel, &gate, &receipt, clock.clone(), in_window_ns, None)
        .expect("clean risk-reducing cancel must succeed through authority even under stop");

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

    // Control 12: Process restart recovers all 3 intents + durable stop and STILL blocks dispatch!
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
    assert_eq!(rec_intents, 3);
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
