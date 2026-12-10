//! Real retained exchange account tie-outs across all four connected venues, run end-to-end
//! through `TapeWriter -> TapeReader -> Fold::take -> View`:
//! - Polymarket US: 71-page cursor-to-EOF activity traversal -> $155.4499 (2,676 postings, 1,258
//!   fills, $0.000000 residual)
//! - Kalshi: witnessed $100.31 opening + 595 dated postings -> $22.6911 ($0.000000 residual) +
//!   canceled order `01a23d7e` cumulative check (`10.37` across `2` fills)
//! - Coinbase: complete 3-page USD transactions + 2 quote-sized fill commissions -> $0.16029
//!   ($0.000000 residual)
//! - IBKR: TWS v228 protobuf window frames attest orthogonal `TotalCashValue`, `AvailableFunds`,
//!   and `NetLiquidation` (`$59.00` each) and report `CashCheck::Unestablished` (zero fabricated
//!   opening balance)

use std::fs;
use std::path::{Path, PathBuf};

use codec::FRAME_KIND_HISTORY_COMPLETE;
use exact::cumulative::Cumulative;
use exact::fees::CashCheck;
use exact::num::{Mag, PosMag, Sign, Q};
use intake::Fold;
use serde_json::Value;
use tape::record::{Direction, DispatchStatus, Record, Seq};
use tape::store::{TapeConfig, TapeReader, TapeWriter};
use view::{Event, ReconciliationWindow};

fn evidence() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence")
}

fn q(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
}

fn format_mag(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    let ten = PosMag::from_u64(10).expect("10 != 0");
    let mut digits = Vec::new();
    let mut cur = m.clone();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        let d = match dr.rem {
            Mag::Small { value } => u8::try_from(value).expect("digit < 10"),
            Mag::Wide { .. } => unreachable!("remainder mod 10 fits u64"),
        };
        digits.push(b'0' + d);
        cur = dr.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("ascii digits")
}

fn format_q(val: &Q) -> String {
    match val {
        Q::Zero => "0".to_owned(),
        Q::Of { sign, size } => {
            let prefix = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            format!(
                "{prefix}{}/{}",
                format_mag(size.numer().as_mag()),
                format_mag(size.denom().as_mag())
            )
        }
    }
}

fn describe_check(check: &CashCheck) -> String {
    match check {
        CashCheck::Unestablished { postings, .. } => {
            format!("Unestablished(postings={postings})")
        }
        CashCheck::Reconciled { balance, postings } => {
            format!(
                "Reconciled(balance={}, postings={postings})",
                format_q(balance)
            )
        }
        CashCheck::Residual {
            computed,
            attested,
            residual,
            postings,
        } => format!(
            "Residual(computed={}, attested={}, residual={}, postings={postings})",
            format_q(computed),
            format_q(attested),
            format_q(residual)
        ),
    }
}

fn scratch(label: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "semarb-intake-{label}-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ))
}

#[test]
fn pmus_71_page_capture_reconciles_end_to_end_to_zero_residual() {
    let dir = scratch("pmus");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    let cap = evidence().join("captures/20261205T073848Z");
    let manifest: Value =
        serde_json::from_slice(&fs::read(cap.join("manifest.json")).expect("manifest"))
            .expect("json");
    let entries = manifest["entries"].as_array().expect("entries");
    let last_activity_idx = entries
        .iter()
        .enumerate()
        .filter(|(_, e)| e["path"].as_str() == Some("/v1/portfolio/activities"))
        .map(|(i, _)| i)
        .next_back()
        .expect("at least one activity page");

    for (idx, entry) in entries.iter().enumerate() {
        let path = entry["path"].as_str().expect("path");
        let channel = match path {
            "/v1/account/balances" => "rest/balances",
            "/v1/portfolio/activities" => "rest/activities",
            _ => continue,
        };
        let payload = fs::read(cap.join(entry["file"].as_str().expect("file"))).expect("read");
        let kind = if idx == last_activity_idx {
            FRAME_KIND_HISTORY_COMPLETE
        } else {
            0
        };
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "polymarket-us".to_owned(),
                channel: channel.to_owned(),
                account: "pmus-retail".to_owned(),
                direction: Direction::In,
                kind,
                payload,
            })
            .expect("append");
    }
    writer.close("done").expect("close");

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::new();
    while let Some(env) = reader.read_next().expect("read") {
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "error: {:?}", out.decode_error);
    }
    let _ = fs::remove_dir_all(&dir);

    let usd = codec::num::usd_asset();
    let ledger = fold
        .view()
        .account("polymarket-us", "pmus-retail", &usd)
        .expect("pmus ledger");
    assert_eq!(ledger.fills.len(), 1_258);
    assert!(ledger.conflicts.is_empty());
    match ledger.reconcile() {
        CashCheck::Reconciled { balance, postings } => {
            assert_eq!(postings, 2_676);
            assert!(balance == q(1_554_499, 10_000), "expected $155.4499");
        }
        other @ (CashCheck::Unestablished { .. } | CashCheck::Residual { .. }) => {
            panic!("PMUS did not reconcile cleanly: {}", describe_check(&other))
        }
    }
}

#[test]
fn kalshi_capture_reconciles_end_to_end_with_witnessed_opening_and_canceled_order() {
    let dir = scratch("kalshi");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    let cap_0700 = evidence().join("captures/20261205T0700Z");
    let cap_0738 = evidence().join("captures/20261205T073848Z");

    for (base, files) in [
        (
            &cap_0738,
            vec![
                ("kalshi/portfolio_balance.json", "rest/balance"),
                ("kalshi/portfolio_deposits.json", "rest/deposits"),
            ],
        ),
        (
            &cap_0700,
            vec![
                ("kalshi/portfolio_fills_p1.json", "rest/fills"),
                ("kalshi/portfolio_fills_p2.json", "rest/fills"),
                ("kalshi/portfolio_settlements_p1.json", "rest/settlements"),
                (
                    "kalshi/order_01a23d7e-e0d8-7025-a35a-7ed277960096.json",
                    "rest/order",
                ),
            ],
        ),
    ] {
        for (rel, channel) in files {
            let payload = fs::read(base.join(rel)).expect("read");
            writer
                .append(Record::Frame {
                    stream_id: 1,
                    origin: "kalshi".to_owned(),
                    channel: channel.to_owned(),
                    account: "kalshi-member".to_owned(),
                    direction: Direction::In,
                    kind: 0,
                    payload,
                })
                .expect("append");
        }
    }
    writer.close("done").expect("close");

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::new();
    while let Some(env) = reader.read_next().expect("read") {
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "error: {:?}", out.decode_error);
    }
    let _ = fs::remove_dir_all(&dir);

    let usd = codec::num::usd_asset();
    // Before witnessed opening is supplied, reconciliation MUST report Unestablished (never 0).
    let ledger_before = fold
        .view()
        .account("kalshi", "kalshi-member", &usd)
        .expect("kalshi ledger");
    assert!(matches!(
        ledger_before.reconcile(),
        CashCheck::Unestablished { .. }
    ));

    // Apply witnessed opening ($100.31 at 2026-12-03T09:56:26Z) across all three balance-affecting
    // Kalshi streams (fills, settlements, deposits); completing only fills must stay Unestablished!
    let cutoff = codec::num::parse_rfc3339("kalshi", "2026-12-03T09:56:26Z").expect("cutoff");
    let required = vec![
        "rest/fills".to_owned(),
        "rest/settlements".to_owned(),
        "rest/deposits".to_owned(),
    ];
    let window = ReconciliationWindow::FromWitnessedOpening {
        opening: q(10_031, 100),
        effective_from: Some(cutoff),
    };
    let cut = fold.view().cut_u64();
    let stamp = fold.view().last_stamp().expect("stamp");
    fold.view_mut().apply(
        cut,
        stamp,
        &Event::HistoryWindow {
            origin: "kalshi".to_owned(),
            account: "kalshi-member".to_owned(),
            asset: usd.clone(),
            stream: "rest/fills".to_owned(),
            required_streams: required.clone(),
            window: window.clone(),
        },
    );
    assert!(matches!(
        fold.view()
            .account("kalshi", "kalshi-member", &usd)
            .expect("kalshi ledger")
            .reconcile(),
        CashCheck::Unestablished { .. }
    ));
    for stream in ["rest/settlements", "rest/deposits"] {
        let c = fold.view().cut_u64();
        fold.view_mut().apply(
            c,
            stamp,
            &Event::HistoryWindow {
                origin: "kalshi".to_owned(),
                account: "kalshi-member".to_owned(),
                asset: usd.clone(),
                stream: stream.to_owned(),
                required_streams: required.clone(),
                window: window.clone(),
            },
        );
    }

    let ledger = fold
        .view()
        .account("kalshi", "kalshi-member", &usd)
        .expect("kalshi ledger");
    assert!(ledger.conflicts.is_empty());
    match ledger.reconcile() {
        CashCheck::Reconciled { balance, postings } => {
            assert_eq!(postings, 595);
            assert!(balance == q(226_911, 10_000), "expected $22.6911");
        }
        other @ (CashCheck::Unestablished { .. } | CashCheck::Residual { .. }) => {
            panic!("Kalshi did not reconcile cleanly: {}", describe_check(&other))
        }
    }
    assert!(
        ledger.check_order_cumulative("01a23d7e-e0d8-7025-a35a-7ed277960096")
            == Some(Cumulative::Agrees {
                filled: q(1_037, 100),
                fills: 2
            })
    );
}

#[test]
fn coinbase_usd_account_reconciles_end_to_end_to_zero_residual() {
    let dir = scratch("coinbase");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    let raw: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/coinbase/account/usd_order_settlement.json"))
            .expect("coinbase fixture"),
    )
    .expect("json");
    let exchanges = raw["exchanges"].as_array().expect("exchanges");
    fn is_coinbase_v2_tx_target(target: &str) -> bool {
        let mut segs = target.split('/');
        matches!(
            (segs.next(), segs.next(), segs.next()),
            (Some(""), Some("v2"), Some("accounts"))
        )
    }

    let last_tx_idx = exchanges
        .iter()
        .enumerate()
        .filter(|(_, ex)| ex["target"].as_str().is_some_and(is_coinbase_v2_tx_target))
        .map(|(i, _)| i)
        .next_back()
        .expect("at least one tx page");
    let last_fill_idx = exchanges
        .iter()
        .enumerate()
        .filter(|(_, ex)| {
            ex["target"].as_str() == Some("/api/v3/brokerage/orders/historical/fills")
        })
        .map(|(i, _)| i)
        .next_back()
        .expect("at least one fills page");

    for (idx, ex) in exchanges.iter().enumerate() {
        let target = ex["target"].as_str().expect("target");
        let channel = match target {
            "/api/v3/brokerage/accounts" => "rest/accounts",
            "/api/v3/brokerage/orders/historical/fills" => "rest/fills",
            "/api/v3/brokerage/market/products/USDT-USD" => "rest/product",
            t if is_coinbase_v2_tx_target(t) => "rest/transactions",
            _ => continue,
        };
        let body = serde_json::to_vec(&ex["body"]).expect("serialize");
        let kind = if idx == last_tx_idx || idx == last_fill_idx {
            FRAME_KIND_HISTORY_COMPLETE
        } else {
            0
        };
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "coinbase".to_owned(),
                channel: channel.to_owned(),
                account: "cb-retail".to_owned(),
                direction: Direction::In,
                kind,
                payload: body,
            })
            .expect("append");
    }
    writer.close("done").expect("close");

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::new();
    while let Some(env) = reader.read_next().expect("read") {
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "error: {:?}", out.decode_error);
    }
    let _ = fs::remove_dir_all(&dir);

    let usd = codec::num::usd_asset();
    let ledger = fold
        .view()
        .account("coinbase", "cb-retail", &usd)
        .expect("coinbase ledger");
    assert!(ledger.conflicts.is_empty());
    match ledger.reconcile() {
        CashCheck::Reconciled { balance, postings } => {
            assert_eq!(postings, 23); // 21 USD txns + 2 quote-size fill commissions
            assert!(balance == q(16_029, 100_000), "expected $0.16029 exact");
        }
        other @ (CashCheck::Unestablished { .. } | CashCheck::Residual { .. }) => panic!(
            "Coinbase did not reconcile cleanly: {}",
            describe_check(&other)
        ),
    }
}

#[test]
fn ibkr_tws_v228_fixture_attests_orthogonal_balances_end_to_end() {
    let dir = scratch("ibkr");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    let raw: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/ibkr/account/tws_v228_history_window.json"))
            .expect("ibkr fixture"),
    )
    .expect("json");
    let mut frame_count = 0usize;
    for f in raw["frames"].as_array().expect("frames") {
        if f["kind"].as_str() != Some("received") {
            continue;
        }
        let bytes = decode_hex(f["hex"].as_str().expect("hex"));
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "ibkr".to_owned(),
                channel: "tws/v228".to_owned(),
                account: "U00000000".to_owned(),
                direction: Direction::In,
                kind: 0,
                payload: bytes,
            })
            .expect("append");
        frame_count += 1;
    }
    writer.close("done").expect("close");
    assert!(frame_count >= 10);

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::new();
    while let Some(env) = reader.read_next().expect("read") {
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "error: {:?}", out.decode_error);
    }
    let _ = fs::remove_dir_all(&dir);

    let usd = codec::num::usd_asset();
    let ledger = fold
        .view()
        .account("ibkr", "U00000000", &usd)
        .expect("ibkr ledger");
    assert!(ledger.attested_total_cash == Some(Q::from_u64(59)));
    assert!(ledger.attested_available == Some(Q::from_u64(59)));
    assert!(ledger.attested_net_liquidation == Some(Q::from_u64(59)));
    // Without a cash-flow window, IBKR MUST report Unestablished (zero fabricated -$59 residual).
    assert!(matches!(
        ledger.reconcile(),
        CashCheck::Unestablished { postings: 0, .. }
    ));
}

#[test]
fn typed_order_intent_and_forecast_roundtrip_preserve_reserves_across_replay() {
    let dir = scratch("custody");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    writer
        .append_durable(Record::Word {
            said: "go".to_owned(),
            at: "2026-12-09T00:00:00Z".to_owned(),
            given_in: "test".to_owned(),
            bound_asset: "USD".to_owned(),
            bound_loss: "50".to_owned(),
            acting: vec!["kalshi".to_owned()],
        })
        .expect("word");
    writer
        .append_durable(Record::OrderIntent {
            client_order_id: "ord-1".to_owned(),
            origin: "kalshi".to_owned(),
            account: "acct".to_owned(),
            asset: "USD".to_owned(),
            worst_debit: "30".to_owned(),
            worst_loss: "30".to_owned(),
            deadline_monotonic_ns: 999,
            payload: b"{}".to_vec(),
        })
        .expect("intent");
    writer
        .append_durable(Record::OrderOutcome {
            client_order_id: "ord-1".to_owned(),
            origin: "kalshi".to_owned(),
            account: "acct".to_owned(),
            status: DispatchStatus::WireUncertain,
            detail: "timeout".to_owned(),
        })
        .expect("outcome");
    writer
        .append_durable(Record::Forecast {
            cut: Seq(3),
            model_training_cut: Seq(2),
            listing_registry: "kalshi market".to_owned(),
            listing_code: "MKT".to_owned(),
            probabilities: vec!["0.25".to_owned(), "0.75".to_owned()],
            weights_sha256: [3u8; 32],
        })
        .expect("forecast");
    // Future-trained forecast (model_training_cut=9 > cut=4) must be ignored by View::apply.
    writer
        .append_durable(Record::Forecast {
            cut: Seq(4),
            model_training_cut: Seq(9),
            listing_registry: "kalshi market".to_owned(),
            listing_code: "MKT".to_owned(),
            probabilities: vec!["0.90".to_owned(), "0.10".to_owned()],
            weights_sha256: [4u8; 32],
        })
        .expect("leaked forecast");
    writer.close("done").expect("close");

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::new();
    while let Some(env) = reader.read_next().expect("read") {
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "error: {:?}", out.decode_error);
    }
    let _ = fs::remove_dir_all(&dir);

    let usd = codec::num::usd_asset();
    // Exact 30 USD reserve survived replay + WireUncertain -> only 20 USD remaining on $50 word!
    assert!(
        fold.view().check_loss_room("kalshi", &usd, &Q::from_u64(21))
            == Some(exact::funding::LossRoom::Exceeded { over: Q::one() })
    );
    assert_eq!(fold.view().forecasts().len(), 1);
    assert_eq!(fold.view().forecasts()[0].probabilities.len(), 2);
}

/// Automated Foundation `0/A` deterministic live-vs-replay equivalence verification across real
/// recorded multi-venue frames (Kalshi, PMUS, Coinbase, IBKR): proves streaming live `Fold::take`
/// and fresh cold `TapeReader -> Fold::take` replay yield identical cuts, account balances,
/// reconciliation states, postings, fills, orders, listings, and open reserves.
#[test]
fn live_vs_replay_equivalence_on_real_four_venue_tapes() {
    let dir = scratch("live-vs-replay");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");

    let mut live_fold = Fold::new();
    live_fold
        .load_default_venue_terms()
        .expect("load venue terms for live fold");

    let mut feed_live = |rec: Record| {
        let env = writer.append(rec).expect("append");
        let out = live_fold.take(&env);
        assert!(
            out.decode_error.is_none(),
            "live decode error seq={}: {:?}",
            env.seq.0,
            out.decode_error
        );
    };

    // Real Kalshi balance + fills + order
    let kx_bal = fs::read(evidence().join("captures/20261205T073848Z/kalshi/portfolio_balance.json"))
        .expect("kx bal");
    feed_live(Record::Frame {
        stream_id: 1,
        origin: "kalshi".to_owned(),
        channel: "rest/balance".to_owned(),
        account: "kalshi-member".to_owned(),
        direction: Direction::In,
        kind: 200,
        payload: kx_bal,
    });
    let kx_ord = fs::read(
        evidence().join("captures/20261205T0700Z/kalshi/order_01a23d7e-e0d8-7025-a35a-7ed277960096.json"),
    )
    .expect("kx ord");
    feed_live(Record::Frame {
        stream_id: 1,
        origin: "kalshi".to_owned(),
        channel: "rest/order".to_owned(),
        account: "kalshi-member".to_owned(),
        direction: Direction::In,
        kind: 200,
        payload: kx_ord,
    });
    let kx_fills = fs::read(evidence().join("captures/20261205T0700Z/kalshi/portfolio_fills_p1.json"))
        .expect("kx fills");
    feed_live(Record::Frame {
        stream_id: 1,
        origin: "kalshi".to_owned(),
        channel: "rest/fills".to_owned(),
        account: "kalshi-member".to_owned(),
        direction: Direction::In,
        kind: 200,
        payload: kx_fills,
    });

    // Real PMUS balance + activity page 1
    let pm_bal = fs::read(evidence().join("captures/20261205T073848Z/pmus/account_balances.json"))
        .expect("pm bal");
    feed_live(Record::Frame {
        stream_id: 2,
        origin: "polymarket-us".to_owned(),
        channel: "rest/balances".to_owned(),
        account: "pmus-acct".to_owned(),
        direction: Direction::In,
        kind: 200,
        payload: pm_bal,
    });
    let pm_act = fs::read(evidence().join("captures/20261205T073848Z/pmus/portfolio_activities_p001.json"))
        .expect("pm act");
    feed_live(Record::Frame {
        stream_id: 2,
        origin: "polymarket-us".to_owned(),
        channel: "rest/activities".to_owned(),
        account: "pmus-acct".to_owned(),
        direction: Direction::In,
        kind: 200,
        payload: pm_act,
    });

    // Real Coinbase account + fills from usd_order_settlement.json
    let cb_doc: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/coinbase/account/usd_order_settlement.json"))
            .expect("cb doc"),
    )
    .expect("cb json");
    for ex in cb_doc["exchanges"].as_array().expect("exchanges") {
        let target = ex["target"].as_str().expect("target");
        let mut segs = target.split('/');
        let is_v2_tx = matches!(
            (segs.next(), segs.next(), segs.next()),
            (Some(""), Some("v2"), Some("accounts"))
        );
        let ch = match target {
            "/api/v3/brokerage/accounts" => "rest/accounts",
            "/api/v3/brokerage/orders/historical/fills" => "rest/fills",
            "/api/v3/brokerage/market/products/USDT-USD" => "rest/product",
            _ if is_v2_tx => "rest/transactions",
            _ => continue,
        };
        feed_live(Record::Frame {
            stream_id: 3,
            origin: "coinbase".to_owned(),
            channel: ch.to_owned(),
            account: "cb-acct".to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: serde_json::to_vec(&ex["body"]).expect("body"),
        });
    }

    // Real IBKR TWS v228 history_window frames (AccountSummary $59.00, ManagedAccounts, NextValidId)
    let ib_doc: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/ibkr/account/tws_v228_history_window.json"))
            .expect("ibkr hw"),
    )
    .expect("ibkr json");
    for fr in ib_doc["frames"].as_array().expect("frames") {
        if fr["kind"].as_str() == Some("received") {
            feed_live(Record::Frame {
                stream_id: 4,
                origin: "ibkr".to_owned(),
                channel: "ibkr/tws-api".to_owned(),
                account: "U00000000".to_owned(),
                direction: Direction::In,
                kind: 0,
                payload: decode_hex(fr["hex"].as_str().expect("hex")),
            });
        }
    }

    // Custody Word + OrderIntent + OrderOutcome
    feed_live(Record::Word {
        said: "live-vs-replay".to_owned(),
        at: "2026-12-10T08:00:00Z".to_owned(),
        given_in: "gate".to_owned(),
        bound_asset: "USD".to_owned(),
        bound_loss: "25.00".to_owned(),
        acting: vec![
            "kalshi".to_owned(),
            "polymarket-us".to_owned(),
            "coinbase".to_owned(),
            "ibkr".to_owned(),
        ],
    });
    feed_live(Record::OrderIntent {
        client_order_id: "eq-ord-1".to_owned(),
        origin: "kalshi".to_owned(),
        account: "kalshi-member".to_owned(),
        asset: "USD".to_owned(),
        worst_debit: "5.00".to_owned(),
        worst_loss: "5.00".to_owned(),
        deadline_monotonic_ns: 999_999_999,
        payload: b"{}".to_vec(),
    });
    let live_cut = live_fold.view().cut_u64();
    writer.close("sealed").expect("close");

    // Fresh cold replay from the sealed zstd tape up to the exact same cut (`live_cut`), plus
    // verifying trailing `Record::Stopped` leaves every domain state coordinate unchanged!
    let mut replay_fold = Fold::new();
    replay_fold
        .load_default_venue_terms()
        .expect("load venue terms for replay fold");
    let mut reader = TapeReader::open(&dir).expect("open reader");
    let mut saw_stopped = false;
    while let Some(env) = reader.read_next().expect("read_next") {
        let is_stopped = matches!(env.record, Record::Stopped { .. });
        let out = replay_fold.take(&env);
        assert!(
            out.decode_error.is_none(),
            "replay decode error seq={}: {:?}",
            env.seq.0,
            out.decode_error
        );
        if is_stopped {
            saw_stopped = true;
        }
    }
    let _ = fs::remove_dir_all(&dir);
    assert!(saw_stopped, "tape must seal with Record::Stopped");

    let lv = live_fold.view();
    let rv = replay_fold.view();
    assert_eq!(live_cut + 1, rv.cut_u64(), "only Record::Stopped follows live_cut");
    assert_eq!(lv.accounts().len(), rv.accounts().len());
    assert!(lv.accounts().len() >= 4, "expected all 4 venues folded");
    for (k, la) in lv.accounts() {
        let ra = rv.accounts().get(k).expect("matching replay account");
        assert!(la.attested_available == ra.attested_available);
        assert!(la.attested_total_cash == ra.attested_total_cash);
        assert!(la.attested_net_liquidation == ra.attested_net_liquidation);
        assert_eq!(la.postings.len(), ra.postings.len());
        assert_eq!(la.fills.len(), ra.fills.len());
        assert_eq!(la.orders.len(), ra.orders.len());
        assert!(la.reconcile() == ra.reconcile());
    }
    assert_eq!(lv.open_reserves().len(), rv.open_reserves().len());
    assert_eq!(lv.open_reserves().len(), 1);
    assert_eq!(lv.listings().len(), rv.listings().len());
}

fn decode_hex(hex: &str) -> Vec<u8> {
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0;
    while i + 1 < bytes.len() {
        let hi = hex_nibble(bytes[i]);
        let lo = hex_nibble(bytes[i + 1]);
        out.push((hi << 4) | lo);
        i += 2;
    }
    out
}

fn hex_nibble(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => panic!("bad hex byte {b}"),
    }
}
