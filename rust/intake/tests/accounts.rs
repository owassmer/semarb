//! Real retained exchange account tie-outs across all four connected venues:
//! - Polymarket US: 71-page activity traversal -> $155.4499 (2,676 postings, 1,258 fills, $0.000000 residual)
//! - Kalshi: $100.31 opening + 595 dated postings -> $22.6911 ($0.000000 residual) + canceled order 01a23d7e cumulative check
//! - Coinbase: 21 completed USD transactions + 2 fill commissions -> $0.16029 ($0.000000 residual)
//! - IBKR: live TWS v228 protobuf window frames decoded cleanly

use std::fs;
use std::path::{Path, PathBuf};

use exact::cumulative::Cumulative;
use exact::fees::CashCheck;
use exact::num::{Int, Mag, PosMag, Sign, Q};
use intake::Fold;
use serde_json::Value;
use tape::record::{Direction, Record};
use tape::store::{TapeConfig, TapeReader, TapeWriter};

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

fn describe_check(check: Option<CashCheck>) -> String {
    match check {
        None => "None (no attested balance)".to_owned(),
        Some(CashCheck::Reconciled { balance, postings }) => {
            format!(
                "Reconciled(balance={}, postings={postings})",
                format_q(&balance)
            )
        }
        Some(CashCheck::Residual {
            computed,
            attested,
            residual,
            postings,
        }) => format!(
            "Residual(computed={}, attested={}, residual={}, postings={postings})",
            format_q(&computed),
            format_q(&attested),
            format_q(&residual)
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
fn pmus_71_page_capture_reconciles_to_zero_residual() {
    let dir = scratch("pmus");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    let cap = evidence().join("captures/20261205T073848Z");
    let manifest: Value =
        serde_json::from_slice(&fs::read(cap.join("manifest.json")).expect("manifest")).expect("json");
    for entry in manifest["entries"].as_array().expect("entries") {
        let path = entry["path"].as_str().expect("path");
        let channel = match path {
            "/v1/account/balances" => "rest/balances",
            "/v1/portfolio/activities" => "rest/activities",
            _ => continue,
        };
        let payload = fs::read(cap.join(entry["file"].as_str().expect("file"))).expect("read");
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "polymarket-us".to_owned(),
                channel: channel.to_owned(),
                account: "pmus-retail".to_owned(),
                direction: Direction::In,
                kind: 200,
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
    match ledger.reconcile() {
        Some(CashCheck::Reconciled { balance, postings }) => {
            assert_eq!(postings, 2_676);
            assert!(balance == q(1_554_499, 10_000), "expected $155.4499");
        }
        other @ (None | Some(CashCheck::Residual { .. })) => {
            panic!("PMUS did not reconcile cleanly: {}", describe_check(other))
        }
    }
}

#[test]
fn kalshi_capture_reconciles_to_zero_residual_and_verifies_canceled_order() {
    let cap_0700 = evidence().join("captures/20261205T0700Z");
    let cap_0738 = evidence().join("captures/20261205T073848Z");
    let cutoff = Int::of(Sign::Pos, Mag::from_u64(1_796_291_786_000_000_000));

    let mut fold = Fold::new();
    let usd = codec::num::usd_asset();
    fold.view_mut()
        .set_opening_balance("kalshi", "kalshi-member", usd.clone(), q(10_031, 100));

    let stamp = view::Stamp {
        wall_ns: 1,
        monotonic_ns: 1,
    };
    let mut seq = 0u64;
    for (dir, files) in [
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
            let payload = fs::read(dir.join(rel)).expect("read");
            let events = codec::decode_frame("kalshi", channel, "kalshi-member", &payload)
                .expect("decode kalshi");
            for ev in events {
                // Filter postings strictly after the 2026-12-03 09:56:26Z opening balance snapshot.
                let include = if let view::Event::CashPosting {
                    effective_at: Some(ts),
                    ..
                } = &ev
                {
                    ts.ticks_ns().compare(&cutoff) == exact::num::Cmp::Greater
                } else {
                    true
                };
                if include {
                    fold.view_mut().apply(seq, stamp, &ev);
                    seq += 1;
                }
            }
        }
    }

    let ledger = fold
        .view()
        .account("kalshi", "kalshi-member", &usd)
        .expect("kalshi ledger");
    match ledger.reconcile() {
        Some(CashCheck::Reconciled { balance, postings }) => {
            assert_eq!(postings, 595);
            assert!(balance == q(226_911, 10_000), "expected $22.6911");
        }
        other @ (None | Some(CashCheck::Residual { .. })) => {
            panic!("Kalshi did not reconcile cleanly: {}", describe_check(other))
        }
    }
    assert!(
        ledger.check_order_cumulative("01a23d7e-e0d8-7025-a35a-7ed277960096")
            == Cumulative::Agrees {
                filled: q(1_037, 100),
                fills: 2
            }
    );
}

#[test]
fn coinbase_usd_account_reconciles_to_exact_zero_residual() {
    let raw: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/coinbase/account/usd_order_settlement.json"))
            .expect("coinbase fixture"),
    )
    .expect("json");
    let mut fold = Fold::new();
    let stamp = view::Stamp {
        wall_ns: 1,
        monotonic_ns: 1,
    };
    let mut seq = 0u64;
    for ex in raw["exchanges"].as_array().expect("exchanges") {
        let target = ex["target"].as_str().expect("target");
        let channel = match target {
            "/api/v3/brokerage/accounts" => "rest/accounts",
            "/api/v3/brokerage/orders/historical/fills" => "rest/fills",
            "/api/v3/brokerage/market/products/USDT-USD" => "rest/product",
            "/v2/accounts/00000000-0000-0000-0000-000000000001/transactions?limit=10"
            | "/v2/accounts/00000000-0000-0000-0000-000000000001/transactions?limit=10&starting_after=00000000-0000-0000-0000-000000000012"
            | "/v2/accounts/00000000-0000-0000-0000-000000000001/transactions?limit=10&starting_after=00000000-0000-0000-0000-00000000001c" => {
                "rest/transactions"
            }
            _ => continue,
        };
        let body = serde_json::to_vec(&ex["body"]).expect("serialize");
        let events =
            codec::decode_frame("coinbase", channel, "cb-retail", &body).expect("decode coinbase");
        for ev in events {
            fold.view_mut().apply(seq, stamp, &ev);
            seq += 1;
        }
    }
    let usd = codec::num::usd_asset();
    let ledger = fold
        .view()
        .account("coinbase", "cb-retail", &usd)
        .expect("coinbase ledger");
    match ledger.reconcile() {
        Some(CashCheck::Reconciled { balance, postings }) => {
            assert_eq!(postings, 23); // 21 USD txns + 2 quote-size fill commissions
            assert!(balance == q(16_029, 100_000), "expected $0.16029 exact");
        }
        other @ (None | Some(CashCheck::Residual { .. })) => {
            panic!(
                "Coinbase did not reconcile cleanly: {}",
                describe_check(other)
            )
        }
    }
}

#[test]
fn ibkr_tws_v228_fixture_decodes_cleanly() {
    let raw: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/ibkr/account/tws_v228_history_window.json"))
            .expect("ibkr fixture"),
    )
    .expect("json");
    let mut decoded_frames = 0usize;
    for f in raw["frames"].as_array().expect("frames") {
        if f["kind"].as_str() != Some("received") {
            continue;
        }
        let hex = f["hex"].as_str().expect("hex");
        let bytes = decode_hex(hex);
        let events = codec::decode_frame("ibkr", "tws/v228", "U00000000", &bytes)
            .expect("decode IBKR TWS v228 frame");
        let _ = events;
        decoded_frames += 1;
    }
    assert!(decoded_frames > 0);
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
