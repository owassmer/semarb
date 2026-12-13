//! End-to-end desk tests:
//! 1. Tape replay -> `View` + `LatentState` + System One rulebook compilation.
//! 2. Prospective payout forecast issued strictly before determination, observed resolution, and
//!    `Prospective::fit` supervised weight update.

use std::fs;
use std::path::PathBuf;

use desk::settlement::{IssueFault, Prospective};
use desk::Desk;
use exact::name::{Agreement, Scoped};
use exact::num::PosQ;
use latent::Latent;
use reading::corpus::Corpus;
use reading::rules::Compiled;
use serde_json::json;
use tape::record::{Direction, Record};
use tape::store::{TapeConfig, TapeWriter};

fn scratch(label: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "semarb-desk-{label}-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ))
}

#[test]
fn desk_replays_kalshi_rulebook_and_runs_prospective_settlement_fit() {
    let dir = scratch("prospective");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open tape");
    intake::fixture::declare(&writer, &["kalshi"]);

    // 1. Declare binary threshold market
    let market_payload = serde_json::to_vec(&json!({
        "markets": [{
            "ticker": "KXTEST-100",
            "event_ticker": "KXTEST",
            "market_type": "binary",
            "settlement_bounds_type": "default",
            "strike_type": "greater_or_equal",
            "floor_strike": "100",
            "notional_value_dollars": "1.0000",
            "rules_primary": "If Example Index is at least 100, then the market resolves to Yes."
        }]
    }))
    .expect("json");
    writer
        .append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/markets".to_owned(),
            account: "acct".to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: market_payload,
        })
        .expect("append market");

    // 2. Book snapshot before settlement
    let book_payload = serde_json::to_vec(&json!({
        "type": "orderbook_snapshot",
        "sid": 1,
        "seq": 1,
        "msg": {
            "market_ticker": "KXTEST-100",
            "yes_dollars": [["0.60", "25"]],
            "no_dollars": [["0.38", "20"]]
        }
    }))
    .expect("json");
    writer
        .append(Record::Frame {
            stream_id: 2,
            origin: "kalshi".to_owned(),
            channel: "ws/v2".to_owned(),
            account: "acct".to_owned(),
            direction: Direction::In,
            kind: 1,
            payload: book_payload,
        })
        .expect("append book");

    // Open desk while tape is still live, catch up pre-settlement records
    let desk = Desk::open(&dir, Latent::new(9)).expect("open desk");
    let mut prospective = Prospective::new(desk);
    assert_eq!(prospective.catch_up().expect("catch up pre"), 3); // declaration + market + book

    // Verify System One compiles the binary threshold rule directly from desk.view()
    let corpus = Corpus::default();
    let compiled = Compiled::at(prospective.desk().view(), &corpus);
    assert_eq!(compiled.declarations, 1);
    assert_eq!(compiled.shared_values.len(), 1);

    // Issue prospective forecast strictly BEFORE settlement arrives
    let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXTEST-100"));
    let idx = prospective
        .issue_payout(listing.clone(), PosQ::one())
        .expect("issue payout before settlement");
    assert_eq!(idx, 0);
    assert!(prospective.issued()[0].resolution.is_none());

    // 3. Settlement determination arrives later on the live tape
    let settle_payload = serde_json::to_vec(&json!({
        "settlements": [{
            "ticker": "KXTEST-100",
            "market_result": "yes",
            "revenue_dollars": "1.0000",
            "value_dollars": "1.0000",
            "yes_count_fp": "1.00",
            "no_count_fp": "0.00",
            "settled_time": "2026-12-09T22:00:00Z"
        }]
    }))
    .expect("json");
    writer
        .append(Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/settlements".to_owned(),
            account: "acct".to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: settle_payload,
        })
        .expect("append settlement");
    writer.close("done").expect("close");

    // Catch up post-settlement records
    prospective.catch_up().expect("catch up post");
    assert!(prospective.issued()[0].resolution.is_some());

    // Issuing a forecast AFTER settlement must be refused (`AlreadyFixed`)
    assert!(matches!(
        prospective.issue_payout(listing, PosQ::one()),
        Err(IssueFault::AlreadyFixed)
    ));

    // Supervised gradient step from prospective forecast + observed settlement
    let fitted = prospective
        .fit(0.01)
        .expect("fit")
        .expect("at least one resolved lesson");
    assert_eq!(fitted.fit.lessons, 1);
    assert!(fitted.fit.mean_log_loss.is_finite());
    // Idempotence: second fit call consumes no already-trained lessons
    assert!(prospective.fit(0.01).expect("second fit").is_none());

    // View-only desk folds the identical view with zero latent steps and captures Stopped reason
    let mut view_only = Desk::open_view_only(&dir).expect("view-only desk");
    view_only.catch_up().expect("catch up view-only");
    assert_eq!(view_only.counts().stepped, 0);
    assert_eq!(view_only.stopped_reason(), Some("done"));
    assert!(view_only.view().payout_fix(&Agreement::of(Scoped::of(b"kalshi market", b"KXTEST-100"))).is_some());

    let _ = fs::remove_dir_all(&dir);
}
