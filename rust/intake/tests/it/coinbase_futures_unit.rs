//! Coinbase's spot cash and its futures account fund from the figures Coinbase states for each
//! (ACCEPTANCE B2), on the records Ashburn recorded on tape-20261214T0615Z.
//!
//! Coinbase's balance summary states that futures obligations can draw on spot cash, so the
//! futures account (`<account>:fcm`) is in every spot unit's funding component. For it Coinbase
//! states its cash (cfm_usd_balance, 0), what it may use (futures_buying_power, 104.99: the spot
//! USD and USDC), and its positions (cfm/positions, none). The reader attested only the cash, so
//! the futures account was never covered, no Coinbase unit could fund, and the gate answered
//! balance_unproven on 104.827161 USDC.
//!
//! The records are the Coinbase account's, the capture's own and the time authority's, copied
//! byte for byte from the tape's ledgers through cut 13,000,000 (Coinbase's recorded venue/terms
//! left out), folded under the checked-in declarations.
use codec::order_wire::format_ratio;
use exact::funding::Funded;
use exact::num::{PosMag, Sign, Q};
use intake::Fold;
use tape::record::{decode_body, Envelope, Record};

const RECORDS: &str = "tape-20261214T0615Z-coinbase/records.bin";

fn q(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
}

fn records() -> Vec<Envelope> {
    let bytes = evidence::read(RECORDS);
    let mut envelopes = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let length = bytes.get(at..at + 4).expect("a record length");
        let length = u32::from_le_bytes(<[u8; 4]>::try_from(length).expect("four bytes"));
        let length = usize::try_from(length).expect("a length fits usize");
        let body = bytes.get(at + 4..at + 4 + length).expect("a whole record body");
        envelopes.push(decode_body(body).expect("a record the tape wrote"));
        at += 4 + length;
    }
    envelopes
}

/// What the USDC unit and the futures account fund after `records`.
fn funds(records: &[Envelope]) -> (Funded, Funded, Option<Q>) {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    for envelope in records {
        let _ = fold.take(envelope);
        // The law's stepped state is the law over each ledger, after every record.
        if let Err(behind) = fold.view().check_laws() {
            panic!("at record {}: {behind}", envelope.seq.0);
        }
    }
    let view = fold.view();
    let usdc = view
        .accounts()
        .values()
        .find(|ledger| {
            ledger.origin == "coinbase"
                && ledger.attested_total_cash == Some(q(104_827_161, 1_000_000))
        })
        .expect("the USDC unit, by the balance the venue states");
    // The futures account is the one unit of another account that the spot units' component
    // reaches.
    let futures = view
        .accounts()
        .values()
        .find(|ledger| ledger.origin == "coinbase" && ledger.account != usdc.account)
        .expect("the futures account");
    (
        view.check_funded("coinbase", &usdc.account, &usdc.asset, &Q::zero()),
        view.check_funded("coinbase", &futures.account, &futures.asset, &Q::zero()),
        futures.attested_available.clone(),
    )
}

#[test]
fn spot_cash_and_the_futures_account_fund_from_the_figures_the_venue_states() {
    let (usdc, futures, buying_power) = funds(&records());
    match usdc {
        Funded::Admits { left } => assert!(
            left == q(104_827_161, 1_000_000),
            "USDC funds {}",
            format_ratio(&left)
        ),
        Funded::Short { by } => panic!("USDC short by {}", format_ratio(&by)),
        Funded::Invalid { .. } => panic!("the USDC unit's funding figures are not bound"),
    }
    // The futures account funds its stated buying power: the spot USD and USDC, 104.98 and a
    // fraction, which Coinbase states to the cent.
    let buying_power = buying_power.expect("futures_buying_power, as the venue states it");
    assert!(q(10_498, 100).sub(&buying_power).is_negative() || buying_power == q(10_498, 100));
    assert!(buying_power.sub(&q(105, 1)).is_negative());
    match futures {
        Funded::Admits { left } => assert!(
            left == buying_power,
            "futures fund {}, stated {}",
            format_ratio(&left),
            format_ratio(&buying_power)
        ),
        Funded::Short { by } => panic!("futures short by {}", format_ratio(&by)),
        Funded::Invalid { .. } => panic!("the futures account's funding figures are not bound"),
    }
}

#[test]
fn without_the_futures_accounts_stated_positions_nothing_funds() {
    // Nothing then states what the futures account holds, so nothing bounds what it can call
    // on the spot cash liable for it.
    let records: Vec<Envelope> = records()
        .into_iter()
        .filter(|envelope| {
            !matches!(&envelope.record, Record::Frame { channel, .. } if channel == "rest/cfm_positions")
        })
        .collect();
    let (usdc, futures, _) = funds(&records);
    assert!(matches!(usdc, Funded::Invalid { .. }));
    assert!(matches!(futures, Funded::Invalid { .. }));
}

#[test]
fn a_late_history_page_does_not_invalidate_already_booked_collateral() {
    // All bookings on the first walk predate custody. The spot statement
    // and the first futures statement already reflect those bookings.
    let mut tape = records();
    check_buying_power(&tape, true);

    // Remove the booking instant from one real transfer. It is delivered
    // after statement 250. Only the spot account restates its balance by
    // 498303. The first futures statement can no longer place that debit.
    let mut altered_id = None;
    for envelope in &mut tape {
        let Record::Frame { channel, payload, .. } = &mut envelope.record else { continue };
        if channel != "rest/transactions" {
            continue;
        }
        let mut page: serde_json::Value = serde_json::from_slice(payload).expect("transactions");
        let Some(debit) = page["data"].as_array_mut().expect("transactions").iter_mut().find(|tx| {
            altered_id.as_deref().is_none_or(|id: &str| tx["id"] == id)
                && tx["type"] == "send" && tx["status"] == "completed"
                && tx["amount"]["currency"] == "USDC"
                && tx["amount"]["amount"].as_str()
                    .and_then(|s| exact::decimal::read(s.as_bytes(), exact::decimal::Exponents::None))
                    .is_some_and(|amount| amount.is_negative())
        }) else { continue };
        assert!(debit["created_at"].is_string());
        altered_id = Some(debit["id"].as_str().expect("transfer id").to_owned());
        debit["created_at"] = serde_json::Value::Null;
        *payload = serde_json::to_vec(&page).expect("receipt");
    }
    assert!(altered_id.is_some());
    check_buying_power(&tape, false);
}

fn check_buying_power(tape: &[Envelope], reflected: bool) {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    let funds = |fold: &Fold| {
        let view = fold.view();
        let spot = view.accounts().values().find(|ledger| {
            ledger.origin == "coinbase"
                && ledger.attested_total_cash == Some(q(104_827_161, 1_000_000))
        })?;
        let futures = view
            .accounts()
            .values()
            .find(|ledger| ledger.origin == "coinbase" && ledger.account != spot.account)?;
        let admits = |account: &str, asset| {
            matches!(
                view.check_funded("coinbase", account, asset, &Q::zero()),
                Funded::Admits { .. }
            )
        };
        Some((
            admits(&spot.account, &spot.asset),
            admits(&futures.account, &futures.asset),
        ))
    };
    let mut summaries = 0;
    let mut restated = None;
    let mut opening_usd = None;
    for envelope in tape {
        let summary = matches!(&envelope.record, Record::Frame { channel, .. } if channel == "rest/balance_summary");
        if summary {
            summaries += 1;
        }
        let before = funds(&fold);
        let _ = fold.take(envelope);
        // The law's stepped state is the law over each ledger, after every record.
        if let Err(behind) = fold.view().check_laws() {
            panic!("at record {}: {behind}", envelope.seq.0);
        }
        if reflected && envelope.seq.0 == 9_447 {
            // In the opening reply the USD wallet was updated before a
            // $100 USDC purchase, the USDC wallet immediately after it.
            let view = fold.view();
            let usd = view.accounts().values().find(|ledger| {
                ledger.origin == "coinbase" && ledger.attested_available == Some(q(16_029, 100_000))
            }).expect("spot USD");
            opening_usd = Some(view.check_funded("coinbase", &usd.account, &usd.asset, &Q::zero()));
        }
        if summary && summaries == 2 {
            restated = Some((before, funds(&fold)));
            break;
        }
    }
    if reflected {
        assert!(matches!(opening_usd, Some(Funded::Admits { left }) if left == q(16_029, 100_000)));
    }
    let (before, after) = restated.expect("the second balance summary");
    assert_eq!(before, Some((true, reflected)), "before second futures statement");
    assert!(after == Some((true, true)), "restated, the buying power funds");
}
