//! A Flex statement's closing cash and positions are that period's, not the account's now
//! (ACCEPTANCE B2), on the records Ashburn recorded on tape-20261214T0615Z.
//!
//! The tape began after the desk's first IBKR fill. TWS states the account's total as 58.43 from
//! cut 1,919 and its position of 1 NHS_1226_790000_YES. At cut 24,753 the Flex statement arrives,
//! generated on 13 December for the period through 11 December, stating that period's ending
//! cash, 59.00, and no open position: the account as it stood before the fill. Read as the
//! account's balance and inventory now, they were a later total and a later inventory that no
//! posting explains, and the pool stayed pending for the whole tape.
//!
//! The records are the IBKR account's, the capture's own and the time authority's, copied byte
//! for byte from the tape's ledgers through cut 13,000,000 (IBKR's recorded venue/terms and other
//! contracts' contract data left out), folded under the checked-in declarations.
use codec::order_wire::format_ratio;
use exact::certificate::Verdict;
use exact::funding::Funded;
use exact::num::{PosMag, Sign, Q};
use intake::Fold;
use tape::record::{decode_body, Envelope, Record};

const RECORDS: &str = "tape-20261214T0615Z-ibkr-account/records.bin";
/// The order resting from the tape before, by its client id.
const RESTING: &str = "fc-rest-20261214T043803Z";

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

/// Whether `needle` occurs in `bytes`.
fn contains(bytes: &[u8], needle: &[u8]) -> bool {
    let Some(last) = bytes.len().checked_sub(needle.len()) else {
        return false;
    };
    (0..=last).any(|at| bytes.get(at..at + needle.len()) == Some(needle))
}

#[test]
fn a_period_statements_closing_cash_is_no_later_total_of_the_account() {
    let records = records();
    // The statement is on the tape, stating the period's ending cash.
    assert!(records.iter().any(|envelope| matches!(
        &envelope.record,
        Record::Frame { channel, payload, .. }
            if channel == "flex/statement" && contains(payload, b"endingCash=\"59\"")
    )));
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    for envelope in &records {
        let _ = fold.take(envelope);
        // The law's stepped state is the law over each ledger, after every record.
        if let Err(behind) = fold.view().check_laws() {
            panic!("at record {}: {behind}", envelope.seq.0);
        }
    }
    let view = fold.view();
    let ledger = view
        .accounts()
        .values()
        .find(|ledger| {
            ledger.origin == "ibkr"
                && ledger.orders.values().any(|order| order.client_order_id == RESTING)
        })
        .expect("the account the resting order is in");
    // Flex identifies the legal entity and its period, independently
    // of TWS's later cash observations.
    let statement = view.statement(ledger).expect("retained Flex identity");
    assert_eq!((statement.entity, statement.opened, statement.through),
        ("IBLLC-US", "20261204", "20261211"));
    assert!(records.iter().any(|env| env.seq.0 == statement.cut &&
        matches!(&env.record, Record::Frame { channel, .. } if channel == "flex/statement")));
    assert!(!ledger.cash_attestations.contains_key(&statement.cut));

    let mut corrupted = fold.folded().clone();
    let scope = view::state::keeper::statement_identity(&ledger.account);
    let mut params = view.account_term_params(&ledger.origin, &ledger.account, &scope)
        .expect("account identity terms").to_vec();
    let digest = params.iter_mut().find(|p| p.quantity.id().code() == b"statement").expect("digest");
    digest.value = exact::schema::ParamValue::Quantity {
        quantity: exact::name::Quantity::of(exact::name::Scoped::of(b"value", &[b'0'; 64])),
    };
    let last = records.last().expect("last receipt");
    corrupted.apply(last.seq.0 + 1, view::Stamp {
        wall_ns: last.stamp.wall_ns,
        monotonic_ns: last.stamp.monotonic_ns,
    }, &view::Event::AccountTerms {
        replace_scope: true, origin: ledger.origin.clone(), account: ledger.account.clone(),
        scope, params,
    });
    assert!(corrupted.view.statement(ledger).is_none());
    assert!(corrupted.view.check_pool_conservation(&ledger.origin, &ledger.account, &ledger.asset)
        == view.check_pool_conservation(&ledger.origin, &ledger.account, &ledger.asset));

    // Every total stated of the account since custody is the session's.
    assert!(ledger
        .cash_attestations
        .values()
        .all(|attested| attested.total_cash == q(5843, 100)));
    assert_eq!(view.opening(ledger), Some(1_919));
    assert!(matches!(
        view.check_pool_conservation("ibkr", &ledger.account, &ledger.asset),
        Verdict::Established { .. }
    ));
    let reserved = view
        .open_reserves()
        .values()
        .filter(|reserve| reserve.origin == "ibkr" && reserve.account == ledger.account)
        .fold(Q::zero(), |sum, reserve| sum.add(&reserve.worst_debit));
    let expected = q(5843, 100).sub(&reserved);
    match view.check_funded("ibkr", &ledger.account, &ledger.asset, &Q::zero()) {
        Funded::Admits { left } => assert!(
            left == expected,
            "funds {}, expected {}",
            format_ratio(&left),
            format_ratio(&expected)
        ),
        Funded::Short { by } => panic!("reserves exceed cash by {}", format_ratio(&by)),
        Funded::Invalid { .. } => panic!("the pool's funding figures are not bound"),
    }
}

#[test]
fn a_flex_trade_for_a_pre_opening_execution_stays_before_the_opening_and_leaves_the_pool_established()
{
    let mut records = records();
    let last = records.last().expect("at least one record");
    // Tape 0615Z opened at 06:15 UTC (58.43), after the 04:38:04 UTC (23:38:04 EST Dec 13) fill.
    // A day-2 Flex statement reporting that pre-opening fill by `ibExecID` must place both its
    // principal and commission before the opening without demanding TWS ExecutionDetails for a
    // pre-inception trade.
    let day_two_flex = Envelope {
        seq: tape::record::Seq(last.seq.0 + 1),
        stamp: last.stamp,
        record: Record::Frame {
            stream_id: 99,
            origin: "ibkr".to_owned(),
            channel: "flex/statement".to_owned(),
            account: String::new(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload: br#"<FlexQueryResponse queryName="Ledger" type="AF"><FlexStatements count="1"><FlexStatement accountId="U30490765" fromDate="20260101" toDate="20261214" period="YearToDate" whenGenerated="20261214;120000"><AccountInformation dateOpened="20261204" accountId="U30490765" currency="USD" ibEntity="IBLLC-US" /><CashReport><CashReportCurrency accountId="U30490765" currency="BASE_SUMMARY" levelOfDetail="BaseCurrency" startingCash="0" endingCash="58.43" /></CashReport><OpenPositions /><Trades><Trade accountId="U30490765" currency="USD" symbol="NHS 261204C00790000" tradeID="9000001" ibExecID="000187fc.6b1f22e4.01.01" dateTime="20261213;233804" buySell="BUY" quantity="1" tradePrice="0.56" proceeds="-0.56" taxes="0" ibCommission="-0.01" ibCommissionCurrency="USD" netCash="-0.57" levelOfDetail="EXECUTION" /></Trades><CashTransactions><CashTransaction dateTime="20261204;230919" type="Deposits/Withdrawals" amount="10" currency="USD" accountId="U30490765" transactionID="44698300649" /><CashTransaction dateTime="20261204;232056" type="Deposits/Withdrawals" amount="49" currency="USD" accountId="U30490765" transactionID="44700162376" /></CashTransactions></FlexStatement></FlexStatements></FlexQueryResponse>"#.to_vec(),
        },
    };
    records.push(day_two_flex);
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    for envelope in &records {
        let _ = fold.take(envelope);
        if let Err(behind) = fold.view().check_laws() {
            panic!("at record {}: {behind}", envelope.seq.0);
        }
    }
    let view = fold.view();
    let ledger = view
        .accounts()
        .values()
        .find(|ledger| {
            ledger.origin == "ibkr"
                && ledger
                    .orders
                    .values()
                    .any(|order| order.client_order_id == RESTING)
        })
        .expect("the account the resting order is in");
    assert!(ledger.conflicts.is_empty(), "conflicts: {:?}", ledger.conflicts);
    assert_eq!(view.opening(ledger), Some(1_919));
    assert!(matches!(
        view.check_pool_conservation("ibkr", &ledger.account, &ledger.asset),
        Verdict::Established { .. }
    ));
    let reserved = view
        .open_reserves()
        .values()
        .filter(|reserve| reserve.origin == "ibkr" && reserve.account == ledger.account)
        .fold(Q::zero(), |sum, reserve| sum.add(&reserve.worst_debit));
    let expected = q(5843, 100).sub(&reserved);
    assert!(matches!(
        view.check_funded("ibkr", &ledger.account, &ledger.asset, &Q::zero()),
        Funded::Admits { left } if left == expected
    ));
}
