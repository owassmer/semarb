//! Kalshi's first fill of the desk's, read under the checked-in declarations from the records
//! Ashburn recorded on tape-20261214T0615Z (ACCEPTANCE B2).
//!
//! The desk bought 1 KXBTCTHRESHOLD-14DEC26-BELOW at 0.20, immediate-or-cancel (client order
//! fc-take-k-20261214T062054Z, Kalshi order 01a27336-28f8-7d55-8674-343ba327c1dd). Kalshi stated
//! the fill on its WebSocket session, and its balance moved from 22.6911 to 22.4799: the 0.20
//! principal and the 0.0112 fee (0.07 x 0.2 x 0.8).
//!
//! The records are the ones the Kalshi and Coinbase account paths read, copied byte for byte
//! from the tape's ledgers through cut 13,000,000: every record that is not a venue frame, every
//! Coinbase frame, the capture.s own and the time authority.s, Kalshi.s account channels, and the catalog pages
//! that name the traded market or its series.
use exact::certificate::Verdict;
use exact::num::{PosMag, Sign, Q};
use intake::Fold;
use tape::record::{decode_body, Envelope};

/// Where the records are kept in the private store (`SEMARB_PRIVATE_EVIDENCE`).
const RECORDS: &str = "tape-20261214T0615Z-cb-kalshi/records.bin";
/// The venue's identity of the desk's taking order.
const ORDER: &str = "01a27336-28f8-7d55-8674-343ba327c1dd";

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

#[test]
fn the_first_kalshi_fill_is_explained_by_its_principal_and_fee_and_the_pool_stays_established() {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    for envelope in &records() {
        let _ = fold.take(envelope);
        // The law's stepped state is the law over each ledger, after every record.
        if let Err(behind) = fold.view().check_cash_laws() {
            panic!("at record {}: {behind}", envelope.seq.0);
        }
    }
    let view = fold.view();
    let (ledger, fill) = view
        .accounts()
        .values()
        .filter(|ledger| ledger.origin == "kalshi")
        .find_map(|ledger| {
            let fill = ledger.fills.values().find(|fill| fill.order_id == ORDER)?;
            Some((ledger, fill))
        })
        .expect("the desk's fill");
    assert!(view.desk_submitted(ledger, ORDER));
    // 22.6911 - 0.20 - 0.0112 = 22.4799, as the venue states it after the fill.
    assert!(ledger.attested_total_cash == Some(q(224_799, 10_000)));
    let posted = |id: String| ledger.postings.get(&id).map(|posting| posting.amount.clone());
    assert!(posted(format!("fill_p:{}", fill.trade_id)) == Some(q(20, 100).neg()));
    assert!(posted(format!("fill_f:{}", fill.trade_id)) == Some(q(112, 10_000).neg()));
    // The principal holds to its declared term, the fee to Kalshi's accumulator, the position
    // the fill moved is posted, and the pool is established after it.
    assert!(ledger.posting_terms.contains_key(&format!("fill_p:{}", fill.trade_id)));
    assert!(matches!(
        view.check_pool_conservation("kalshi", &ledger.account, &ledger.asset),
        Verdict::Established { .. }
    ));
}
