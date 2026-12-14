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
use tape::record::{decode_body, Envelope, Record, Seq};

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
        if let Err(behind) = fold.view().check_laws() {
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

/// The client id the desk entered the taking order under.
const TAKE: &str = "fc-take-k-20261214T062054Z";
/// The cut of the positions page Kalshi served after the fill, as the tape recorded it.
const PAGE_AFTER_FILL: u64 = 9_543_919;

/// Replace every occurrence of `from` in `bytes` with `to`, of the same length; how many.
fn replace(bytes: &mut [u8], from: &[u8], to: &[u8]) -> usize {
    assert_eq!(from.len(), to.len());
    let mut count = 0;
    let mut at = 0;
    while at + from.len() <= bytes.len() {
        if bytes.get(at..at + from.len()) == Some(from) {
            bytes
                .get_mut(at..at + from.len())
                .expect("in range")
                .copy_from_slice(to);
            count += 1;
            at += from.len();
        } else {
            at += 1;
        }
    }
    count
}

fn fold(records: &[Envelope]) -> Fold {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    for envelope in records {
        let _ = fold.take(envelope);
        if let Err(behind) = fold.view().check_laws() {
            panic!("at record {}: {behind}", envelope.seq.0);
        }
    }
    fold
}

fn positions_established(fold: &Fold) -> bool {
    let view = fold.view();
    let account = view
        .accounts()
        .values()
        .find(|ledger| ledger.origin == "kalshi")
        .map(|ledger| ledger.account.clone())
        .expect("the Kalshi account");
    matches!(
        view.check_account_positions("kalshi", &account),
        Verdict::Established { .. }
    )
}

/// The recorded tape with the positions page Kalshi served after the fill also delivered right
/// after the desk's intent, before the venue stated the fill, with `alter` applied to that
/// early copy's bytes. A counterfactual on the recorded bytes.
fn with_an_early_page(alter: impl Fn(&mut Vec<u8>)) -> Vec<Envelope> {
    let mut records = records();
    let intent = records
        .iter()
        .position(|envelope| {
            matches!(
                &envelope.record,
                Record::OrderIntent { client_order_id, .. } if client_order_id == TAKE
            )
        })
        .expect("the desk's intent");
    let page = records
        .iter()
        .find(|envelope| envelope.seq.0 == PAGE_AFTER_FILL)
        .expect("the positions page after the fill")
        .clone();
    assert!(matches!(
        &page.record,
        Record::Frame { origin, channel, .. } if origin == "kalshi" && channel == "rest/positions"
    ));
    // A page is read only as the reply to the request capture recorded for it: the request
    // that page answered goes with it.
    let contains = |payload: &[u8], needle: &[u8]| {
        (0..payload.len())
            .any(|at| payload.get(at..at + needle.len()) == Some(needle))
    };
    let request = records
        .iter()
        .rev()
        .find(|envelope| {
            envelope.seq.0 < PAGE_AFTER_FILL
                && matches!(
                    &envelope.record,
                    Record::Frame { origin, channel, payload, .. }
                        if origin == "capture"
                            && channel == "history/request"
                            && contains(payload, br#""channel":"rest/positions""#)
                            && contains(payload, br#""origin":"kalshi""#)
                )
        })
        .expect("the request the page answered")
        .clone();
    let early = records[intent].seq.0 + 1;
    assert!(records[intent + 1].seq.0 > early + 1, "two unused cuts after the intent");
    let stamp = records[intent].stamp;
    // The early request is a walk of its own: under the recorded walk's id the page the tape
    // recorded would be read as that walk delivered again.
    let mut early_request = request.record;
    if let Record::Frame { payload, .. } = &mut early_request {
        let renamed = replace(payload, br#""walk_id":"kalshi:"#, br#""walk_id":"sooner:"#);
        assert_eq!(renamed, 1, "the request's walk id");
    }
    let mut early_page = page.record;
    if let Record::Frame { payload, .. } = &mut early_page {
        alter(payload);
    }
    records.insert(
        intent + 1,
        Envelope {
            seq: Seq(early),
            stamp,
            record: early_request,
        },
    );
    records.insert(
        intent + 2,
        Envelope {
            seq: Seq(early + 1),
            stamp,
            record: early_page,
        },
    );
    records
}

fn through_the_fill(records: &[Envelope]) -> Vec<Envelope> {
    records
        .iter()
        .filter(|envelope| envelope.seq.0 < PAGE_AFTER_FILL)
        .cloned()
        .collect()
}

#[test]
fn an_inventory_served_ahead_of_the_fills_posting_is_pending_until_the_next_one() {
    // The page as Kalshi served it after the fill, delivered early: that inventory holds a
    // contract no posting received before it explains, so the positions are pending; the
    // posting then arrives, and the page as the tape recorded it, received after the posting,
    // is the opening's inventory plus that posting.
    let records = with_an_early_page(|_| {});
    let pending = fold(&through_the_fill(&records));
    assert!(
        !positions_established(&pending),
        "an inventory ahead of its posting leaves the positions pending"
    );
    let resolved = fold(&records);
    assert!(
        positions_established(&resolved),
        "the next inventory is the opening's plus the posting received before it"
    );
    // The early inventory was the opening's plus the postings received while it stood: the
    // venue stated nothing the postings never explained.
    assert!(resolved.view().never_explained().is_empty());
    // As the tape recorded it, with no early page, nothing was ever pending on this account.
    let recorded = fold(&self::records());
    assert!(positions_established(&recorded));
    assert!(recorded.view().never_explained().is_empty());
}

#[test]
fn an_inventory_no_posting_ever_explains_stays_named_once_a_later_one_is_explained() {
    // The early page states three contracts where the venue's own states one: no posting the
    // venue ever served gives that inventory. The positions are pending at it. The page the
    // tape recorded, after the fill's posting, is explained, and the account is established
    // again; the inventory nothing explained is not forgotten.
    let records = with_an_early_page(|payload| {
        let altered = replace(
            payload,
            br#""position_fp":"1.00""#,
            br#""position_fp":"3.00""#,
        );
        assert!(altered >= 1, "the traded market's position on the page");
    });
    let early = records
        .iter()
        .position(|envelope| {
            matches!(
                &envelope.record,
                Record::OrderIntent { client_order_id, .. } if client_order_id == TAKE
            )
        })
        .map(|intent| records[intent + 2].seq.0)
        .expect("the early page");
    assert!(!positions_established(&fold(&through_the_fill(&records))));
    let resolved = fold(&records);
    assert!(positions_established(&resolved));
    let never = resolved.view().never_explained();
    assert!(
        never
            .iter()
            .any(|(origin, _, asset, cut)| origin == "kalshi" && asset.is_none() && *cut == early),
        "the inventory no posting explained is named by its cut"
    );
}
