//! What capture tells of a pool the moment its state changes (`capture::pools::PoolWatch`), on
//! the records Ashburn recorded on tape-20261214T0436Z around the desk's first IBKR fill (the
//! same records as intake/tests/ibkr_first_fill.rs: every non-frame record and every IBKR frame
//! but its recorded venue/terms declaration and other contracts' contract data, through cut
//! 5,300,000), folded under the checked-in declarations, each step's transition handed to the
//! watch as the applier hands it.
use capture::pools::PoolWatch;
use codec::order_wire::format_ratio;
use exact::num::{PosMag, Sign, Q};
use intake::Fold;
use serde_json::Value;
use tape::record::{decode_body, Envelope, Record};

const RECORDS: &str = "tape-20261214T0436Z-ibkr-account/records.bin";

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

/// Every line the watch tells over the records, in order.
fn told(records: &[Envelope]) -> Vec<Value> {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    let mut watch = PoolWatch::default();
    let mut lines = Vec::new();
    for envelope in records {
        let outcome = fold.take(envelope);
        lines.extend(watch.after(fold.view(), &outcome.transition, true));
    }
    lines
}

fn ibkr(lines: &[Value]) -> Vec<&Value> {
    lines
        .iter()
        .filter(|line| line["origin"] == "ibkr")
        .collect()
}

fn q(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
}

#[test]
fn the_pool_is_told_funding_from_its_opening_and_the_fill_changes_nothing_told() {
    let lines = told(&records());
    let ibkr = ibkr(&lines);
    let last = ibkr.last().expect("the IBKR pool is told");
    assert_eq!(last["now"]["fundable"], true);
    assert_eq!(last["now"]["cause"], Value::Null);
    // It stops funding once before the fill, and is told why: the Flex statement brings two
    // deposits booked before custody, which nothing places until the desk's clock is measured
    // against UTC. The first clock reading places them within the opening and it funds again.
    let stopped: Vec<&&Value> = ibkr
        .iter()
        .filter(|line| line["now"]["fundable"] == false && line["was"]["fundable"] == true)
        .collect();
    assert_eq!(stopped.len(), 1);
    assert_eq!(
        stopped[0]["now"]["cause"]["no_opening"]["unplaced"]
            .as_array()
            .expect("the postings nothing places")
            .len(),
        2
    );
    // Once it funds again, nothing after it is told: the fill, its postings and the totals
    // after it leave its state as it was.
    let funds_from = ibkr
        .iter()
        .rposition(|line| line["now"]["fundable"] == true)
        .expect("the pool comes to fund");
    assert_eq!(funds_from + 1, ibkr.len());
    assert!(stopped[0]["cut"].as_u64().expect("a cut") < last["cut"].as_u64().expect("a cut"));
    assert!(last["cut"].as_u64().expect("a cut") < 4_473_335);
}

#[test]
fn a_total_the_postings_do_not_explain_is_told_with_its_figures_the_moment_it_arrives() {
    let mut records = records();
    for envelope in &mut records {
        let Record::Frame { origin, payload, .. } = &mut envelope.record else {
            continue;
        };
        if origin != "ibkr" {
            continue;
        }
        let mut at = 0;
        while at + 5 <= payload.len() {
            if payload.get(at..at + 5) == Some(b"58.43".as_slice()) {
                payload
                    .get_mut(at..at + 5)
                    .expect("in range")
                    .copy_from_slice(b"58.42");
                at += 5;
            } else {
                at += 1;
            }
        }
    }
    let lines = told(&records);
    let stopped = ibkr(&lines)
        .into_iter()
        .find(|line| !line["now"]["cause"]["unexplained_total"].is_null())
        .expect("the pool is told the total it cannot explain");
    assert_eq!(stopped["was"]["fundable"], true);
    assert_eq!(stopped["now"]["fundable"], false);
    assert_eq!(stopped["cut"], 4_491_192);
    assert_eq!(stopped["now"]["cause"]["unexplained_total"], 4_491_192);
    let figures = &stopped["figures"]["cause"];
    assert_eq!(figures["previous"], format_ratio(&q(59, 1)));
    assert_eq!(figures["expected"], format_ratio(&q(5843, 100)));
    assert_eq!(figures["stated"], format_ratio(&q(5842, 100)));
    assert_eq!(figures["difference"], format_ratio(&q(1, 100).neg()));
    assert_eq!(figures["postings"].as_array().expect("the postings between").len(), 2);
}

#[test]
fn an_unexplained_total_that_later_resolves_stays_named_when_the_pool_funds_again() {
    // Only the first post-fill balance (cut 4,491,192) is a cent off; the next balance (cut
    // 5,207,087) is the real 58.43. The watch tells the pool stopping at 4,491,192, then funding
    // again at 5,207,087 with 4,491,192 named in `never_explained.cash`.
    let mut records = records();
    let mut altered = 0;
    for envelope in &mut records {
        if envelope.seq.0 != 4_491_192 {
            continue;
        }
        let Record::Frame { origin, payload, .. } = &mut envelope.record else {
            continue;
        };
        if origin != "ibkr" {
            continue;
        }
        let mut at = 0;
        while at + 5 <= payload.len() {
            if payload.get(at..at + 5) == Some(b"58.43".as_slice()) {
                payload
                    .get_mut(at..at + 5)
                    .expect("in range")
                    .copy_from_slice(b"58.42");
                altered += 1;
                at += 5;
            } else {
                at += 1;
            }
        }
    }
    assert!(altered > 0, "the first post-fill total at 4,491,192");
    let lines = told(&records);
    let ibkr = ibkr(&lines);
    let stopped = ibkr
        .iter()
        .find(|line| !line["now"]["cause"]["unexplained_total"].is_null())
        .expect("pending at the unexplained total");
    assert_eq!(stopped["cut"], 4_491_192);
    assert_eq!(stopped["now"]["fundable"], false);
    let resumed = ibkr.last().expect("the pool resolves at the next total");
    assert_eq!(resumed["now"]["fundable"], true);
    assert_eq!(resumed["now"]["cause"], Value::Null);
    assert_eq!(resumed["now"]["never_explained"]["cash"], serde_json::json!([4_491_192]));
    assert_eq!(resumed["now"]["never_explained"]["positions"], serde_json::json!([]));
}
