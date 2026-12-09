//! The read's laws: a whole law in exact numbers, a part of the whole kept as the interval it is;
//! a read that refuses a state behind the view; the same law alone and in a batch; names that
//! enter by their relations alone; the reports of what a listing's terms name reaching its read
//! through those relations; terms that enter whole and as a set; time reaching a read through its
//! now; a branch that is the record it describes; and weights that are their bytes.

use exact::establish::Given;
use exact::history::{FixBasis, Written};
use exact::name::{Agreement, Quantity};
use exact::num::{Cmp, Mag, PosMag, PosQ, Q};
use exact::view::View;
use latent::{Branch, Latent, LatentState, Paid, Payout, PayoutLaw, Reading, Refused, Subject};

use crate::common::{a_view, assignee, bits, every_entry, received, stamped, stepped, Entry};
use crate::entries;

const BASES: [FixBasis; 3] = [FixBasis::Nominal, FixBasis::Fallback, FixBasis::Review];
const PAID: [Paid; 3] = [Paid::Nothing, Paid::Part, Paid::Whole];

/// The listing a venue's entries are of.
fn listing_of(items: &[Entry]) -> Agreement {
    for item in items {
        if let Written::Venue { listing, entry: _ } = &item.occurrence.written {
            return listing.clone();
        }
    }
    panic!("the entries include a venue's")
}

/// The quantity a publisher's entries report.
fn quantity_of(items: &[Entry]) -> Quantity {
    for item in items {
        if let Written::Publisher {
            party: _,
            quantity,
            entry: _,
        } = &item.occurrence.written
        {
            return quantity.clone();
        }
    }
    panic!("the entries include a publisher's")
}

fn ratio(numer: u64, denom: u64) -> PosQ {
    PosQ::of(
        PosMag::from_u64(numer).expect("a numerator that is not zero"),
        PosMag::from_u64(denom).expect("a denominator that is not zero"),
    )
}

/// A dollar a contract: the whole a PMUS or Kalshi contract pays.
fn dollar() -> PosQ {
    ratio(1, 1)
}

fn ask(listing: &Agreement) -> Payout {
    Payout {
        listing: listing.clone(),
        whole: dollar(),
        branch: None,
    }
}

fn on(listing: &Agreement, quantity: &Quantity, percent: u64, after_ns: u64) -> Payout {
    Payout {
        branch: Some(Branch {
            quantity: quantity.clone(),
            ratio: ratio(percent, 100),
            after_ns: Mag::from_u64(after_ns),
        }),
        ..ask(listing)
    }
}

fn read(
    latent: &Latent,
    state: &LatentState,
    view: &View,
    question: &Payout,
) -> Reading<Payout, PayoutLaw> {
    latent
        .payout(state, view, question)
        .expect("the question reads")
}

/// A state stepped through these entries, standing at a view's cut.
fn at_cut(latent: &Latent, items: &[Entry]) -> (LatentState, View) {
    at_terms(latent, items, a_view())
}

fn at_terms(latent: &Latent, items: &[Entry], view: View) -> (LatentState, View) {
    let party = assignee(&every_entry());
    let mut state = stepped(latent, items, &received("ws"), &party);
    state.pass(&view);
    (state, view)
}

/// The market every entry of the kernel's tables is of, stepped, at a view's cut.
fn the_market(latent: &Latent) -> (LatentState, View, Agreement) {
    let items = every_entry();
    let (state, view) = at_cut(latent, &items);
    (state, view, listing_of(&items))
}

/// A listing's terms, naming the quantity it settles on, and one publisher's report of a
/// quantity, then any entries more, a second apart.
fn settling(
    latent: &Latent,
    named: &str,
    reported: &str,
    expiry: &str,
    expiry_first: bool,
    more: Vec<Given>,
) -> (LatentState, View, Agreement) {
    let mut given = entries::terms("KXBTC-15M", named, expiry, expiry_first);
    given.extend(entries::report_at(
        "coinbase",
        reported,
        "90135.25",
        "1798070400",
    ));
    given.extend(more);
    let items = stamped(given);
    let view = entries::terms_view("KXBTC-15M", named, expiry, expiry_first);
    let (state, view) = at_terms(latent, &items, view);
    (state, view, listing_of(&items))
}

/// A read gives one whole law in exact numbers, a part of the whole kept as the interval it is,
/// with what it rests on.
#[test]
fn a_read_gives_one_whole_law_in_exact_numbers() {
    let latent = Latent::new(1);
    let (state, view, listing) = the_market(&latent);
    let reading = read(&latent, &state, &view, &ask(&listing));
    let law = &reading.answer;
    let mut total = Q::zero();
    for basis in BASES {
        for paid in PAID {
            let p = law.p(basis, paid);
            assert!(!p.is_negative());
            total = total.add(p);
        }
    }
    assert!(total == Q::one(), "the law is not a law");
    let mut by_paid = Q::zero();
    for paid in PAID {
        by_paid = by_paid.add(&law.paid(paid));
    }
    let mut by_basis = Q::zero();
    for basis in BASES {
        by_basis = by_basis.add(&law.basis(basis));
    }
    assert!(by_paid == Q::one() && by_basis == Q::one());
    let (least, most) = law.expected_bounds();
    assert!(!least.is_negative());
    assert!(most.compare(&Q::one()) != Cmp::Greater);
    assert!(
        least.compare(&most) == Cmp::Less,
        "a part of the whole was read as a point"
    );

    let evidence = &reading.evidence;
    assert!(evidence.cut == *view.next());
    assert!(evidence.weights == *latent.digest());
    assert!(evidence.fitted_through.is_none());
    assert!(evidence.fused == vec![Subject::Agreement(listing)]);
    assert!(evidence.universe == u64::try_from(state.len()).expect("a count"));
    assert!(evidence.branched.is_empty());
}

/// A state that has not stepped through every record the view took is refused, and the same
/// state at the view's cut reads.
#[test]
fn a_read_refuses_a_state_behind_the_view() {
    let latent = Latent::new(1);
    let items = every_entry();
    let party = assignee(&items);
    let mut state = stepped(&latent, &items, &received("ws"), &party);
    let view = a_view();
    let listing = listing_of(&items);
    match latent.payout(&state, &view, &ask(&listing)) {
        Err(Refused::Behind {
            state: None,
            view: _,
        }) => {}
        Err(other) => panic!("refused for another reason: {other}"),
        Ok(_) => panic!("a state behind the view was read"),
    }
    state.pass(&view);
    assert!(latent.payout(&state, &view, &ask(&listing)).is_ok());
}

/// A read gives the same law alone, again, and in a batch, at any place in it: a listing whose
/// terms are two members and whose one report is a lone member when it is read alone.
#[test]
fn a_read_alone_and_in_a_batch_give_the_same_law() {
    let latent = Latent::new(1);
    let (state, view, listing) = settling(
        &latent,
        "BTC-USD",
        "BTC-USD",
        "1798071300",
        false,
        Vec::new(),
    );
    let asked = ask(&listing);
    let alone = read(&latent, &state, &view, &asked);
    assert!(alone.answer == read(&latent, &state, &view, &asked).answer);
    let tenth = Payout {
        whole: ratio(1, 10),
        ..ask(&listing)
    };
    let unseen = ask(&listing_of(&stamped(entries::venue_entries(
        "KXETH-1H", "tr-7",
    ))));
    let batch = latent
        .payouts(&state, &view, &[tenth, asked, unseen])
        .expect("the questions read");
    assert_eq!(batch.len(), 3);
    assert!(
        batch[1].answer == alone.answer,
        "a read gave another law beside others"
    );
    assert!(batch[0].answer != batch[1].answer);
    assert!(batch[2].answer != batch[1].answer);
}

/// Renaming the listing and its trade changes no read of it, and another whole does.
#[test]
fn renaming_moves_no_read() {
    let latent = Latent::new(1);
    let one = stamped(entries::venue_entries("KXBTC-15M", "tr-99"));
    let other = stamped(entries::venue_entries("KXETH-1H", "tr-7"));
    let (first, first_view) = at_cut(&latent, &one);
    let (second, second_view) = at_cut(&latent, &other);
    let (named, renamed) = (listing_of(&one), listing_of(&other));
    assert!(named != renamed);
    let read_named = read(&latent, &first, &first_view, &ask(&named));
    assert!(
        read_named.answer == read(&latent, &second, &second_view, &ask(&renamed)).answer,
        "renaming the listing moved its read"
    );
    let tenth = Payout {
        whole: ratio(1, 10),
        ..ask(&named)
    };
    assert!(read_named.answer != read(&latent, &first, &first_view, &tenth).answer);
}

/// A listing's read meets every report of the quantity its terms name, and no other: the same
/// report, with terms that name another quantity, is another read, though the step saw the same
/// records; and the quantity renamed everywhere is the same read.
#[test]
fn a_read_fuses_the_reports_of_what_its_terms_name() {
    let latent = Latent::new(1);
    let state_of = |named: &str, reported: &str| {
        settling(&latent, named, reported, "1798071300", false, Vec::new())
    };
    let (related, related_view, listing) = state_of("BTC-USD", "BTC-USD");
    let (unrelated, unrelated_view, _) = state_of("ETH-USD", "BTC-USD");
    let (renamed, renamed_view, _) = state_of("XBT", "XBT");

    // What the step saw is the same in both: the quantity the terms name enters the step by its
    // relations alone, and it is the subject of neither record.
    assert!(bits(&related) == bits(&unrelated));

    let fused = read(&latent, &related, &related_view, &ask(&listing));
    let alone = read(&latent, &unrelated, &unrelated_view, &ask(&listing));
    assert_eq!(
        fused.evidence.fused.len(),
        2,
        "the report the terms name was not fused"
    );
    assert_eq!(
        alone.evidence.fused.len(),
        1,
        "a report the terms do not name was fused"
    );
    assert!(
        fused.answer != alone.answer,
        "the report of what the terms name did not reach the read"
    );
    assert!(
        fused.answer == read(&latent, &renamed, &renamed_view, &ask(&listing)).answer,
        "renaming the quantity everywhere moved the read"
    );
}

/// A listing's terms enter whole and as a set: stated in either order they are one state and one
/// read, and terms that fix at another instant are another read.
#[test]
fn a_listing_s_terms_enter_whole_and_as_a_set() {
    let latent = Latent::new(1);
    let state_of = |expiry: &str, expiry_first: bool| {
        settling(
            &latent,
            "BTC-USD",
            "BTC-USD",
            expiry,
            expiry_first,
            Vec::new(),
        )
    };
    let (in_order, in_order_view, listing) = state_of("1798071300", false);
    let (reordered, reordered_view, _) = state_of("1798071300", true);
    let (later, later_view, _) = state_of("1798074900", false);
    assert!(
        bits(&in_order) == bits(&reordered),
        "the order of the terms reached the state"
    );
    let first = read(&latent, &in_order, &in_order_view, &ask(&listing));
    assert!(
        first.answer == read(&latent, &reordered, &reordered_view, &ask(&listing)).answer,
        "the order of the terms reached the read"
    );
    assert!(
        first.answer != read(&latent, &later, &later_view, &ask(&listing)).answer,
        "the instant the terms fix at did not reach the read"
    );
}

/// Time reaches a read through its now: a branch on a quantity the listing's terms do not name
/// moves no report, and after no time it is the read without it; a minute later it is another.
#[test]
fn time_reaches_the_read_and_a_branch_elsewhere_moves_nothing() {
    let latent = Latent::new(1);
    let (state, view, listing) = settling(
        &latent,
        "BTC-USD",
        "BTC-USD",
        "1798071300",
        false,
        Vec::new(),
    );
    let elsewhere = quantity_of(&stamped(entries::report_at(
        "coinbase",
        "ETH-USD",
        "3100.5",
        "1798070400",
    )));
    let plain = read(&latent, &state, &view, &ask(&listing));
    let still = read(&latent, &state, &view, &on(&listing, &elsewhere, 102, 0));
    assert!(still.evidence.branched.is_empty());
    assert!(
        still.answer == plain.answer,
        "a branch on another quantity moved the read"
    );
    let a_minute = read(
        &latent,
        &state,
        &view,
        &on(&listing, &elsewhere, 102, 60_000_000_000),
    );
    assert!(
        a_minute.answer != plain.answer,
        "a minute did not reach the read"
    );
}

/// A branch is the record it describes: a read on a branch is, bit for bit, the read of the state
/// that took that record, and another ratio is another read.
#[test]
fn a_branch_is_the_record_it_describes() {
    let latent = Latent::new(1);
    let (state, view, listing) = settling(
        &latent,
        "BTC-USD",
        "BTC-USD",
        "1798071300",
        false,
        Vec::new(),
    );
    let quantity = quantity_of(&stamped(entries::report_at(
        "coinbase",
        "BTC-USD",
        "90135.25",
        "1798070400",
    )));
    let up = read(
        &latent,
        &state,
        &view,
        &on(&listing, &quantity, 102, 1_000_000_000),
    );
    assert_eq!(up.evidence.branched.len(), 1);

    // The record the branch describes, taken: the same report a second later, at 102 hundredths
    // of its value, its instant a second later too.
    let (taken, taken_view, _) = settling(
        &latent,
        "BTC-USD",
        "BTC-USD",
        "1798071300",
        false,
        entries::report_at("coinbase", "BTC-USD", "91937.955", "1798070401"),
    );
    assert!(
        up.answer == read(&latent, &taken, &taken_view, &ask(&listing)).answer,
        "a branch gave another read than the record it describes"
    );

    let down = read(
        &latent,
        &state,
        &view,
        &on(&listing, &quantity, 98, 1_000_000_000),
    );
    assert!(
        up.answer != down.answer,
        "the branch's value did not reach the read"
    );
    assert!(up.answer != read(&latent, &state, &view, &ask(&listing)).answer);
}

/// The weights are their bytes: read back, they are the same weights, with the same identity and
/// the same reads; one bit of one weight changed is other weights; bytes cut short or run long are
/// no weights.
#[test]
fn the_weights_are_their_bytes() {
    let latent = Latent::new(3);
    let bytes = latent.to_bytes().expect("the weights have bytes");
    let back = Latent::from_bytes(&bytes).expect("the bytes are weights");
    assert!(back.digest() == latent.digest());
    assert!(back.fitted_through().is_none());
    let (state, view, listing) = the_market(&latent);
    assert!(
        read(&latent, &state, &view, &ask(&listing)).answer
            == read(&back, &state, &view, &ask(&listing)).answer
    );

    // The lowest byte of the hundredth number of the first tensor: after the heading (22 bytes),
    // its rank and its three lengths (8 bytes each), and 100 numbers of 4 bytes.
    let mut changed = bytes.clone();
    changed[22 + 8 + 3 * 8 + 4 * 100] ^= 1;
    let other = Latent::from_bytes(&changed).expect("still weights");
    assert!(other.digest() != latent.digest());
    assert!(Latent::from_bytes(&bytes[..bytes.len() - 1]).is_err());
    let mut longer = bytes;
    longer.push(0);
    assert!(Latent::from_bytes(&longer).is_err());
}
