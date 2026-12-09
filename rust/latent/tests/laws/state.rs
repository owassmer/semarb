//! The state's laws: the subject a record moves; bits that do not depend on how records were
//! batched or interleaved, or on where a replay was cut; names that enter by their relations
//! alone; unsaid that is not zero; a set that is one set in any order; an owed record that reaches
//! exactly the subjects of its flow; a universe that is the exact sum of its subjects; the bytes a
//! subject holds; and a record that gives nothing moving only the cut.

use exact::evidence::Reading;
use exact::history::{BookLevel, KeeperEntry, PartiesEntry, VenueEntry, Written};
use exact::name::Party;
use exact::num::Q;
use exact::opt::Opt;
use latent::{Latent, LatentState, Record, Subject, What};

use crate::common::{
    a_view, assignee, bits, every_entry, price, received, records, stamped, stepped, subject_of,
    Entry,
};
use crate::entries;

fn is_role_assigned(written: &Written) -> bool {
    matches!(
        written,
        Written::Parties {
            agreement: _,
            entry: PartiesEntry::RoleAssigned { .. }
        }
    )
}

/// Another party the kernel named: the publisher of the first report.
fn a_publisher(items: &[Entry]) -> Party {
    for item in items {
        if let Written::Publisher {
            party,
            quantity: _,
            entry: _,
        } = &item.occurrence.written
        {
            return party.clone();
        }
    }
    panic!("the entries include a publisher's")
}

fn state_bits(state: &LatentState, subject: &Subject) -> Vec<u32> {
    state
        .subject(subject)
        .expect("the subject has a state")
        .state()
        .iter()
        .map(|v| v.to_bits())
        .collect()
}

#[test]
fn every_entry_moves_the_subject_its_log_is_about() {
    let latent = Latent::new(1);
    let items = every_entry();
    let party = assignee(&items);
    let mut state = LatentState::new();
    let done = latent
        .advance(&mut state, &records(&items, &received("ws"), &party))
        .expect("the entries step");
    assert_eq!(done.what, What::World);
    assert_eq!(done.taken, 28);
    // Three quantities, each as its publisher reports it; the market, which the holder of a power
    // and the venue both write of; the account; the source; the agreement its parties constitute.
    assert_eq!(state.len(), 7);
    assert_eq!(done.moved.len(), 7);
    let market = subject_of(&items[3]);
    assert_eq!(state.subject(&market).expect("kept").records(), 5 + 14);
    let total: u64 = state.subjects().map(|kept| kept.records()).sum();
    assert_eq!(total, 28);
    assert!(
        state.now() == Some(&items[27].stamp.wall_ns),
        "the state's now is not its last record's stamp"
    );
}

/// Stepping a record alone and stepping it among others give the same bits, and so does any
/// interleaving of the subjects that keeps each subject's records in their order.
#[test]
fn bits_do_not_depend_on_batching_or_on_how_subjects_interleave() {
    let latent = Latent::new(1);
    let items = every_entry();
    let party = assignee(&items);
    let flow = received("ws");
    let all = records(&items, &flow, &party);

    let mut together = LatentState::new();
    latent.advance(&mut together, &all).expect("steps");

    let mut alone = LatentState::new();
    for record in &all {
        latent.advance(&mut alone, &[*record]).expect("steps");
    }

    // Each subject's records in their order, the subjects in the reverse of their first record.
    let mut groups: Vec<(Subject, Vec<Record>)> = Vec::new();
    for (item, record) in items.iter().zip(&all) {
        let subject = subject_of(item);
        match groups.iter_mut().find(|(s, _)| *s == subject) {
            Some((_, group)) => group.push(*record),
            None => groups.push((subject, vec![*record])),
        }
    }
    let regrouped: Vec<Record> = groups.into_iter().rev().flat_map(|(_, g)| g).collect();
    let mut interleaved = LatentState::new();
    latent.advance(&mut interleaved, &regrouped).expect("steps");

    assert!(
        bits(&together) == bits(&alone),
        "a lone record gave other bits"
    );
    assert!(
        bits(&together) == bits(&interleaved),
        "another interleaving gave other bits"
    );
}

/// A replay cut in two, with its state carried across the cut, gives the replay whole.
#[test]
fn a_replay_cut_in_two_gives_the_replay_whole() {
    let latent = Latent::new(1);
    let items = every_entry();
    let party = assignee(&items);
    let flow = received("ws");
    let all = records(&items, &flow, &party);
    let mut whole = LatentState::new();
    latent.advance(&mut whole, &all).expect("steps");
    let mut cut = LatentState::new();
    latent.advance(&mut cut, &all[..11]).expect("steps");
    latent.advance(&mut cut, &all[11..]).expect("steps");
    assert!(bits(&whole) == bits(&cut));
}

/// Renaming the listing and its trade changes no bit of the listing's state, and a relation that
/// changes moves it.
#[test]
fn names_enter_by_their_relations_alone() {
    let latent = Latent::new(1);
    let anchor = every_entry();
    let party = assignee(&anchor);
    let flow = received("ws");
    let one = stamped(entries::venue_entries("KXBTC-15M", "tr-99"));
    let other = stamped(entries::venue_entries("KXETH-1H", "tr-7"));
    let first = stepped(&latent, &one, &flow, &party);
    let second = stepped(&latent, &other, &flow, &party);
    assert!(subject_of(&one[0]) != subject_of(&other[0]));
    assert_eq!(
        state_bits(&first, &subject_of(&one[0])),
        state_bits(&second, &subject_of(&other[0])),
        "renaming the listing and its trade moved the listing's state"
    );

    // The control: a role assigned to the party who spoke it, and the same role, the same
    // record, spoken by another.
    let assigned: Vec<Entry> = anchor
        .iter()
        .filter(|item| is_role_assigned(&item.occurrence.written))
        .cloned()
        .collect();
    let speaker = assignee(&anchor);
    let someone_else = a_publisher(&anchor);
    let spoken_by_assignee = stepped(&latent, &assigned, &flow, &speaker);
    let spoken_by_another = stepped(&latent, &assigned, &flow, &someone_else);
    let agreement = subject_of(&assigned[0]);
    assert_ne!(
        state_bits(&spoken_by_assignee, &agreement),
        state_bits(&spoken_by_another, &agreement),
        "who spoke the record did not reach the state"
    );
}

/// A balance the keeper did not state, a balance of zero, and a balance of 154.90 are three
/// states of the account.
#[test]
fn unsaid_is_not_zero() {
    let latent = Latent::new(1);
    let items = every_entry();
    let party = assignee(&items);
    let flow = received("ws");
    let posting = items
        .iter()
        .find(|item| {
            matches!(
                &item.occurrence.written,
                Written::Keeper {
                    account: _,
                    entry: KeeperEntry::Posting { .. }
                }
            )
        })
        .expect("the keeper's entries include a posting")
        .clone();
    let account = subject_of(&posting);
    let mut states = Vec::new();
    for balance in [
        Opt::None,
        Opt::Some { value: Q::zero() },
        Opt::Some {
            value: price(15_490),
        },
    ] {
        let mut item = posting.clone();
        if let Written::Keeper {
            account: _,
            entry: KeeperEntry::Posting {
                resulting_balance, ..
            },
        } = &mut item.occurrence.written
        {
            *resulting_balance = balance;
        }
        let state = stepped(&latent, &[item], &flow, &party);
        states.push(state_bits(&state, &account));
    }
    assert_ne!(states[0], states[1], "a balance not stated entered as zero");
    assert_ne!(states[1], states[2]);
    assert_ne!(states[0], states[2]);
}

/// A side of a book is a set: its levels in either order are one book, and a level of another
/// size is another book.
#[test]
fn a_book_is_one_book_in_any_order() {
    let latent = Latent::new(1);
    let items = every_entry();
    let party = assignee(&items);
    let flow = received("ws");
    let snapshot = items
        .iter()
        .find(|item| {
            matches!(
                &item.occurrence.written,
                Written::Venue {
                    listing: _,
                    entry: VenueEntry::BookSnapshot { .. }
                }
            )
        })
        .expect("the venue's entries include a book")
        .clone();
    let level = |cents: u64, qty: u64| BookLevel {
        price: price(cents),
        qty: Q::from_u64(qty),
    };
    let market = subject_of(&snapshot);
    let mut books = Vec::new();
    // Five levels, so that the order of the sum is not commutativity alone.
    for bids in [
        vec![
            level(54, 100),
            level(53, 40),
            level(52, 75),
            level(51, 10),
            level(50, 300),
        ],
        vec![
            level(52, 75),
            level(50, 300),
            level(54, 100),
            level(51, 10),
            level(53, 40),
        ],
        vec![
            level(54, 100),
            level(53, 40),
            level(52, 75),
            level(51, 11),
            level(50, 300),
        ],
    ] {
        let mut item = snapshot.clone();
        if let Written::Venue {
            listing: _,
            entry: VenueEntry::BookSnapshot { bids: held, .. },
        } = &mut item.occurrence.written
        {
            *held = bids;
        }
        let state = stepped(&latent, &[item], &flow, &party);
        books.push(state_bits(&state, &market));
    }
    assert_eq!(
        books[0], books[1],
        "the order of a book's levels reached the state"
    );
    assert_ne!(
        books[0], books[2],
        "a level of another size did not reach the state"
    );
}

/// A frame not as described on a flow reaches every subject seen on that flow, and no other.
#[test]
fn an_owed_record_reaches_exactly_the_subjects_of_its_flow() {
    let latent = Latent::new(1);
    let items = every_entry();
    let party = assignee(&items);
    let book = received("book");
    let issues = received("issues");
    let (on_book, on_issues): (Vec<Entry>, Vec<Entry>) = items.iter().cloned().partition(|item| {
        !matches!(
            &item.occurrence.written,
            Written::Issuer {
                source: _,
                entry: _
            }
        )
    });
    let mut state = LatentState::new();
    latent
        .advance(&mut state, &records(&on_book, &book, &party))
        .expect("steps");
    latent
        .advance(&mut state, &records(&on_issues, &issues, &party))
        .expect("steps");
    let source = subject_of(&on_issues[0]);
    let before = state_bits(&state, &source);
    let widened = latent
        .widen(&mut state, &book, &Reading::Codec, 3)
        .expect("widens");
    assert_eq!(widened.what, What::Owed);
    assert_eq!(
        widened.widened, 6,
        "the six subjects seen on the book's flow"
    );
    assert_eq!(widened.moved.len(), 6);
    assert_eq!(
        state_bits(&state, &source),
        before,
        "a subject of another flow moved"
    );
    assert_eq!(state.subject(&source).expect("kept").owed(), 0);
    let market = subject_of(&items[3]);
    assert_eq!(state.subject(&market).expect("kept").owed(), 1);
    let quiet = latent
        .widen(&mut state, &received("quiet"), &Reading::Channel, 0)
        .expect("widens");
    assert_eq!(
        quiet.widened, 0,
        "a flow nothing was seen on reached a subject"
    );
}

/// The universe is the exact sum of every subject's contribution, after every step.
#[test]
fn the_universe_is_the_exact_sum_of_its_subjects() {
    let latent = Latent::new(1);
    let items = every_entry();
    let party = assignee(&items);
    let flow = received("ws");
    let mut state = LatentState::new();
    for record in records(&items, &flow, &party) {
        latent.advance(&mut state, &[record]).expect("steps");
        let mut sum = vec![0i64; state.universe().len()];
        for kept in state.subjects() {
            for (total, c) in sum.iter_mut().zip(kept.contribution()) {
                *total += i64::from(*c);
            }
        }
        assert_eq!(sum, state.universe());
    }
    assert!(state.universe().iter().any(|v| *v != 0));
}

/// What the state holds does not grow with the records it takes: the tape is the record of what
/// happened, and the state keeps only what it steps and reads. Every entry taken once, and then
/// again and again, leaves the state holding the bytes it held after the first time.
#[test]
fn the_state_holds_the_same_after_one_record_of_each_subject_as_after_many() {
    let latent = Latent::new(1);
    let items = every_entry();
    let party = assignee(&items);
    let flow = received("ws");
    let all = records(&items, &flow, &party);
    let mut state = LatentState::new();
    latent.advance(&mut state, &all).expect("steps");
    let once = state.heap_bytes();
    for _ in 0..16 {
        latent.advance(&mut state, &all).expect("steps");
    }
    assert!(
        state.heap_bytes() == once,
        "{} bytes after many records against {once} after one",
        state.heap_bytes()
    );
}

/// A record that gives the state nothing moves its cut to the view's, and nothing else.
#[test]
fn a_record_that_gives_nothing_moves_only_the_cut() {
    let latent = Latent::new(1);
    let items = every_entry();
    let party = assignee(&items);
    let mut state = stepped(&latent, &items, &received("ws"), &party);
    let before = bits(&state);
    let view = a_view();
    assert!(state.cut().is_none());
    state.pass(&view);
    assert!(
        state.cut() == Some(view.next()),
        "the state did not take the view's cut"
    );
    assert!(
        bits(&state) == before,
        "a record that gave nothing moved the state"
    );
}

#[test]
fn the_weights_have_one_identity() {
    assert_eq!(Latent::new(1).digest(), Latent::new(1).digest());
    assert_ne!(Latent::new(1).digest(), Latent::new(2).digest());
}
