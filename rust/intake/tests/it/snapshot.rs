//! The fold's snapshot on a recorded tape.
//!
//! A publisher resumed from its snapshot at a cut ([`Publisher::resume`]) must publish what the
//! publisher that wrote the snapshot would have published: the same chain at every later step,
//! and the same whole state when both reach the same receipt.
//!
//! The snapshots are written as capture writes them: the session decodes on a stage of its own,
//! and a follower writes each snapshot from its own view and the fold's carried state with the
//! stage's session ([`intake::bus::snapshot_of`], [`Fold::carried_with`]). The resumed publisher
//! decodes in-line, and its own snapshot must be those bytes.
//!
//! The tape is the start of the Ashburn operating tape of 13 Dec's first two runs, as recorded
//! (`tests/common`): the first run's declarations, terms, TWS session and the start of its sweep of
//! ForecastEx's contract lists, then the second run's beginning. Its governing bodies are not in
//! the prefix, so every governing header folds as unread, the same way on both sides. The same
//! control over the whole tape, with its blob store, is `intake/examples/snapshot_control`.
use crate::common;

use intake::bus::Publisher;
use intake::Fold;
use view::encoding::{Encoded, Input};

use common::{excerpt, records, FIRST_RUN};
use tape::record::Envelope;

/// How far each resumed publisher folds before its state is compared whole.
const WINDOW: usize = 300;

/// The snapshot with the codec's session state replaced by a new decoder: what a snapshot of
/// the world state alone would carry.
fn forget_decoder(snapshot: &[u8]) -> Vec<u8> {
    let mut input = Input::new(snapshot);
    let taken = u64::decode(&mut input).expect("taken");
    let chain = <[u8; 32]>::decode(&mut input).expect("chain");
    let folded = view::Folded::decode(&mut input).expect("the fold's view and market");
    let count = intake::Count::decode(&mut input).expect("count");
    let _ = codec::SessionDecoder::decode(&mut input).expect("decoder");
    let rest = &snapshot[snapshot.len() - input.remaining()..];
    let mut out = Vec::new();
    taken.encode(&mut out);
    chain.encode(&mut out);
    folded.encode(&mut out);
    count.encode(&mut out);
    codec::SessionDecoder::new().encode(&mut out);
    out.extend_from_slice(rest);
    out
}

/// The straight fold of `records`, as capture runs it: the session decodes each receipt on a
/// stage of its own ahead of the fold, and a follower applies every published step. At each of
/// `positions` the snapshot is written as capture's follower writes it: its own view, and the
/// fold's carried state with the stage's session as of the same receipt. The chain after each
/// receipt, and the snapshots by position.
fn straight(records: &[Envelope], positions: &[usize]) -> (Vec<[u8; 32]>, std::collections::BTreeMap<usize, Vec<u8>>) {
    let mut staged = Publisher::new(Fold::new());
    let mut session = staged.take_session();
    let mut follower = intake::bus::Replica::of(staged.folded().clone(), None, 0);
    let mut chains = Vec::with_capacity(records.len());
    let mut at = std::collections::BTreeMap::new();
    for (position, env) in records.iter().enumerate() {
        let read = session.take(env, false, None);
        let published = staged.take_sessioned(env, read).expect("fold and publish");
        follower.apply(&published.step).expect("the follower applies the step");
        chains.push(published.chain);
        if positions.contains(&position) {
            let mut stage = Vec::new();
            session.encode(&mut stage);
            let mut carried = Vec::new();
            assert_eq!(
                staged.fold().carried(&mut carried),
                Err(intake::SessionElsewhere::HeldByStage),
                "a fold whose session a stage holds wrote its carried state without it"
            );
            staged.fold().carried_with(&stage, &mut carried).expect("the stage holds the session");
            let written = intake::bus::snapshot_of(staged.taken(), &staged.chain(), follower.folded(), &carried);
            at.insert(position, written);
        }
    }
    (chains, at)
}

/// Resume from `snapshot` at position `cut` and fold the next `window` receipts: the first
/// position whose chain differs from `chains`, or the resumed publisher's snapshot at the end.
fn resume_window(records: &[Envelope], chains: &[[u8; 32]], snapshot: &[u8], cut: usize, window: usize) -> (Option<usize>, Vec<u8>) {
    let mut resumed = Publisher::resume(snapshot, None).expect("the snapshot reads back");
    for position in cut + 1..=cut + window {
        if resumed.take(&records[position]).expect("fold and publish").expect("a whole fold steps on every receipt").chain != chains[position] {
            return (Some(position), Vec::new());
        }
    }
    (None, resumed.snapshot().expect("the fold holds its session"))
}

/// At each cut: the snapshot re-encodes to its own bytes, and the publisher resumed from it
/// publishes the straight chain for `window` receipts and ends in the state the straight fold's
/// follower wrote there, which differs from the state at the cut.
fn resumes_into_the_straight_fold(records: &[Envelope], chains: &[[u8; 32]], at: &std::collections::BTreeMap<usize, Vec<u8>>, cuts: &[usize], window: usize) {
    for &cut in cuts {
        // The resumed publisher holds its own session and decodes on its own thread, as a fold
        // that began at the tape's start does. Its snapshot at the horizon is written from the
        // fold alone, and must be the bytes capture's follower wrote there.
        let snapshot = &at[&cut];
        let horizon = cut + window;
        let again = Publisher::resume(snapshot, None)
            .expect("the snapshot reads back")
            .snapshot()
            .expect("the fold holds its session");
        assert!(again == *snapshot, "re-encoding the snapshot at position {cut} changed its bytes");
        let (divergence, state) = resume_window(records, chains, snapshot, cut, window);
        assert_eq!(divergence, None, "resumed at position {cut}, the chain differs at position {divergence:?}");
        assert!(
            state == at[&horizon],
            "resumed at position {cut}, the state at position {horizon} differs from the one capture's follower wrote"
        );
        assert!(*snapshot != at[&horizon], "the state did not change between {cut} and {horizon}");
    }
}

#[test]
fn a_resumed_publisher_publishes_what_the_straight_one_does_on_the_recorded_operating_tape() {
    let records = records();
    let total = records.len();
    // The cuts, by position: in the first run's TWS session after its declarations and terms,
    // its last receipt before the second run began (a restart), inside its sweep of contract
    // lists, and inside the second run.
    let cuts = [700, FIRST_RUN - 1, FIRST_RUN + 250];
    assert!(cuts.iter().all(|cut| cut + WINDOW < total));
    let positions: Vec<usize> = cuts.iter().flat_map(|cut| [*cut, cut + WINDOW]).collect();
    let (chains, at) = straight(&records, &positions);
    assert_eq!(
        Fold::new().carried_with(&[], &mut Vec::new()),
        Err(intake::SessionElsewhere::HeldByFold),
        "a fold that holds its own session took another in its place"
    );
    let views: Vec<usize> = cuts.iter().map(|cut| at[cut].len()).collect();
    assert!(views.iter().all(|&len| len > 1_000_000), "the state at the cuts is too small to say much: {views:?}");
    resumes_into_the_straight_fold(&records, &chains, &at, &cuts, WINDOW);

    // Adversary: the same snapshot without the decoder's session state must not pass.
    let forgotten = forget_decoder(&at[&cuts[0]]);
    let (divergence, _) = resume_window(&records, &chains, &forgotten, cuts[0], WINDOW);
    assert!(
        divergence.is_some(),
        "a publisher whose decoder forgot its session at position {} published the straight chain: \
         this prefix does not exercise the decoder's state, so the control above could not fail on it",
        cuts[0]
    );

    // Bytes that are not a whole snapshot are refused.
    let snapshot = &at[&cuts[1]];
    assert!(Publisher::resume(&snapshot[..snapshot.len() - 1], None).is_err());
    let mut longer = snapshot.clone();
    longer.push(0);
    assert!(Publisher::resume(&longer, None).is_err());
    assert!(Publisher::resume(&[], None).is_err());
}

/// The snapshot with its market left out (an empty market in its place): what a checkpoint of
/// the ledger view alone gives back.
fn forget_books(snapshot: &[u8]) -> Vec<u8> {
    let mut input = Input::new(snapshot);
    let taken = u64::decode(&mut input).expect("taken");
    let chain = <[u8; 32]>::decode(&mut input).expect("chain");
    let mut folded = view::Folded::decode(&mut input).expect("the fold's view and market");
    assert!(folded.market.book_count() > 0, "the market at the cut holds no book to forget");
    folded.market = view::Market::default();
    let rest = &snapshot[snapshot.len() - input.remaining()..];
    let mut out = Vec::new();
    taken.encode(&mut out);
    chain.encode(&mut out);
    folded.encode(&mut out);
    out.extend_from_slice(rest);
    out
}

/// The control over a recorded run's market: the excerpt of tape-20261214T0037Z (`tests/common`),
/// cut where its books are live.
#[test]
fn a_resumed_publisher_publishes_what_the_straight_one_does_with_a_recorded_runs_books() {
    let records = excerpt();
    // Cuts in the run once its books are subscribed (about 1,100 at the first, 1,700 at the
    // second), each followed by a thousand receipts of their updates.
    let window = 1_000;
    let cuts = [4_000, 6_000];
    assert!(cuts.iter().all(|cut| cut + window + 1 < records.len()));
    let positions: Vec<usize> = cuts.iter().flat_map(|cut| [*cut, cut + window]).collect();
    let (chains, at) = straight(&records, &positions);
    for cut in cuts {
        let resumed = Publisher::resume(&at[&cut], None).expect("the snapshot reads back");
        let books = resumed.folded().market.book_count();
        assert!(books > 1_000, "the state at position {cut} holds too few books to say much: {books}");
    }
    resumes_into_the_straight_fold(&records, &chains, &at, &cuts, window);

    // Adversary: the same snapshot with its market left out must not come out the same.
    let forgotten = forget_books(&at[&cuts[0]]);
    let (divergence, state) = resume_window(&records, &chains, &forgotten, cuts[0], window);
    assert!(
        divergence.is_some() || state != at[&(cuts[0] + window)],
        "a publisher resumed without its market at position {} came out as the straight one: \
         this excerpt does not exercise the books, so the control above could not fail on them",
        cuts[0]
    );
}
