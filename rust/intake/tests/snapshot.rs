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
//! The tape is the first two segments of the Ashburn operating tape of 13 Dec
//! (`operating_20261213T0105Z`), as recorded: the whole of its first run (declarations,
//! subscriptions, the catalog burst, books, the accounts' private streams) and the start of the
//! second. Its governing bodies are not in the prefix, so every governing header folds as unread,
//! the same way on both sides. The same control over the whole tape, with its blob store, is
//! `intake/examples/snapshot_control`.
use std::fs;

use intake::bus::Publisher;
use intake::Fold;
use tape::record::{Envelope, Record};
use tape::store::TapeReader;
use view::encoding::{Encoded, Input};

/// Where the prefix is kept in the private store (`SEMARB_PRIVATE_EVIDENCE`).
const PREFIX: &str = "operating-20261213T0105Z-prefix";
/// The receipts folded: the first run whole and the first thousand of the second.
const RECORDS: usize = 17_600;
/// How far each resumed publisher folds before its state is compared whole.
const WINDOW: usize = 1_000;

/// The prefix's first [`RECORDS`] receipts, each file of the prefix first held to its pin.
fn records() -> Vec<Envelope> {
    let dir = evidence::root().join(PREFIX);
    let mut names: Vec<String> = fs::read_dir(&dir)
        .expect("the pinned operating-tape prefix is in the private store")
        .map(|entry| entry.expect("a directory entry").file_name().into_string().expect("a UTF-8 name"))
        .collect();
    names.sort();
    assert!(!names.is_empty(), "{} holds no files", dir.display());
    for name in &names {
        // Panics unless the file is pinned and its bytes are the pinned bytes.
        let _ = evidence::read(&format!("{PREFIX}/{name}"));
    }
    let mut reader = TapeReader::open_with_rolling_limit(&dir, 0).expect("open the prefix");
    let mut records = Vec::with_capacity(RECORDS);
    while records.len() < RECORDS {
        let Some(env) = reader.read_next().expect("read the prefix") else { break };
        records.push(env);
    }
    assert_eq!(records.len(), RECORDS, "the prefix holds fewer receipts than the control folds");
    records
}

/// The snapshot with the codec's session state replaced by a new decoder: what a snapshot of
/// the world state alone would carry.
fn forget_decoder(snapshot: &[u8]) -> Vec<u8> {
    let mut input = Input::new(snapshot);
    let taken = u64::decode(&mut input).expect("taken");
    let chain = <[u8; 32]>::decode(&mut input).expect("chain");
    let view = view::View::decode(&mut input).expect("view");
    let count = intake::Count::decode(&mut input).expect("count");
    let _ = codec::SessionDecoder::decode(&mut input).expect("decoder");
    let rest = &snapshot[snapshot.len() - input.remaining()..];
    let mut out = Vec::new();
    taken.encode(&mut out);
    chain.encode(&mut out);
    view.encode(&mut out);
    count.encode(&mut out);
    codec::SessionDecoder::new().encode(&mut out);
    out.extend_from_slice(rest);
    out
}

#[test]
fn a_resumed_publisher_publishes_what_the_straight_one_does_on_the_recorded_operating_tape() {
    let records = records();
    // The cuts, by position: early in the first run (after its declarations and
    // subscriptions), inside its catalog burst, and its last receipt before the second run
    // began (a restart).
    let second_run = records
        .iter()
        .enumerate()
        .skip(1)
        .find(|(_, env)| matches!(env.record, Record::Began { .. }))
        .map(|(position, _)| position)
        .expect("the prefix reaches the second run");
    let cuts = [2_000, 9_000, second_run - 1];
    assert!(cuts.iter().all(|cut| cut + WINDOW < RECORDS));
    let horizons: Vec<usize> = cuts.iter().map(|cut| cut + WINDOW).collect();

    // The straight fold, as capture runs it: the session decodes each receipt on a stage of its
    // own ahead of the fold, and a follower applies every published step. At each cut and
    // horizon the snapshot is written as capture's follower writes it: its own view, and the
    // fold's carried state with the stage's session as of the same receipt.
    let mut staged = Publisher::new(Fold::new());
    let mut session = staged.take_session();
    let mut follower = intake::bus::Replica::of(staged.view().clone(), None, 0);
    let mut chains = Vec::with_capacity(RECORDS);
    let mut at = std::collections::BTreeMap::new();
    for (position, env) in records.iter().enumerate() {
        let read = session.take(env, false, None);
        let published = staged.take_sessioned(env, read).expect("fold and publish");
        follower.apply(&published.step).expect("the follower applies the step");
        chains.push(published.chain);
        if cuts.contains(&position) || horizons.contains(&position) {
            let mut stage = Vec::new();
            session.encode(&mut stage);
            let mut carried = Vec::new();
            assert_eq!(
                staged.fold().carried(&mut carried),
                Err(intake::SessionElsewhere::HeldByStage),
                "a fold whose session a stage holds wrote its carried state without it"
            );
            staged.fold().carried_with(&stage, &mut carried).expect("the stage holds the session");
            let written = intake::bus::snapshot_of(staged.taken(), &staged.chain(), follower.view(), &carried);
            at.insert(position, written);
        }
    }
    assert_eq!(
        Fold::new().carried_with(&[], &mut Vec::new()),
        Err(intake::SessionElsewhere::HeldByFold),
        "a fold that holds its own session took another in its place"
    );
    let views: Vec<usize> = cuts.iter().map(|cut| at[cut].len()).collect();
    assert!(views.iter().all(|&len| len > 1_000_000), "the state at the cuts is too small to say much: {views:?}");

    let resume_window = |snapshot: &[u8], cut: usize| -> (Option<usize>, Vec<u8>) {
        let mut resumed = Publisher::resume(snapshot, None).expect("the snapshot reads back");
        for position in cut + 1..=cut + WINDOW {
            if resumed.take(&records[position]).expect("fold and publish").chain != chains[position] {
                return (Some(position), Vec::new());
            }
        }
        (None, resumed.snapshot().expect("the fold holds its session"))
    };

    for (&cut, &horizon) in cuts.iter().zip(&horizons) {
        // The resumed publisher holds its own session and decodes on its own thread, as a fold
        // that began at the tape's start does. Its snapshot at the horizon is written from the
        // fold alone, and must be the bytes capture's follower wrote there.
        let snapshot = &at[&cut];
        let again = Publisher::resume(snapshot, None)
            .expect("the snapshot reads back")
            .snapshot()
            .expect("the fold holds its session");
        assert!(again == *snapshot, "re-encoding the snapshot at position {cut} changed its bytes");
        let (divergence, state) = resume_window(snapshot, cut);
        assert_eq!(divergence, None, "resumed at position {cut}, the chain differs at position {divergence:?}");
        assert!(
            state == at[&horizon],
            "resumed at position {cut}, the state at position {horizon} differs from the one capture's follower wrote"
        );
        assert!(*snapshot != at[&horizon], "the state did not change between {cut} and {horizon}");
    }

    // Adversary: the same snapshot without the decoder's session state must not pass.
    let forgotten = forget_decoder(&at[&cuts[0]]);
    let (divergence, _) = resume_window(&forgotten, cuts[0]);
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
