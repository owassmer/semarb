//! The sink on a live tape. The right to enter an act's write is made only of the witness that a
//! tie is with the drive on this very tape and the fold of that tape's own writer, which keeps the
//! act tied at the witness's place as eligible, and the right is that act as the view keeps it. It
//! permits the write at a reading within the act's deadline and withholds it at a reading past it;
//! a transport that cannot enter the write withholds it with its reason; and an act outside the
//! run's scope is withheld without asking any transport. The kernel's fold judges every use the
//! custodian states to be the one the right permits.

mod common;

use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use codec::encode::Bound;
use codec::transport::http1::TRANSPORT;
use common::{
    a_fetch, a_fetch_under, carrying, catalog, clock, clock_on, deliveries, desk_view, folded,
    full, opened as connection_opened, run, scratch, settings, stated_on, ANOTHER_KEY, BALANCES,
    KEY, PMUS, SERVER,
};
use exact::instruct::{instruction_from, Standing};
use exact::opt::Opt;
use exact::tree::Node;
use intake::door::{Door, INSTRUCTS_ON, SENDS_ON};
use intake::fold::{Fold, NotOwn, Own};
use intake::sink::{self, NoRight, Right, Unmade, Withheld};
use intake::statement;
use tape::gate::Gate;
use tape::receipt::{self, Clock, Settings, Tape};
use tape::record::Run;

/// The settings of a tape opened with one feed, for its own writer's fold.
fn fed() -> Settings {
    Settings {
        feeds: 1,
        ..settings()
    }
}

/// A tape of a directory, opened for a run, with the fold of its own writer under the committed
/// catalog, which has read every record before the run.
fn opened(directory: &std::path::Path, run: Run) -> (Tape, Own) {
    opened_on(directory, run, clock())
}

/// The same, on a clock the caller holds.
fn opened_on(directory: &std::path::Path, run: Run, clock: Clock) -> (Tape, Own) {
    let (tape, mut feeds) = receipt::open(directory, &fed(), run, clock).unwrap();
    let full = full();
    let fold = Fold::new(Door::new(catalog(&full)), desk_view(&full));
    let own = Own::open(&tape, feeds.pop().unwrap(), fold).unwrap();
    (tape, own)
}

/// Every record the writer has handed over, taken by its own fold.
fn caught_up(own: &mut Own) {
    while let Some(taken) = own.take_waiting() {
        taken.unwrap();
    }
}

/// Why a witness made no right.
fn why(made: Result<Right, Unmade>) -> NoRight {
    match made {
        Ok(_) => panic!("a right was made"),
        Err(unmade) => unmade.why,
    }
}

/// Whether a right is of an act, as its instruction states the act: its identity, its frame, its
/// origin and channel, its key, and its connection.
fn is_of(right: &Right, instruction: &Node) -> bool {
    let act = instruction_from(instruction)
        .expect("an instruction's tree")
        .act;
    let credential = match &act.credential {
        Opt::Some { value } => Some(value.bytes()),
        Opt::None => None,
    };
    *right.instruction() == statement::identity(&statement::bytes_of(instruction))
        && *right.act() == act.frame
        && right.origin().as_bytes() == act.origin.bytes()
        && right.channel().as_bytes() == act.channel.bytes()
        && right.credential().map(str::as_bytes) == credential
        && right.connection().server.as_bytes() == act.connection.server.bytes()
        && exact::num::Mag::from_u64(right.connection().ordinal) == act.connection.ordinal
        && right.connection().server == SERVER
}

/// A right is made of the witness that a tie is with the drive on this very tape and the fold of
/// that tape's own writer alone, and it is the act the fold's view keeps tied at the witness's
/// place. A fold that has not yet taken the tie makes none yet, and gives the witness back to ask
/// again once it has. The witness of another tape makes none, even of a tape of the same shape,
/// whose first run tied the same read at the same place, so neither does a tape read again, which
/// holds no witness at all. The witness of a record that tied nothing makes none, whatever is tied
/// elsewhere; and a tie that spent its act makes none either. (A tie past its act's deadline on
/// the deadline's own clock spends the act, which is then over and goes, so nothing stays tied at
/// its place. An act stays spent, tied at the tie's place, where a run on another host ties it,
/// whose reading proves nothing of the deadline over.)
#[test]
fn a_right_is_made_of_this_tape_s_witness_and_its_own_writer_s_fold() {
    let directory = scratch("sink-made");
    let elsewhere = scratch("sink-elsewhere");
    let clock = clock();
    let (tape, mut own) = opened(&directory, run());
    let receipt = own.receipt().clone();
    let (other, _) = receipt::open(&elsewhere, &settings(), run(), clock.clone()).unwrap();

    let later = a_fetch("boot", 1_000_000_000_000);
    let later_bytes = statement::bytes_of(&later);
    let later_id = statement::identity(&later_bytes);
    receipt
        .state(INSTRUCTS_ON, later_bytes.clone(), clock())
        .unwrap();
    let tied = receipt
        .state_synced(SENDS_ON, sink::tie(later_id.clone(), Opt::None))
        .unwrap();
    // A fold that has not taken the tie makes no right yet, and gives the witness back.
    let unmade = match Right::of(tied, &own) {
        Ok(_) => panic!("a fold behind the tie made a right"),
        Err(unmade) => unmade,
    };
    assert_eq!(unmade.why, NoRight::NotYetTaken);
    caught_up(&mut own);
    // A tape of the same shape: its first run ties the same read at the same place. Its witness
    // meets this tape's own fold, and makes no right.
    other
        .receipt()
        .state(INSTRUCTS_ON, later_bytes, clock())
        .unwrap();
    let foreign = other
        .receipt()
        .state_synced(SENDS_ON, sink::tie(later_id, Opt::None))
        .unwrap();
    assert_eq!(foreign.record(), unmade.witness.record());
    assert_eq!(why(Right::of(foreign, &own)), NoRight::NotWitnessed);
    let made = Right::of(unmade.witness, &own).unwrap();
    assert!(is_of(&made, &later));

    // The witness of a record that tied nothing: the run's statement of what it carries.
    let carried = receipt.state_synced(SENDS_ON, carrying(KEY)).unwrap();
    caught_up(&mut own);
    assert_eq!(why(Right::of(carried, &own)), NoRight::NotTied);
    // A tie that spent its act: the act is admitted on this run's clock, and a run on another
    // host ties it, whose reading cannot be within the act's deadline.
    let crossing = statement::bytes_of(&a_fetch("boot", 1_000_000_000_000_000));
    let crossing_id = statement::identity(&crossing);
    receipt.state(INSTRUCTS_ON, crossing, clock()).unwrap();
    drop((made, own));
    tape.close().unwrap();
    let on_another_host = Run {
        host: "another host".to_owned(),
        ..run()
    };
    let (tape, mut own) = opened(&directory, on_another_host);
    let spent = own
        .receipt()
        .state_synced(SENDS_ON, sink::tie(crossing_id, Opt::None))
        .unwrap();
    caught_up(&mut own);
    assert_eq!(why(Right::of(spent, &own)), NoRight::NotEligible);
    drop(own);
    tape.close().unwrap();
    other.close().unwrap();
    for directory in [directory, elsewhere] {
        fs::remove_dir_all(directory).unwrap();
    }
}

/// The fold of a writer's own tape is opened only from that tape's own feed and a fold that has
/// taken nothing: a feed of another tape is refused, and so is a fold that has taken records of
/// some prefix, either of which would let a view of another tape meet this tape's witnesses.
#[test]
fn a_writer_s_own_fold_is_opened_only_of_its_own_tape() {
    let directory = scratch("own-opened");
    let elsewhere = scratch("own-elsewhere");
    let (tape, mut feeds) = receipt::open(&directory, &fed(), run(), clock()).unwrap();
    let (other, mut other_feeds) = receipt::open(&elsewhere, &fed(), run(), clock()).unwrap();
    let full = full();
    let fresh = || Fold::new(Door::new(catalog(&full)), desk_view(&full));
    assert!(matches!(
        Own::open(&tape, other_feeds.pop().unwrap(), fresh()),
        Err(NotOwn::NotItsFeed)
    ));
    // A fold that has taken the other tape's beginning, which a sync puts before a mark.
    other.receipt().sync().unwrap();
    let mut taken = fresh();
    for delivered in deliveries(&elsewhere) {
        taken.take(&delivered).unwrap();
    }
    assert!(matches!(
        Own::open(&tape, feeds.pop().unwrap(), taken),
        Err(NotOwn::NotEmpty)
    ));
    tape.close().unwrap();
    other.close().unwrap();
    for directory in [directory, elsewhere] {
        fs::remove_dir_all(directory).unwrap();
    }
}

/// A right judges only a reading taken within a write entered on a stream of its own tie's tape
/// and run: a reading of another tape's stream, whose first run has the same name, withholds it,
/// so a write on that stream is never a use of it.
#[test]
fn a_right_is_permitted_only_at_a_reading_of_its_own_run_s_stream() {
    let directory = scratch("sink-stream");
    let elsewhere = scratch("sink-stream-elsewhere");
    let clock = clock();
    let (tape, mut own) = opened(&directory, run());
    let receipt = own.receipt().clone();
    let (other, _) = receipt::open(&elsewhere, &settings(), run(), clock.clone()).unwrap();
    let act = statement::bytes_of(&a_fetch("boot", 1_000_000_000_000));
    let id = statement::identity(&act);
    receipt.state(INSTRUCTS_ON, act, clock()).unwrap();
    let tied = receipt
        .state_synced(SENDS_ON, sink::tie(id, Opt::None))
        .unwrap();
    caught_up(&mut own);
    let right = Right::of(tied, &own).unwrap();
    let foreign = other
        .receipt()
        .open(PMUS, BALANCES, TRANSPORT, "loopback", clock())
        .unwrap();
    let entered = foreign.enter().unwrap();
    assert!(matches!(
        right.permit(entered.read()),
        Err(Withheld::Unready { .. })
    ));
    drop((entered, own));
    tape.close().unwrap();
    other.close().unwrap();
    for directory in [directory, elsewhere] {
        fs::remove_dir_all(directory).unwrap();
    }
}

/// Each right is the act its own tie made eligible. Two acts under one key, tied one after the
/// other, give two rights; asked for in the other order, each is still the act tied at its own
/// witness's place, with that act's identity, frame, origin, channel and key, and never the
/// other's.
#[test]
fn each_right_is_the_act_its_own_tie_made_eligible() {
    let directory = scratch("sink-own");
    let clock = clock();
    let (tape, mut own) = opened(&directory, run());
    let receipt = own.receipt().clone();
    let acts = [
        a_fetch_under("boot", 1_000_000_000_000, KEY),
        a_fetch_under("boot", 1_000_000_000_001, KEY),
    ];
    let mut witnesses = Vec::new();
    for act in &acts {
        let bytes = statement::bytes_of(act);
        let id = statement::identity(&bytes);
        receipt.state(INSTRUCTS_ON, bytes, clock()).unwrap();
        witnesses.push(
            receipt
                .state_synced(SENDS_ON, sink::tie(id, Opt::None))
                .unwrap(),
        );
    }
    caught_up(&mut own);
    let second = Right::of(witnesses.pop().unwrap(), &own).unwrap();
    let first = Right::of(witnesses.pop().unwrap(), &own).unwrap();
    assert!(is_of(&first, &acts[0]) && !is_of(&first, &acts[1]));
    assert!(is_of(&second, &acts[1]) && !is_of(&second, &acts[0]));
    drop((first, second, own));
    tape.close().unwrap();
    fs::remove_dir_all(&directory).unwrap();
}

/// The right permits the write at a reading within its act's deadline and withholds it at a
/// reading past it; a transport that cannot enter the write withholds it with its reason; and an
/// act outside the run's scope, under a key the run has not stated it carries, is withheld without
/// asking any transport. The custodian states each use, and the kernel's fold judges every one to
/// be the use the right permits: the read sent stands settled, since its effect does not outlive
/// its sending, and the others stand withheld.
#[test]
fn every_use_the_custodian_states_is_the_one_the_right_permits() {
    let directory = scratch("sink-uses");
    let ticks = Arc::new(AtomicU64::new(0));
    let clock = clock_on(ticks.clone());
    let (tape, mut own) = opened_on(&directory, run(), clock.clone());
    let receipt = own.receipt().clone();
    // The run carries PMUS under the test's key, on its first connection there. Four acts: three
    // due long after, and one due by reading 6,000,000 of the run's clock; the third goes under a
    // key the run does not hold.
    receipt.state(SENDS_ON, carrying(KEY), clock()).unwrap();
    receipt
        .state(SENDS_ON, connection_opened(), clock())
        .unwrap();
    let mut ids = Vec::new();
    for (last, key) in [
        (1_000_000_000_000, KEY),
        (1_000_000_000_001, KEY),
        (1_000_000_000_002, ANOTHER_KEY),
        (6_000_000, KEY),
    ] {
        let instruction = statement::bytes_of(&a_fetch_under("boot", last, key));
        ids.push(statement::identity(&instruction));
        receipt.state(INSTRUCTS_ON, instruction, clock()).unwrap();
    }
    let mut rights = Vec::new();
    for id in &ids {
        let tied = receipt
            .state_synced(SENDS_ON, sink::tie(id.clone(), Opt::None))
            .unwrap();
        caught_up(&mut own);
        rights.push(Right::of(tied, &own).unwrap());
    }
    let [sent, unready, unscoped, late]: [Right; 4] = match rights.try_into() {
        Ok(four) => four,
        Err(_) => panic!("four rights"),
    };

    // A stream of the tape, within a write entered on which each reading is taken.
    let stream = receipt
        .open(PMUS, BALANCES, TRANSPORT, "loopback", clock())
        .unwrap();
    let entered = stream.enter().unwrap();
    // Permitted at a reading within its deadline, and its write returned whole.
    let permitted = sent.permit(entered.read()).unwrap();
    let attempt = permitted.whole(stream.name(), entered.read().stamp());
    receipt.state(SENDS_ON, attempt, clock()).unwrap();
    // Its transport could not enter the write.
    let withheld = unready.withhold("the connection's stream has ended".to_owned());
    receipt
        .state(SENDS_ON, withheld.statement(), clock())
        .unwrap();
    // Outside what the run carries.
    receipt
        .state(SENDS_ON, unscoped.out_of_scope(), clock())
        .unwrap();
    // Judged at a reading past its deadline: the clock has moved on past reading 6,000,000.
    ticks.store(2_000, Ordering::SeqCst);
    let refused = late.permit(entered.read()).unwrap_err();
    assert!(matches!(refused, Withheld::Late { .. }));
    receipt
        .state(SENDS_ON, refused.statement(), clock())
        .unwrap();
    // The stop waits for every write entered: the entry is left first.
    drop((entered, own));
    tape.close().unwrap();

    let (fold, count) = folded(&full(), &deliveries(&directory));
    assert_eq!(count.filed(), count.records);
    let custody = &count.flows[&stated_on(SENDS_ON)];
    assert_eq!(custody.holdings, 1);
    assert_eq!(custody.tied.eligible, 4);
    let attempted = &custody.attempted;
    assert_eq!(
        (
            attempted.permitted,
            attempted.not_permitted,
            attempted.no_right
        ),
        (1, 0, 0)
    );
    let withheld = &custody.withheld;
    assert_eq!(
        (
            withheld.permitted,
            withheld.not_permitted,
            withheld.no_right
        ),
        (3, 0, 0)
    );
    assert!(custody.owed.is_empty(), "{:?}", custody.owed);
    let standing = |at: usize| fold.view().act(&ids[at]).map(|act| act.standing());
    assert!(standing(0) == Some(Standing::Settled));
    for withheld in 1..3 {
        assert!(
            standing(withheld) == Some(Standing::Withheld),
            "act {withheld}"
        );
    }
    // The late act, its use stated and its deadline over by the readings after it, has gone.
    assert!(standing(3).is_none());
    fs::remove_dir_all(&directory).unwrap();
}
