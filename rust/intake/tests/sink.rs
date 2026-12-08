//! The sink on a live tape. The right to enter an act's write is made only of the witness that its
//! tie is with the drive on this very tape and the custodian's own fold's verdict on that record
//! that the tie made the act eligible. It permits the write at a reading within the act's deadline
//! and withholds it at a reading past it; a transport that cannot enter the write withholds it
//! with its reason; and an act outside the run's scope is withheld without asking any transport.
//! The kernel's fold judges every use the custodian states to be the one the right permits.

mod common;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use common::{
    a_fetch, a_fetch_under, carrying, catalog, clock, deliveries, desk_view, folded, full, run,
    scratch, settings, stated_on, ANOTHER_KEY, KEY,
};
use exact::instruct::Standing;
use exact::opt::Opt;
use intake::door::{Door, INSTRUCTS_ON, SENDS_ON};
use intake::fold::{Fold, Took};
use intake::sink::{self, NoRight, Right, Withheld};
use intake::statement;
use tape::directory::Delivered;
use tape::gate::Gate;
use tape::receipt::{self, Receipt, Synced};
use tape::record::{Seq, Stamp, StreamId};

/// What the custodian's own fold took of each record of its tape so far, by the record's place:
/// the record as it was delivered, and what it came to.
fn taken(directory: &Path) -> BTreeMap<Seq, (Delivered, Took)> {
    let full = full();
    let mut fold = Fold::new(Door::new(catalog(&full)), desk_view(&full));
    let mut out = BTreeMap::new();
    for delivered in deliveries(directory) {
        let took = fold.take(&delivered).unwrap();
        out.insert(delivered.record.seq, (delivered, took));
    }
    out
}

/// The right to send the act a synced tie names, as the custodian makes it from its own fold of
/// its tape.
fn right(tie: Synced, receipt: &Receipt, directory: &Path) -> Result<Right, NoRight> {
    let mut taken = taken(directory);
    let (delivered, took) = taken
        .remove(&tie.record())
        .expect("a synced tie is on the tape");
    Right::of(tie, receipt, &delivered, &took)
}

/// A reading of the run's monotonic clock.
fn at(monotonic_ns: u64) -> Stamp {
    Stamp {
        wall_ns: 1_800_000_000_000_000_000,
        monotonic_ns,
    }
}

/// A right is made only of the witness that a tie is with the drive on this very tape and the
/// custodian's own fold's verdict that the tie made its act eligible. A witness of another tape
/// makes none, so neither does a tape read again, which holds no witness at all. A tie of an act
/// whose deadline a record proved over before the tie makes none either.
#[test]
fn a_right_is_made_of_this_tape_s_witness_and_an_eligible_verdict() {
    let directory = scratch("sink-made");
    let elsewhere = scratch("sink-elsewhere");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    let (other, _) = receipt::open(&elsewhere, &settings(), run(), clock.clone()).unwrap();

    // An act due long after, and one due at its own record's reading, which the next record
    // proves over.
    let later = statement::bytes_of(&a_fetch("boot", 1_000_000_000_000));
    let later_id = statement::identity(&later);
    receipt.state(INSTRUCTS_ON, later, clock()).unwrap();
    let now = clock();
    let soon = statement::bytes_of(&a_fetch("boot", now.monotonic_ns));
    let soon_id = statement::identity(&soon);
    receipt.state(INSTRUCTS_ON, soon, now).unwrap();

    let tied = receipt
        .state_synced(SENDS_ON, sink::tie(later_id.clone(), Opt::None))
        .unwrap();
    let foreign = other
        .receipt()
        .state_synced(SENDS_ON, sink::tie(later_id, Opt::None))
        .unwrap();
    let mut on_tape = taken(&directory);
    let (delivered, took) = on_tape.remove(&tied.record()).unwrap();
    assert!(matches!(
        Right::of(foreign, &receipt, &delivered, &took),
        Err(NoRight::NotWitnessed)
    ));
    assert!(Right::of(tied, &receipt, &delivered, &took).is_ok());

    let too_late = receipt
        .state_synced(SENDS_ON, sink::tie(soon_id, Opt::None))
        .unwrap();
    assert!(matches!(
        right(too_late, &receipt, &directory),
        Err(NoRight::NotEligible)
    ));
    tape.close().unwrap();
    other.close().unwrap();
    for directory in [directory, elsewhere] {
        fs::remove_dir_all(directory).unwrap();
    }
}

/// The right permits the write at a reading within its act's deadline and withholds it at a
/// reading past it; a transport that cannot enter the write withholds it with its reason; and an
/// act outside the run's scope, under a key the run has not stated it carries, is withheld without
/// asking any transport. The custodian states each use, and the kernel's fold judges every one to be the use the right permits: the read sent
/// stands settled, since its effect does not outlive its sending, and the others stand withheld.
#[test]
fn every_use_the_custodian_states_is_the_one_the_right_permits() {
    let directory = scratch("sink-uses");
    let clock = clock();
    let (tape, _) = receipt::open(&directory, &settings(), run(), clock.clone()).unwrap();
    let receipt = tape.receipt();
    // The run carries PMUS under the test's key. Four acts: three due long after, and one due by
    // reading 6,000,000 of the run's clock; the third goes under a key the run does not hold.
    receipt.state(SENDS_ON, carrying(KEY), clock()).unwrap();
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
        rights.push(right(tied, &receipt, &directory).unwrap());
    }
    let [sent, unready, unscoped, late]: [Right; 4] = match rights.try_into() {
        Ok(four) => four,
        Err(_) => panic!("four rights"),
    };

    // Permitted at a reading within its deadline, and its write returned whole.
    let permitted = sent.permit(at(5_500_000)).unwrap();
    let attempt = permitted.whole(StreamId(Seq(1)), at(5_600_000));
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
    // Judged at a reading past its deadline.
    let refused = late.permit(at(6_000_001)).unwrap_err();
    assert!(matches!(refused, Withheld::Late { .. }));
    receipt
        .state(SENDS_ON, refused.statement(), clock())
        .unwrap();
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
    for withheld in 1..4 {
        assert!(
            standing(withheld) == Some(Standing::Withheld),
            "act {withheld}"
        );
    }
    fs::remove_dir_all(&directory).unwrap();
}
