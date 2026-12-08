//! What the laws' tests share: entries the kernel made, with the stamps of the records that
//! carried them, the state they step into, and a view for the state to stand at.

use exact::establish::Given;
use exact::evidence::{in_force, Flow, Stamp};
use exact::history::{Occurrence, PartiesEntry, Written};
use exact::instant::UtcInstant;
use exact::name::Party;
use exact::num::{Mag, PosMag, Sign, Q};
use exact::opt::Opt;
use exact::terms::Terms;
use exact::view::{writers, Force, View};
use latent::{Latent, LatentState, Record, Subject};

use crate::entries;

/// An entry the kernel made, with the stamp of the record that carried it.
#[derive(Clone)]
pub struct Entry {
    pub occurrence: Occurrence,
    pub valid: Opt<UtcInstant>,
    pub stamp: Stamp,
}

pub fn stamp(ns: u64) -> Stamp {
    Stamp {
        wall_ns: Mag::from_u64(ns),
        monotonic_ns: Mag::from_u64(ns),
    }
}

pub fn received(channel: &str) -> Flow {
    Flow::Received {
        origin: entries::text("venue"),
        channel: entries::text(channel),
    }
}

/// A number of cents, in dollars.
pub fn price(cents: u64) -> Q {
    Q::from_ratio(
        Sign::Pos,
        Mag::from_u64(cents),
        PosMag::from_u64(100).expect("a hundred is not zero"),
    )
}

/// Entries the kernel made, a second apart.
pub fn stamped(given: Vec<Given>) -> Vec<Entry> {
    let mut ns: u64 = 1_798_070_400_000_000_000;
    given
        .into_iter()
        .map(|g| {
            ns += 1_000_000_000;
            Entry {
                occurrence: g.occurrence,
                valid: g.valid,
                stamp: stamp(ns),
            }
        })
        .collect()
}

/// Every entry of the kernel's tables.
pub fn every_entry() -> Vec<Entry> {
    stamped(
        entries::six_mechanisms()
            .into_iter()
            .map(|(_, given)| given)
            .collect(),
    )
}

/// A party the kernel named: the one a role is assigned to.
pub fn assignee(items: &[Entry]) -> Party {
    for item in items {
        if let Written::Parties {
            agreement: _,
            entry:
                PartiesEntry::RoleAssigned {
                    role: _,
                    party,
                    effective_at: _,
                },
        } = &item.occurrence.written
        {
            return party.clone();
        }
    }
    panic!("the parties' entries assign a role to a party")
}

/// Entries as the step takes them: on one flow, spoken by one party, each reportive.
pub fn records<'a>(items: &'a [Entry], flow: &'a Flow, party: &'a Party) -> Vec<Record<'a>> {
    items
        .iter()
        .map(|item| Record {
            occurrence: &item.occurrence,
            valid: &item.valid,
            flow,
            stamp: &item.stamp,
            party,
            force: Force::Reportive,
        })
        .collect()
}

pub fn subject_of(item: &Entry) -> Subject {
    Subject::of(&item.occurrence.written)
}

/// Steps entries on one flow, spoken by one party, into a new state.
pub fn stepped(latent: &Latent, items: &[Entry], flow: &Flow, party: &Party) -> LatentState {
    let mut state = LatentState::new();
    latent
        .advance(&mut state, &records(items, flow, party))
        .expect("the entries step");
    state
}

/// The view of no record, which a state stands at once it has passed it.
pub fn a_view() -> View {
    View::under(
        in_force(Vec::new(), Vec::new()).expect("a catalog of nothing is in force"),
        writers(Vec::new()).expect("no writers is a statement of writers"),
        Terms::none(),
    )
}

/// Every subject's state and contribution, and the universe, as bits.
pub fn bits(state: &LatentState) -> (Vec<u32>, Vec<i16>, Vec<i64>) {
    let mut values = Vec::new();
    let mut contributions = Vec::new();
    for kept in state.subjects() {
        values.extend(kept.state().iter().map(|v| v.to_bits()));
        contributions.extend_from_slice(kept.contribution());
    }
    (values, contributions, state.universe().to_vec())
}
