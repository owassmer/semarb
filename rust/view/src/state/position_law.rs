//! The conservation law's standing state for one account's positions (ACCEPTANCE B2).
//!
//! As for cash ([`super::law`]), the law is a state and its steps. The state is the opening
//! inventory, the position postings that came after it, what they make of every instrument
//! (`running`), how the inventory the account holds now compares with that, and which postings
//! after the opening do not yet hold to their terms. A record received steps it: a posting, its
//! inputs, its cause, an inventory, one instrument restated. A step reads the state and the one
//! record: its cost does not grow with the account's history.
//!
//! The account is established while the inventory it holds now is the opening's plus the
//! postings after the opening received before that inventory. An inventory they do not explain
//! leaves it pending until the venue states one they do. Every inventory the venue stated is
//! still held to the postings: one that was, at no point between the inventory before it and the
//! one after, the opening plus the postings received by then, is kept by its cut in
//! [`PositionLaw::never`]. It blocks nothing once a later inventory is explained, and it is
//! never dropped: a movement the venue posted nothing for stays named.
//!
//! [`PositionLaw::derive`] states the same law over the whole ledger. It is what the state is
//! where a record changes what an earlier step read, and what every step is held equal to
//! ([`View::check_position_laws`]).
use std::collections::{BTreeMap, BTreeSet};

use exact::certificate::{RejectReason, Verdict};
use exact::conservation::{
    conservation_admits, explained_from, explained_posting, explained_statement, Coordinate,
};
use exact::num::Q;

use super::{
    place_bounded, AccountPositions, ClockBound, ClockBounds, Key, Placeable, Placement, Stated,
    View,
};

/// How many of each record the state has read ([`super::law::Seen`]).
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct PositionsSeen {
    pub postings: u64,
    pub inputs: usize,
    pub causes: usize,
    pub snapshots: usize,
    pub attestations: u64,
    pub statement: Option<u64>,
}

impl PositionsSeen {
    fn of(ledger: &AccountPositions) -> Self {
        Self {
            postings: ledger.postings_held,
            inputs: ledger.posting_inputs.len(),
            causes: ledger.posting_terms.len(),
            snapshots: ledger.snapshots.len(),
            attestations: ledger.attestations_held,
            statement: ledger.inventory_cut,
        }
    }
}

/// An inventory the postings received before it did not explain: where it began to stand, the
/// inventory before it, and what it states less what they give, instrument by instrument.
#[derive(Clone, PartialEq, Eq)]
pub struct PositionFigure {
    pub start: u64,
    pub back_to: u64,
    pub short: BTreeMap<Key, Q>,
}

/// One record of an account's positions, as a step reads it.
pub(super) enum Brought<'a> {
    Posting(Key, &'a str),
    Inputs(&'a str),
    Cause(Key, &'a str),
    Inventory,
    Attested(Key),
    Order(&'a str),
    Submissions,
    Rest,
}

/// The law's state for one account's positions.
#[derive(Clone, Default)]
pub struct PositionLaw {
    pub(super) seen: PositionsSeen,
    /// A record changed what a step read: nothing below is read until derived.
    pub(super) stale: bool,
    pub(super) custody: Option<u64>,
    pub(super) clock: Option<ClockBound>,
    pub(super) clock_read: bool,
    /// Whether each order a posting names was the desk's when the state last read it.
    pub(super) orders: BTreeMap<String, bool>,
    /// The instrument each posting id is of. One id under two instruments is not stepped.
    pub(super) keys: BTreeMap<String, Key>,
    pub(super) collided: bool,
    /// The opening: the first inventory kept since custody began that places every posting
    /// received so far, while [`Self::unplaced`] is empty.
    pub(super) opening: Option<u64>,
    /// The postings received after the opening that nothing yet places against it. While there
    /// is one, the account has no opening.
    pub(super) unplaced: BTreeSet<(Key, String)>,
    /// The postings after the opening, by the cut each was received at.
    pub(super) after: BTreeSet<(u64, Key, String)>,
    /// The opening's quantity plus every posting after it, for each instrument where that is
    /// not zero.
    pub(super) running: BTreeMap<Key, Q>,
    /// The postings after the opening received at or after the current inventory, summed by
    /// instrument: the inventory does not reflect them.
    pub(super) since: BTreeMap<Key, Q>,
    /// The current inventory's cut, as the state read it.
    pub(super) statement: Option<u64>,
    /// The instruments of the current inventory whose attestation it pins is not held.
    pub(super) unpinned: BTreeSet<Key>,
    /// The instruments the current inventory states otherwise than the postings give.
    pub(super) mismatched: BTreeSet<Key>,
    /// The latest inventory kept, where the postings received before it did not explain it.
    pub(super) figure: Option<PositionFigure>,
    /// Every inventory kept after the opening that the postings never explained while it stood.
    pub never: BTreeSet<u64>,
    /// The postings after the opening that do not hold to their terms as last read.
    pub(super) unsettled: BTreeSet<(Key, String)>,
    /// How many postings after the opening apply each term to each occurrence, by instrument.
    pub(super) applications: BTreeMap<(Key, u64, u64), u64>,
    pub(super) duplicated: BTreeSet<Key>,
    /// How many times the fold derived this state over the ledger.
    pub derived: u64,
}

fn nonzero(map: &mut BTreeMap<Key, Q>, key: &Key, add: &Q) {
    let sum = match map.get(key) {
        Some(held) => held.add(add),
        None => add.clone(),
    };
    if sum.is_zero() {
        map.remove(key);
    } else {
        map.insert(key.clone(), sum);
    }
}

impl PositionLaw {
    pub(super) fn current(
        &self,
        ledger: &AccountPositions,
        custody: Option<u64>,
        clock: Option<ClockBound>,
    ) -> bool {
        !self.stale
            && !self.collided
            && self.seen == PositionsSeen::of(ledger)
            && self.custody == custody
            && (!self.clock_read || self.clock == clock)
    }

    /// The account's opening inventory.
    pub fn opening(&self) -> Option<u64> {
        self.opening.filter(|_| self.unplaced.is_empty())
    }

    /// What the law holds. Two states that agree here give every reader the same answer.
    pub(super) fn same(&self, other: &Self) -> bool {
        if self.custody != other.custody || self.opening() != other.opening() {
            return false;
        }
        if self.opening().is_none() {
            return true;
        }
        self.after == other.after
            && self.running == other.running
            && self.since == other.since
            && self.statement == other.statement
            && self.unpinned == other.unpinned
            && self.mismatched == other.mismatched
            && self.figure == other.figure
            && self.never == other.never
            && self.unsettled == other.unsettled
            && self.applications == other.applications
            && self.duplicated == other.duplicated
    }

    fn desk(&mut self, view: &View, origin: &str, account: &str, order: &str) -> bool {
        match self.orders.get(order) {
            Some(desk) => *desk,
            None => {
                let desk = view.desk_order(origin, account, order);
                self.orders.insert(order.to_owned(), desk);
                desk
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn place(
        &mut self,
        view: &View,
        origin: &str,
        account: &str,
        ledger: &AccountPositions,
        id: &str,
        received: u64,
        at: &Stated<'_>,
        clock: Option<ClockBound>,
        bounds: &ClockBounds,
    ) -> Placement {
        let inputs = ledger.posting_inputs.get(id);
        let own = match inputs.and_then(|inputs| inputs.order_id.as_deref()) {
            Some(order) => self.desk(view, origin, account, order),
            None => false,
        };
        let (placement, read) = place_bounded(
            &Placeable {
                cut: received,
                booked: inputs.and_then(|inputs| inputs.effective_at.as_ref()),
                own,
            },
            at,
            bounds,
        );
        if read {
            self.clock_read = true;
            self.clock = clock;
        }
        placement
    }

    fn opened<'a>(&self, ledger: &'a AccountPositions) -> Option<(Stated<'a>, &'a BTreeMap<Key, Q>)> {
        let cut = self.opening?;
        let (wall, quantities) = ledger.snapshots.get(&cut)?;
        Some((
            Stated {
                cut,
                received_wall_ns: *wall,
                as_of: None,
            },
            quantities,
        ))
    }

    /// The law over the whole ledger.
    pub(super) fn derive(view: &View, origin: &str, account: &str, ledger: &AccountPositions) -> Self {
        let (custody, clock) = view.law_basis(origin);
        let mut law = Self {
            seen: PositionsSeen::of(ledger),
            custody,
            statement: ledger.inventory_cut,
            ..Self::default()
        };
        for (key, position) in &ledger.positions {
            for id in position.postings.keys() {
                if law.keys.insert(id.clone(), key.clone()).is_some() {
                    law.collided = true;
                }
            }
        }
        let Some(custody) = custody else {
            return law;
        };
        'snapshots: for (cut, (wall, _)) in ledger.snapshots.range(custody..) {
            let at = Stated {
                cut: *cut,
                received_wall_ns: *wall,
                as_of: None,
            };
            let bounds = ClockBounds::of(&at, clock);
            for position in ledger.positions.values() {
                for (id, quantity) in &position.postings {
                    if quantity.is_zero() {
                        continue;
                    }
                    let Some(received) = position.received.get(id) else {
                        continue 'snapshots;
                    };
                    if law.place(view, origin, account, ledger, id, *received, &at, clock, &bounds)
                        == Placement::Unplaced
                    {
                        continue 'snapshots;
                    }
                }
            }
            law.opening = Some(*cut);
            break;
        }
        let Some((at, opened)) = law.opened(ledger) else {
            return law;
        };
        let opening = at.cut;
        let bounds = ClockBounds::of(&at, clock);
        for (key, position) in &ledger.positions {
            for id in position.postings.keys() {
                let Some(received) = position.received.get(id) else {
                    continue;
                };
                if law.place(view, origin, account, ledger, id, *received, &at, clock, &bounds)
                    == Placement::After
                {
                    law.after.insert((*received, key.clone(), id.clone()));
                }
            }
        }
        for (key, quantity) in opened {
            nonzero(&mut law.running, key, quantity);
        }
        let after: Vec<(u64, Key, String)> = law.after.iter().cloned().collect();
        let mut next = 0;
        let mut before = opening;
        let later = match opening.checked_add(1) {
            Some(first) => ledger.snapshots.range(first..),
            None => ledger.snapshots.range(opening..opening),
        };
        for (cut, (_, quantities)) in later {
            while let Some((_, key, id)) = after.get(next).filter(|(received, ..)| received < cut) {
                law.add_running(ledger, key, id);
                next += 1;
            }
            let short = law.short_of(quantities);
            law.figure_stated(ledger, *cut, before, short);
            before = *cut;
        }
        while let Some((_, key, id)) = after.get(next) {
            law.add_running(ledger, key, id);
            next += 1;
        }
        if let Some(statement) = law.statement {
            for (_, key, id) in after.iter().filter(|(received, ..)| *received >= statement) {
                if let Some(quantity) = ledger.positions.get(key).and_then(|p| p.postings.get(id)) {
                    nonzero(&mut law.since, key, quantity);
                }
            }
        }
        law.read_current(ledger);
        for (_, key, id) in &after {
            law.entered(view, origin, ledger, key, id);
        }
        law
    }

    fn add_running(&mut self, ledger: &AccountPositions, key: &Key, id: &str) {
        if let Some(quantity) = ledger.positions.get(key).and_then(|p| p.postings.get(id)) {
            nonzero(&mut self.running, key, quantity);
        }
    }

    /// What `quantities` states less what the postings give, where they differ.
    fn short_of(&self, quantities: &BTreeMap<Key, Q>) -> BTreeMap<Key, Q> {
        let mut short = BTreeMap::new();
        for (key, quantity) in quantities {
            nonzero(&mut short, key, quantity);
        }
        for (key, quantity) in &self.running {
            nonzero(&mut short, key, &quantity.neg());
        }
        short
    }

    /// An inventory kept at `cut`, different from the one before it (kept at `before`), with
    /// what it states less what the postings received before it give. The inventory that stood
    /// until now is settled first: explained at some point while it stood, or never.
    fn figure_stated(
        &mut self,
        ledger: &AccountPositions,
        cut: u64,
        before: u64,
        short: BTreeMap<Key, Q>,
    ) {
        if let Some(figure) = self.figure.take() {
            if !self.explained_while_standing(ledger, &figure, cut) {
                self.never.insert(figure.start);
            }
        }
        if !short.is_empty() {
            self.figure = Some(PositionFigure {
                start: cut,
                back_to: before,
                short,
            });
        }
    }

    /// Whether `figure` was, at some point between the inventory before it and `until`, the
    /// opening plus the postings received by then: after it began to stand (it was served ahead
    /// of a posting it reflects) or before (it was served behind one).
    fn explained_while_standing(
        &self,
        ledger: &AccountPositions,
        figure: &PositionFigure,
        until: u64,
    ) -> bool {
        let quantity = |key: &Key, id: &String| {
            ledger.positions.get(key).and_then(|p| p.postings.get(id))
        };
        let start = (figure.start, Key::default(), String::new());
        let mut ahead = figure.short.clone();
        for (_, key, id) in self
            .after
            .range(start.clone()..(until, Key::default(), String::new()))
        {
            if let Some(quantity) = quantity(key, id) {
                nonzero(&mut ahead, key, &quantity.neg());
                if ahead.is_empty() {
                    return true;
                }
            }
        }
        let mut behind = figure.short.clone();
        for (_, key, id) in self
            .after
            .range((figure.back_to, Key::default(), String::new())..start)
            .rev()
        {
            if let Some(quantity) = quantity(key, id) {
                nonzero(&mut behind, key, quantity);
                if behind.is_empty() {
                    return true;
                }
            }
        }
        false
    }

    /// Whether the latest inventory kept is one the postings have not explained so far.
    pub fn standing_unexplained(&self, ledger: &AccountPositions) -> bool {
        self.figure
            .as_ref()
            .is_some_and(|figure| !self.explained_while_standing(ledger, figure, u64::MAX))
    }

    fn read_key(&mut self, ledger: &AccountPositions, key: &Key) {
        let pinned = ledger.inventory.as_ref().and_then(|inventory| inventory.get(key));
        let zero = Q::zero();
        // What the postings give at the inventory: the opening's quantity and every posting
        // after it, less those the inventory does not reflect.
        let mut state = explained_from(match self.running.get(key) {
            Some(running) => running,
            None => &zero,
        });
        if let Some(since) = self.since.get(key) {
            state = explained_posting(&state, &since.neg());
        }
        let held = match pinned {
            Some(pinned) => {
                match ledger
                    .positions
                    .get(key)
                    .and_then(|position| position.attestation.as_ref())
                    .filter(|record| record.cut >= *pinned)
                {
                    Some(record) => {
                        self.unpinned.remove(key);
                        &record.qty
                    }
                    None => {
                        self.unpinned.insert(key.clone());
                        &zero
                    }
                }
            }
            None => {
                self.unpinned.remove(key);
                &zero
            }
        };
        if conservation_admits(&explained_statement(Coordinate::Position, &state, held)) {
            self.mismatched.remove(key);
        } else {
            self.mismatched.insert(key.clone());
        }
    }

    /// The current inventory against what the postings received before it give: every
    /// instrument it names, and every one they leave a quantity in.
    fn read_current(&mut self, ledger: &AccountPositions) {
        self.unpinned.clear();
        self.mismatched.clear();
        let mut keys: BTreeSet<Key> = self.running.keys().cloned().collect();
        keys.extend(self.since.keys().cloned());
        if let Some(inventory) = &ledger.inventory {
            keys.extend(inventory.keys().cloned());
        }
        for key in keys {
            self.read_key(ledger, &key);
        }
    }

    /// Posting `id` of `key` is after the opening: its application is counted once its cause is
    /// held, and it is held to its term.
    fn entered(&mut self, view: &View, origin: &str, ledger: &AccountPositions, key: &Key, id: &str) {
        self.applied(ledger, key, id);
        self.settle(view, origin, ledger, key, id);
    }

    fn applied(&mut self, ledger: &AccountPositions, key: &Key, id: &str) {
        let Some(evidence) = ledger.posting_terms.get(&(key.clone(), id.to_owned())) else {
            return;
        };
        let count = self
            .applications
            .entry((key.clone(), evidence.occurrence_id, evidence.term_id))
            .or_insert(0);
        if let Some(next) = count.checked_add(1) {
            *count = next;
        }
        if *count > 1 {
            self.duplicated.insert(key.clone());
        }
    }

    fn settle(&mut self, view: &View, origin: &str, ledger: &AccountPositions, key: &Key, id: &str) {
        let entry = (key.clone(), id.to_owned());
        if conservation_admits(&view.position_posting_term(origin, ledger, key, id)) {
            self.unsettled.remove(&entry);
        } else {
            self.unsettled.insert(entry);
        }
    }

    /// The postings not yet held to their terms, read again: a cause, an occurrence, a term or
    /// a source received since may settle one.
    pub(super) fn resettle(&mut self, view: &View, origin: &str, ledger: &AccountPositions) {
        if self.unsettled.is_empty() {
            return;
        }
        let settled: Vec<(Key, String)> = self
            .unsettled
            .iter()
            .filter(|(key, id)| {
                conservation_admits(&view.position_posting_term(origin, ledger, key, id))
            })
            .cloned()
            .collect();
        for entry in settled {
            self.unsettled.remove(&entry);
        }
    }

    fn add_after(
        &mut self,
        view: &View,
        origin: &str,
        ledger: &AccountPositions,
        key: &Key,
        id: &str,
        received: u64,
    ) {
        if !self.after.insert((received, key.clone(), id.to_owned())) {
            return;
        }
        if let Some(quantity) = ledger.positions.get(key).and_then(|p| p.postings.get(id)) {
            nonzero(&mut self.running, key, quantity);
            if self.statement.is_some_and(|statement| received >= statement) {
                nonzero(&mut self.since, key, quantity);
            }
        }
        self.entered(view, origin, ledger, key, id);
    }

    /// One record of the account's positions was received at `cut`, later than every record the
    /// state has read. False where the step does not decide the state and it is derived.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn step(
        &mut self,
        view: &View,
        origin: &str,
        account: &str,
        ledger: &AccountPositions,
        brought: &Brought<'_>,
        cut: u64,
        clock: Option<ClockBound>,
    ) -> bool {
        let now = PositionsSeen::of(ledger);
        let was = self.seen;
        self.seen = now;
        if self.clock_read && self.clock != clock {
            return false;
        }
        match brought {
            Brought::Posting(key, id) => {
                if now.postings == was.postings {
                    return true;
                }
                if self.keys.insert((*id).to_owned(), key.clone()).is_some() {
                    self.collided = true;
                    return false;
                }
                self.posting_placed(view, origin, account, ledger, key, id, clock)
            }
            Brought::Inputs(id) => {
                if now.inputs == was.inputs {
                    return true;
                }
                let Some(key) = self.keys.get(*id).cloned() else {
                    // The posting itself is not received yet; its inputs are read when it is.
                    return true;
                };
                if self.opening.is_none() {
                    // What the inputs state may place the posting against an inventory that
                    // did not open the account.
                    return self.custody.is_none_or(|custody| {
                        ledger.snapshots.range(custody..).next().is_none()
                    });
                }
                self.unplaced.remove(&(key.clone(), (*id).to_owned()));
                self.posting_placed(view, origin, account, ledger, &key, id, clock)
            }
            Brought::Cause(key, id) => {
                if now.causes == was.causes {
                    return true;
                }
                let received = ledger
                    .positions
                    .get(key)
                    .and_then(|position| position.received.get(*id));
                if let Some(received) = received {
                    if self.after.contains(&(*received, key.clone(), (*id).to_owned())) {
                        self.applied(ledger, key, id);
                    }
                }
                true
            }
            Brought::Inventory => self.inventory_received(ledger, cut, was),
            Brought::Attested(key) => {
                if self.opening.is_some() {
                    self.read_key(ledger, key);
                }
                true
            }
            Brought::Order(order) => self
                .orders
                .get(*order)
                .is_none_or(|desk| *desk == view.desk_order(origin, account, order)),
            Brought::Submissions => self
                .orders
                .iter()
                .all(|(order, desk)| *desk == view.desk_order(origin, account, order)),
            Brought::Rest => true,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn posting_placed(
        &mut self,
        view: &View,
        origin: &str,
        account: &str,
        ledger: &AccountPositions,
        key: &Key,
        id: &str,
        clock: Option<ClockBound>,
    ) -> bool {
        let Some(position) = ledger.positions.get(key) else {
            return false;
        };
        let (Some(quantity), Some(received)) = (position.postings.get(id), position.received.get(id))
        else {
            return false;
        };
        if self.statement.is_some_and(|statement| *received < statement) {
            return false;
        }
        // A posting never makes an earlier inventory the opening: it can only leave the one
        // that is unplaced.
        let Some((at, _)) = self.opened(ledger) else {
            return true;
        };
        let bounds = ClockBounds::of(&at, clock);
        match self.place(view, origin, account, ledger, id, *received, &at, clock, &bounds) {
            Placement::Within => true,
            Placement::After => {
                self.add_after(view, origin, ledger, key, id, *received);
                true
            }
            Placement::Unplaced => {
                if !quantity.is_zero() {
                    self.unplaced.insert((key.clone(), id.to_owned()));
                }
                true
            }
        }
    }

    fn inventory_received(&mut self, ledger: &AccountPositions, cut: u64, was: PositionsSeen) -> bool {
        if ledger.inventory_cut != Some(cut) || was.statement.is_some_and(|read| read > cut) {
            return false;
        }
        // An inventory received while a posting stands unplaced may be the account's opening.
        if !self.unplaced.is_empty() {
            return false;
        }
        self.statement = Some(cut);
        let Some(custody) = self.custody else {
            return true;
        };
        if cut < custody {
            return true;
        }
        let kept = ledger
            .snapshots
            .get(&cut)
            .filter(|_| ledger.snapshots.len() != was.snapshots)
            .map(|(_, quantities)| quantities);
        if self.opening.is_none() {
            let Some(quantities) = kept else {
                return true;
            };
            // Every posting was received before this inventory, so it places each within it.
            self.opening = Some(cut);
            self.after.clear();
            self.running.clear();
            self.since.clear();
            self.figure = None;
            self.never.clear();
            self.unsettled.clear();
            self.applications.clear();
            self.duplicated.clear();
            for (key, quantity) in quantities {
                nonzero(&mut self.running, key, quantity);
            }
            self.read_current(ledger);
            return true;
        }
        // The inventory reflects every posting received before it; one received in the same
        // receipt, at its cut, it does not.
        self.since.clear();
        let at = (cut, Key::default(), String::new());
        let same_cut: Vec<(Key, String)> = self
            .after
            .range(at..)
            .map(|(_, key, id)| (key.clone(), id.clone()))
            .collect();
        for (key, id) in &same_cut {
            if let Some(quantity) = ledger.positions.get(key).and_then(|p| p.postings.get(id)) {
                nonzero(&mut self.since, key, quantity);
            }
        }
        if let Some(quantities) = kept {
            let mut short = self.short_of(quantities);
            for (key, quantity) in &self.since {
                nonzero(&mut short, key, quantity);
            }
            let Some(before) = ledger.snapshots.range(..cut).next_back().map(|(cut, _)| *cut) else {
                return false;
            };
            self.figure_stated(ledger, cut, before, short);
        }
        self.read_current(ledger);
        true
    }

    /// The law's verdict on the account's positions (ACCEPTANCE B2).
    pub(super) fn verdict(&self, view: &View, origin: &str, ledger: &AccountPositions) -> Verdict<Q> {
        let pending = Verdict::Rejected {
            reason: RejectReason::IncompleteHistory,
        };
        if !ledger.conflicts.is_empty() {
            return Verdict::Rejected {
                reason: RejectReason::AccountConflict,
            };
        }
        if self.custody.is_none() || self.opening().is_none() {
            return pending;
        }
        if ledger.inventory_cut.is_none() {
            return Verdict::Rejected {
                reason: RejectReason::AttestationMissing,
            };
        }
        if !self.unpinned.is_empty() || !self.mismatched.is_empty() {
            return pending;
        }
        let keys: BTreeSet<&Key> = self
            .unsettled
            .iter()
            .map(|(key, _)| key)
            .chain(self.duplicated.iter())
            .collect();
        for key in keys {
            let from = (key.clone(), String::new());
            for (_, id) in self
                .unsettled
                .range(from..)
                .take_while(|(unsettled, _)| unsettled == key)
            {
                let check = view.position_posting_term(origin, ledger, key, id);
                if !conservation_admits(&check) {
                    return check;
                }
            }
            if self.duplicated.contains(key) {
                return Verdict::Rejected {
                    reason: RejectReason::DuplicatePosting,
                };
            }
        }
        Verdict::Established { checked: Q::zero() }
    }
}

crate::encoding::record!(PositionsSeen { postings, inputs, causes, snapshots, attestations, statement });
crate::encoding::record!(PositionFigure { start, back_to, short });
crate::encoding::record!(PositionLaw { seen, stale, custody, clock, clock_read, orders, keys, collided, opening, unplaced, after, running, since, statement, unpinned, mismatched, figure, never, unsettled, applications, duplicated, derived });
