//! The conservation law's standing state for one cash ledger (ACCEPTANCE B2).
//!
//! The law is a state and its steps. The state is where the account opened, the postings that
//! came after the opening, and how far the statements since have been explained
//! (`exact::conservation::Explained`). A statement received steps it by the postings since the
//! last one ([`CashLaw::statement_received`]); a posting received is placed against the opening
//! and waits for the next statement ([`CashLaw::posting_received`]). A step reads the state and
//! the one record received: its cost does not grow with the account's history.
//!
//! [`CashLaw::derive`] states the same law over the whole ledger. It is what the state is where
//! a record changes what an earlier placement read (a posting restated, an order found to be the
//! desk's, the clock bound, custody), and what every step is held equal to under
//! `debug_assertions`, on every account event of every fold the tests run.
use std::collections::{BTreeMap, BTreeSet};

use exact::certificate::{RejectReason, Verdict};
use exact::conservation::{
    conservation_admits, explained_from, explained_posting, explained_statement, Coordinate,
};
use exact::num::Q;

use super::{
    place_bounded, AccountLedger, ClockBound, ClockBounds, Placement, PoolCause, Stated,
    Unexplained, View,
};

/// How many of each record the state has read. A count the ledger has moved past says a record
/// arrived that no step took, and the state is then derived, never read as it stands.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Seen {
    pub postings: usize,
    pub statements: usize,
    pub fee_inputs: usize,
    pub posting_inputs: usize,
    pub posting_terms: usize,
    pub execution_postings: usize,
}

impl Seen {
    fn of(ledger: &AccountLedger) -> Self {
        Self {
            postings: ledger.postings.len(),
            statements: ledger.cash_attestations.len(),
            fee_inputs: ledger.order_fee_inputs.len(),
            posting_inputs: ledger.posting_inputs.len(),
            posting_terms: ledger.posting_terms.len(),
            execution_postings: ledger.execution_postings.len(),
        }
    }
}

/// The law's state for one cash ledger.
#[derive(Clone, Default)]
pub struct CashLaw {
    pub(super) seen: Seen,
    /// A record the state read was restated or withdrawn: nothing below is read until derived.
    pub(super) stale: bool,
    /// Where custody of the origin began, as the state read it.
    pub(super) custody: Option<u64>,
    /// The clock bound the placements that read one were made under.
    pub(super) clock: Option<ClockBound>,
    pub(super) clock_read: bool,
    /// Whether each order a posting names was the desk's when the state last read it.
    pub(super) orders: BTreeMap<String, bool>,
    /// The postings of orders the desk sent.
    pub own: BTreeSet<String>,
    /// Every posting, by the cut it was received at: a statement with no instant of its own
    /// reflects every posting received before it, so only those after it are read against it.
    pub(super) received: BTreeSet<(u64, String)>,
    /// The first statement of total cash received at or after custody began.
    pub(super) first: Option<u64>,
    /// The account's opening: the first statement since custody began that places every posting.
    pub opening: Option<u64>,
    /// The postings after the opening, by the cut each was received at.
    pub(super) after: BTreeSet<(u64, String)>,
    /// The last statement after the opening that the postings explained, and its total (the
    /// opening's, before any).
    pub(super) through: Option<u64>,
    pub(super) explained: Option<Q>,
    /// The first statement since the last explained one that the postings do not explain: the
    /// account is pending from there until a later statement is explained.
    pub(super) stopped: Option<u64>,
    /// The last statement after the opening the walk read.
    pub(super) last: Option<u64>,
    /// The total the venue states now, where the postings received before it did not explain it
    /// when it was first stated: it stands until the venue states another.
    pub(super) figure: Option<CashFigure>,
    /// Every total stated after the opening that the postings never explained while it stood:
    /// the cut each was first stated at. A later explained total re-establishes the account;
    /// these stay named.
    pub never: BTreeSet<u64>,
    /// How many times the fold derived this state over the ledger because a step did not
    /// decide it. Its growth against the account's records is the law's cost.
    pub derived: u64,
}

/// A total the postings received before it did not explain: where it began to stand, the
/// statement before it, the total, and that total less what the postings gave.
#[derive(Clone, PartialEq, Eq)]
pub struct CashFigure {
    pub start: u64,
    pub back_to: u64,
    pub total: Q,
    pub short: Q,
}

fn stated(cut: u64, ledger: &AccountLedger) -> Option<Stated<'_>> {
    let attested = ledger.cash_attestations.get(&cut)?;
    Some(Stated {
        cut,
        received_wall_ns: attested.received_wall_ns,
        as_of: attested.as_of.as_ref(),
    })
}

impl CashLaw {
    /// The state reads the ledger as it stands, under this custody and clock bound.
    pub(super) fn current(
        &self,
        ledger: &AccountLedger,
        custody: Option<u64>,
        clock: Option<ClockBound>,
    ) -> bool {
        !self.stale
            && self.seen == Seen::of(ledger)
            && self.custody == custody
            && (!self.clock_read || self.clock == clock)
    }

    /// What the law holds: the opening, the postings after it, and where the walk stands. Two
    /// states that agree here give every reader the same answer.
    pub(super) fn same(&self, other: &Self) -> bool {
        self.custody == other.custody
            && self.own == other.own
            && self.received == other.received
            && self.first == other.first
            && self.opening == other.opening
            && self.after == other.after
            && self.through == other.through
            && self.explained == other.explained
            && self.stopped == other.stopped
            && self.figure == other.figure
            && self.never == other.never
    }

    fn desk(&mut self, view: &View, ledger: &AccountLedger, id: &str) -> bool {
        match ledger.posting_order_id(id) {
            Some(order) => match self.orders.get(order) {
                Some(desk) => *desk,
                None => {
                    let desk = view.desk_submitted(ledger, order);
                    self.orders.insert(order.to_owned(), desk);
                    desk
                }
            },
            None => false,
        }
    }

    fn place(
        &mut self,
        ledger: &AccountLedger,
        id: &str,
        own: bool,
        at: &Stated<'_>,
        clock: Option<ClockBound>,
    ) -> Option<Placement> {
        self.place_bounded(ledger, id, own, at, clock, &ClockBounds::of(at, clock))
    }

    fn place_bounded(
        &mut self,
        ledger: &AccountLedger,
        id: &str,
        own: bool,
        at: &Stated<'_>,
        clock: Option<ClockBound>,
        bounds: &ClockBounds,
    ) -> Option<Placement> {
        let posting = ledger.postings.get(id)?;
        let (placement, read) = place_bounded(
            &super::Placeable {
                cut: posting.cut,
                booked: posting.effective_at.as_ref(),
                own,
            },
            at,
            bounds,
        );
        if read {
            self.clock_read = true;
            self.clock = clock;
        }
        Some(placement)
    }

    /// The law over the whole ledger: every posting's order read, the opening found among the
    /// statements since custody began, the postings after it, and every statement since walked.
    pub(super) fn derive(view: &View, ledger: &AccountLedger) -> Self {
        let (custody, clock) = view.law_basis(&ledger.origin);
        let mut law = Self {
            seen: Seen::of(ledger),
            custody,
            ..Self::default()
        };
        for (id, posting) in &ledger.postings {
            law.received.insert((posting.cut, id.clone()));
            if law.desk(view, ledger, id) {
                law.own.insert(id.clone());
            }
        }
        let Some(custody) = custody else {
            return law;
        };
        law.first = ledger
            .cash_attestations
            .range(custody..)
            .next()
            .map(|(cut, _)| *cut);
        'statements: for cut in ledger.cash_attestations.range(custody..).map(|(cut, _)| *cut) {
            let Some(at) = stated(cut, ledger) else {
                continue;
            };
            let bounds = ClockBounds::of(&at, clock);
            for (id, posting) in &ledger.postings {
                let own = law.own.contains(id);
                if !posting.amount.is_zero()
                    && law.place_bounded(ledger, id, own, &at, clock, &bounds)
                        == Some(Placement::Unplaced)
                {
                    continue 'statements;
                }
            }
            law.opening = Some(cut);
            break;
        }
        let Some(opening) = law.opening else {
            return law;
        };
        let Some(at) = stated(opening, ledger) else {
            return law;
        };
        let bounds = ClockBounds::of(&at, clock);
        for (id, posting) in &ledger.postings {
            let own = law.own.contains(id);
            if law.place_bounded(ledger, id, own, &at, clock, &bounds) == Some(Placement::After) {
                law.after.insert((posting.cut, id.clone()));
            }
        }
        law.explained = ledger
            .cash_attestations
            .get(&opening)
            .map(|attested| attested.total_cash.clone());
        let later: Vec<u64> = match opening.checked_add(1) {
            Some(next) => ledger
                .cash_attestations
                .range(next..)
                .map(|(cut, _)| *cut)
                .collect(),
            None => Vec::new(),
        };
        for cut in later {
            law.walk(ledger, cut);
        }
        law
    }

    /// The postings after the opening received between the last explained statement and the one
    /// at `cut`.
    fn between<'a>(
        &'a self,
        cut: u64,
    ) -> impl Iterator<Item = &'a (u64, String)> + 'a {
        let upper = (cut, String::new());
        match self.through {
            Some(through) => self.after.range((through, String::new())..upper),
            None => self.after.range(..upper),
        }
    }

    /// One statement after the opening. Explained by the last explained figure and every
    /// posting after the opening received since, it is where the next one starts from, and the
    /// account is established at it. Unexplained, the account is pending at it, until a later
    /// statement is explained: one that arrives ahead of the posting it reflects, or behind one
    /// it does not, is followed by one that reflects exactly what was received before it.
    fn walk(&mut self, ledger: &AccountLedger, cut: u64) -> bool {
        let back_to = match (self.last, self.opening) {
            (Some(last), _) => last,
            (None, Some(opening)) => opening,
            (None, None) => cut,
        };
        self.last = Some(cut);
        let (Some(previous), Some(later)) =
            (self.explained.clone(), ledger.cash_attestations.get(&cut))
        else {
            self.stopped = Some(cut);
            return false;
        };
        // The total that stood until now, if the venue now states another: explained at some
        // point while it stood, or never.
        if let Some(figure) = self.figure.take() {
            if figure.total == later.total_cash {
                self.figure = Some(figure);
            } else if !self.explained_while_standing(ledger, &figure, cut) {
                self.never.insert(figure.start);
            }
        }
        let mut state = explained_from(&previous);
        let mut expected = previous;
        for (_, id) in self.between(cut) {
            if let Some(posting) = ledger.postings.get(id) {
                state = explained_posting(&state, &posting.amount);
                expected = expected.add(&posting.amount);
            }
        }
        if conservation_admits(&explained_statement(
            Coordinate::Cash,
            &state,
            &later.total_cash,
        )) {
            self.explained = Some(later.total_cash.clone());
            self.through = Some(cut);
            self.stopped = None;
            self.figure = None;
            true
        } else {
            if self.stopped.is_none() {
                self.stopped = Some(cut);
            }
            if self.figure.is_none() {
                self.figure = Some(CashFigure {
                    start: cut,
                    back_to,
                    total: later.total_cash.clone(),
                    short: later.total_cash.sub(&expected),
                });
            }
            false
        }
    }

    /// Whether `figure` was, at some point between the statement before it and `until`, the
    /// last explained total plus the postings received by then: after it began to stand (it was
    /// stated ahead of a posting it reflects) or before (it was stated behind one).
    fn explained_while_standing(&self, ledger: &AccountLedger, figure: &CashFigure, until: u64) -> bool {
        let start = (figure.start, String::new());
        let mut ahead = figure.short.clone();
        for (_, id) in self.after.range(start.clone()..(until, String::new())) {
            if let Some(posting) = ledger.postings.get(id) {
                ahead = ahead.sub(&posting.amount);
                if ahead.is_zero() {
                    return true;
                }
            }
        }
        let from = match self.through {
            Some(through) if through > figure.back_to => through,
            Some(_) | None => figure.back_to,
        };
        let mut behind = figure.short.clone();
        for (_, id) in self.after.range((from, String::new())..start).rev() {
            if let Some(posting) = ledger.postings.get(id) {
                behind = behind.add(&posting.amount);
                if behind.is_zero() {
                    return true;
                }
            }
        }
        false
    }

    /// A statement of total cash received at `cut`, later than every record the state has read.
    /// False where the step does not decide the state and it is derived.
    pub(super) fn statement_received(&mut self, ledger: &AccountLedger, cut: u64) -> bool {
        let Some(counted) = self.seen.statements.checked_add(1) else {
            return false;
        };
        self.seen.statements = counted;
        if ledger.cash_attestations.keys().next_back() != Some(&cut) {
            return false;
        }
        let Some(custody) = self.custody else {
            return true;
        };
        if cut < custody {
            return true;
        }
        if self.first.is_none() {
            self.first = Some(cut);
        }
        match self.opening {
            Some(_) => {
                self.walk(ledger, cut);
                true
            }
            None => {
                // Every posting was received before this statement, so it places each within
                // itself unless it states an instant on the clock a posting is booked on.
                let Some(attested) = ledger.cash_attestations.get(&cut) else {
                    return false;
                };
                if attested.as_of.is_some() {
                    return false;
                }
                self.opening = Some(cut);
                self.explained = Some(attested.total_cash.clone());
                true
            }
        }
    }

    /// A posting received under an id the ledger did not hold, no earlier than every statement
    /// the state has read. False where the step does not decide the state and it is derived.
    pub(super) fn posting_received(
        &mut self,
        view: &View,
        ledger: &AccountLedger,
        id: &str,
        clock: Option<ClockBound>,
    ) -> bool {
        // A posting the ledger already held, delivered again (a venue's history is read whole on
        // every poll), changes nothing the state read.
        if self.seen == Seen::of(ledger) {
            return true;
        }
        let Some(counted) = self.seen.postings.checked_add(1) else {
            return false;
        };
        self.seen.postings = counted;
        let Some(posting) = ledger.postings.get(id) else {
            return false;
        };
        if ledger
            .cash_attestations
            .keys()
            .next_back()
            .is_some_and(|latest| posting.cut < *latest)
        {
            return false;
        }
        self.received.insert((posting.cut, id.to_owned()));
        let own = self.desk(view, ledger, id);
        if own {
            self.own.insert(id.to_owned());
        }
        // A posting never makes an earlier statement the opening: it can only leave the one
        // that is unplaced.
        let Some(opening) = self.opening else {
            return true;
        };
        let Some(at) = stated(opening, ledger) else {
            return false;
        };
        if self.clock_read && self.clock != clock {
            return false;
        }
        match self.place(ledger, id, own, &at, clock) {
            Some(Placement::Within) => true,
            Some(Placement::After) => {
                self.after.insert((posting.cut, id.to_owned()));
                true
            }
            Some(Placement::Unplaced) => posting.amount.is_zero(),
            None => false,
        }
    }

    /// A record linking posting `id` to an order was received. False where the order it now
    /// names changes what the state holds beyond that posting's own place after the opening.
    pub(super) fn posting_linked(
        &mut self,
        view: &View,
        ledger: &AccountLedger,
        id: &str,
        clock: Option<ClockBound>,
    ) -> bool {
        let now = Seen::of(ledger);
        if now.postings != self.seen.postings || now.statements != self.seen.statements {
            return false;
        }
        self.seen = now;
        let Some(posting) = ledger.postings.get(id) else {
            // The posting itself is not received yet; its order is read when it is.
            return true;
        };
        let was = self.own.contains(id);
        let own = self.desk(view, ledger, id);
        if was == own {
            return true;
        }
        if own {
            self.own.insert(id.to_owned());
        } else {
            self.own.remove(id);
        }
        // With statements before the opening, or none opening, the posting's new place may make
        // an earlier statement the opening.
        let Some(opening) = self.opening.filter(|opening| self.first == Some(*opening)) else {
            return false;
        };
        let Some(at) = stated(opening, ledger) else {
            return false;
        };
        if self.clock_read && self.clock != clock {
            return false;
        }
        let before = self.place(ledger, id, was, &at, clock);
        let after = self.place(ledger, id, own, &at, clock);
        if before == after {
            return true;
        }
        // Its place changed: a statement already walked, or the one the law stopped at, may
        // have read it.
        if self.stopped.is_some() || self.through.is_some_and(|through| posting.cut < through) {
            return false;
        }
        match after {
            Some(Placement::After) => {
                self.after.insert((posting.cut, id.to_owned()));
                true
            }
            Some(Placement::Within) => {
                self.after.remove(&(posting.cut, id.to_owned()));
                true
            }
            Some(Placement::Unplaced) | None => false,
        }
    }

    /// The venue restated order `order`. False where that changes whether it is the desk's.
    pub(super) fn order_stated(&self, view: &View, ledger: &AccountLedger, order: &str) -> bool {
        self.seen == Seen::of(ledger)
            && self
                .orders
                .get(order)
                .is_none_or(|desk| *desk == view.desk_submitted(ledger, order))
    }

    /// The desk's submissions on the account changed. False where an order a posting names
    /// became, or stopped being, the desk's.
    pub(super) fn submissions_changed(&self, view: &View, ledger: &AccountLedger) -> bool {
        self.seen == Seen::of(ledger)
            && self
                .orders
                .iter()
                .all(|(order, desk)| *desk == view.desk_submitted(ledger, order))
    }

    /// The cut the ledger's latest posting was received at.
    pub fn latest_received(&self) -> Option<u64> {
        self.received.iter().next_back().map(|(cut, _)| *cut)
    }

    /// The postings received after `cut`, in posting-id order.
    pub(super) fn received_after<'a>(
        &self,
        ledger: &'a AccountLedger,
        cut: u64,
    ) -> Vec<(&'a String, &'a super::PostingRecord)> {
        let Some(next) = cut.checked_add(1) else {
            return Vec::new();
        };
        let ids: BTreeSet<&String> = self
            .received
            .range((next, String::new())..)
            .map(|(_, id)| id)
            .collect();
        ids.into_iter()
            .filter_map(|id| ledger.postings.get_key_value(id))
            .collect()
    }

    /// The postings after the opening, in posting-id order.
    pub fn after<'a>(
        &self,
        ledger: &'a AccountLedger,
    ) -> Vec<(&'a String, &'a super::PostingRecord)> {
        let ids: BTreeSet<&String> = self.after.iter().map(|(_, id)| id).collect();
        ids.into_iter()
            .filter_map(|id| ledger.postings.get_key_value(id))
            .collect()
    }

    /// The law's verdict on the account's cash (ACCEPTANCE B2): each total stated after the
    /// opening that the account is established at is the last such total plus the postings
    /// after the opening received between the two, so it is the opening's plus every posting
    /// since. A total they do not explain leaves the account pending (the posting that explains
    /// it has not arrived, the statement was made before a posting already received, or the
    /// account moved without one), never refuted, since nothing states the postings are
    /// complete; it is pending until the venue states a total they do explain.
    /// Nothing before the opening is a condition. Where it does not hold: the verdict, and the
    /// step.
    pub(super) fn verdict(
        &self,
        ledger: &AccountLedger,
        clock: Option<ClockBound>,
    ) -> Result<Q, Box<(Verdict<Q>, PoolCause)>> {
        let pending = |cause| {
            Box::new((
                Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                },
                cause,
            ))
        };
        if !ledger.conflicts.is_empty() {
            return Err(Box::new((
                Verdict::Rejected {
                    reason: RejectReason::AccountConflict,
                },
                PoolCause::Conflict,
            )));
        }
        let Some(custody) = self.custody else {
            return Err(pending(PoolCause::NoCustody));
        };
        let (Some(opening), Some(explained)) = (self.opening, self.explained.as_ref()) else {
            return Err(pending(ledger.no_opening(custody, &self.own, clock)));
        };
        let Some(cut) = self.stopped else {
            return Ok(explained.clone());
        };
        let postings: Vec<(String, Q)> = self
            .between(cut)
            .filter_map(|(_, id)| {
                ledger
                    .postings
                    .get(id)
                    .map(|posting| (id.clone(), posting.amount.clone()))
            })
            .collect();
        let expected = postings
            .iter()
            .fold(explained.clone(), |sum, (_, amount)| sum.add(amount));
        let stated = match ledger.cash_attestations.get(&cut) {
            Some(later) => later.total_cash.clone(),
            None => expected.clone(),
        };
        Err(pending(PoolCause::Unexplained(Box::new(Unexplained {
            opening,
            cut,
            previous: explained.clone(),
            postings,
            difference: stated.sub(&expected),
            expected,
            stated,
        }))))
    }
}

crate::encoding::record!(Seen { postings, statements, fee_inputs, posting_inputs, posting_terms, execution_postings });
crate::encoding::record!(CashFigure { start, back_to, total, short });
