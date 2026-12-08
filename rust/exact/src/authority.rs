//! Authority: what the principal has permitted, and whether an act is within it.
//!
//! No act of the desk reaches a venue, a rail or a paid service without the principal's
//! permission on the tape. This module is `Authority.lean`: the scopes an act can have, a
//! mandate and its bounds, a stop, a mandate for recovery on a distressed account, the state
//! those make, and the three predicates a dispatch is held to. Every kind of act is here (an
//! order, a cancel, a transfer, an exercise, the desk's own paid work), and none is exempt.
//!
//! ## The principal's log
//!
//! The principal is a writer, and what it states is its own log. Issuing is one append: the
//! principal's signer signs each statement against the head of that log. So a statement is
//! what the principal signed, whole: what it says, and the statement it was issued after,
//! named by the digest of its signed bytes (the first names none). A statement's identity is
//! its own digest. The order of the principal's authority is then ancestry: one statement is
//! after another when it names it, or names one that is after it. That order is the
//! principal's. It is not the order in which the desk came to hold the statements: arrival on
//! the desk's tape is no part of what a writer wrote, here as for every other writer.
//!
//! A record supplies what the principal did not write:
//!
//! - **who attested it, and the digest of what they signed**: what the leaf that verified
//!   the signature established (`evidence::Attested`), or nothing. A statement nobody
//!   attested, or one another party attested, is held as that and has no authority, since
//!   every predicate asks that the attester is the principal;
//! - **the cut from which the desk has it**: a statement acts from the cut it is on the tape,
//!   and not before. That is all the cut says.
//!
//! **There is one law between statements: a stop blocks every mandate it is not an ancestor
//! of**, from the cut the desk has the stop. A mandate signed before a stop and first
//! delivered after it does not name the stop and is stopped. A mandate issued after the stop
//! names it, or a statement after it, and stands. Ancestry is witnessed through the
//! principal's statements the desk holds at the dispatch cut and through nothing else, so a
//! mandate whose path back to a stop is not yet on the tape is stopped until it is.
//!
//! Nothing else needs saying, and so nothing else is said. The same signed bytes observed
//! again are the same statement, from the cut the desk first had it. There is no sequence
//! number, so none can be reserved or shared, and no two statements have one account of what
//! is charged. That the principal's log has one successor to each head is the signer's to
//! hold, where statements are issued. The kernel has no rule for a log that broke it: each
//! statement it holds is a statement under the one law, so a stop that extends a head blocks
//! a mandate that extends the same head. What the kernel is held to is that its answer is
//! the same under every order of delivery, once the same statements are on the tape.
//!
//! **Usage is the charges.** What a mandate has been used for is a fold of the acts charged
//! to it: the attempts are their count and the cumulative worst loss is their sum.
//!
//! ## Where this differs from the Lean
//!
//! - `Authority.lean` orders a stop against a mandate by `issuedAtCut`, the cut on the desk's
//!   tape, and uses the same cut for when each is available. Those are two things, as above:
//!   the order is the principal's, and the cut is the desk's. With one for both, a mandate
//!   signed before a stop and delivered after it would be a mandate issued after the stop.
//!   The Lean's obligation is that delivery and restatement preserve the principal's order.
//! - A statement has no identifier beside the digest of what was signed. The Lean's
//!   `mandateId` is that digest.
//! - The notional an act may have is a `PosQ` and the attempts a `PosMag`, which are
//!   `0 < maxNotionalPerAct` and `0 < maxAttempts`.
//! - `Admits` is `admitsRiskBudgeted` and `riskBudgetLimit` as one thing: a limit on a basis a
//!   mandate does not admit is a number that limits nothing.
//! - `max_loss` and `max_recovery_loss` are not negative, held by the one constructor.
//!
//! ## The form of a statement
//!
//! These are the desk's own words, so their form is fixed here and not described by a row. A
//! product is an array of its parts in order. A sum is a number that says which, then that
//! one's parts. A name is its registry and its code, two texts. A digest is its 32 bytes as
//! 64 lowercase hexadecimal digits. A natural number is its decimal digits; an integer is
//! those after a `-` where it is negative; a rational is an integer over a natural number
//! that is not zero, so every rational has a form, which a decimal does not give it. An
//! instant is its clock, its nanoseconds and its step. `statement_to` gives the tree of a
//! statement and `statement_from` reads it back, and the two are held to each other by the
//! tests.
//!
//! A principal's frame is the statement beside its attestation's bytes, and so is the frame of
//! an instruction of the desk's (`instruct`). The kernel holds that the attestation is there
//! as text. Whose it is, and the digest of the bytes it is over, is what the leaf
//! established, and reaches the fold with the record.

use alloc::vec::Vec;

use crate::decimal::digit;
use crate::description::Code;
use crate::evidence::Attested;
use crate::history::DeskWorkKind;
use crate::instant::{Precision, UtcInstant};
use crate::name::{Agreement, Asset, Clock, Party, Protocol, Scoped, Source, Step};
use crate::num::{Cmp, DivRem, Int, Mag, PosMag, PosQ, Sign, Q};
use crate::opt::Opt;
use crate::schema::{Digest, ProvisionId, Route};
use crate::text::Text;
use crate::tree::Node;

/// What an act is, as a mandate covers it. A cancel is its own scope, so a mandate to cancel
/// never admits an order.
#[derive(Clone, PartialEq, Eq)]
pub enum ActScope {
    OrderOnRoute {
        route: Route,
        protocol: Protocol,
        step: Step,
    },
    CancelOnRoute {
        route: Route,
        protocol: Protocol,
    },
    TransferOnRail {
        rail: Agreement,
        from_account: Agreement,
        to_account: Agreement,
        asset: Asset,
    },
    Exercise {
        account: Agreement,
        agreement: Agreement,
        provision: ProvisionId,
    },
    DeskWork {
        kind: DeskWorkKind,
        cost_asset: Asset,
    },
}

/// What the claim behind an act rests on: constraints alone, or also a calibrated law, with
/// the downside it budgets.
#[derive(Clone, PartialEq, Eq)]
pub enum ClaimBasis {
    Certified,
    RiskBudgeted { downside_budget: Q },
}

/// Which bases a mandate admits: certified claims only, or risk-budgeted ones too, up to a
/// downside.
#[derive(Clone, PartialEq, Eq)]
pub enum Admits {
    CertifiedOnly,
    RiskBudgetedUpTo { limit: Q },
}

/// The bounds a mandate sets: the most its acts may lose together, the most one act may be,
/// how many attempts, the window it is valid in, and the bases it admits.
#[derive(Clone, PartialEq, Eq)]
pub struct MandateBounds {
    max_loss: Q,
    max_notional_per_act: PosQ,
    max_attempts: PosMag,
    valid_from: UtcInstant,
    valid_until: UtcInstant,
    admits: Admits,
}

impl MandateBounds {
    /// These bounds, where the loss they allow is not negative.
    pub fn of(
        max_loss: Q,
        max_notional_per_act: PosQ,
        max_attempts: PosMag,
        valid_from: UtcInstant,
        valid_until: UtcInstant,
        admits: Admits,
    ) -> Option<MandateBounds> {
        if max_loss.is_negative() {
            None
        } else {
            Some(MandateBounds {
                max_loss,
                max_notional_per_act,
                max_attempts,
                valid_from,
                valid_until,
                admits,
            })
        }
    }

    pub fn max_loss(&self) -> &Q {
        &self.max_loss
    }

    pub fn max_notional_per_act(&self) -> &PosQ {
        &self.max_notional_per_act
    }

    pub fn max_attempts(&self) -> &PosMag {
        &self.max_attempts
    }

    pub fn valid_from(&self) -> &UtcInstant {
        &self.valid_from
    }

    pub fn valid_until(&self) -> &UtcInstant {
        &self.valid_until
    }

    pub fn admits(&self) -> &Admits {
        &self.admits
    }
}

/// A mandate, as the principal states it: the acts it covers and its bounds.
#[derive(Clone, PartialEq, Eq)]
pub struct Mandate {
    pub covered_acts: Vec<ActScope>,
    pub bounds: MandateBounds,
}

/// What a stop reaches.
#[derive(Clone, PartialEq, Eq)]
pub enum StopScope {
    AllAccounts,
    Account { account: Agreement },
    Route { route: Route },
}

/// A mandate for reducing risk on a distressed account: the reductions it permits, the most
/// they may lose, and until when.
#[derive(Clone, PartialEq, Eq)]
pub struct RecoveryMandate {
    account: Agreement,
    permitted_reductions: Vec<ActScope>,
    max_recovery_loss: Q,
    valid_until: UtcInstant,
}

impl RecoveryMandate {
    /// This mandate, where the loss it allows is not negative.
    pub fn of(
        account: Agreement,
        permitted_reductions: Vec<ActScope>,
        max_recovery_loss: Q,
        valid_until: UtcInstant,
    ) -> Option<RecoveryMandate> {
        if max_recovery_loss.is_negative() {
            None
        } else {
            Some(RecoveryMandate {
                account,
                permitted_reductions,
                max_recovery_loss,
                valid_until,
            })
        }
    }

    pub fn account(&self) -> &Agreement {
        &self.account
    }

    pub fn permitted_reductions(&self) -> &Vec<ActScope> {
        &self.permitted_reductions
    }

    pub fn max_recovery_loss(&self) -> &Q {
        &self.max_recovery_loss
    }

    pub fn valid_until(&self) -> &UtcInstant {
        &self.valid_until
    }
}

/// What a principal says in one statement.
#[derive(Clone, PartialEq, Eq)]
#[allow(
    clippy::large_enum_variant,
    reason = "a statement is read once from its record and held in the state"
)]
pub enum Said {
    Mandate { mandate: Mandate },
    Stop { scope: StopScope },
    Recovery { mandate: RecoveryMandate },
}

/// A statement of the principal's: the statement it was issued after, by the digest of its
/// signed bytes, where it is not the first; and what it says.
#[derive(Clone, PartialEq, Eq)]
pub struct Statement {
    pub follows: Opt<Digest>,
    pub said: Said,
}

/// A statement as the tape holds it: what was stated; who attested it and the digest of what
/// they signed, where anyone did; and the cut from which the desk has it (the number of
/// records the prefix held once it was on the tape).
pub struct Issued {
    stated: Statement,
    attested: Opt<Attested>,
    after: Mag,
}

impl Issued {
    pub fn stated(&self) -> &Statement {
        &self.stated
    }

    pub fn attested(&self) -> &Opt<Attested> {
        &self.attested
    }

    pub fn after(&self) -> &Mag {
        &self.after
    }
}

/// One attempt charged to a mandate, which is named by its digest, with the most it can lose.
pub struct Charge {
    mandate: Digest,
    worst_loss: Q,
}

/// What the tape holds of the principal's authority at a cut: who the principal is, every
/// statement made on its channel, and every attempt charged.
pub struct AuthorityState {
    principal: Party,
    issued: Vec<Issued>,
    charges: Vec<Charge>,
}

/// An act as it is put to a mandate: what it is, its notional, the most it can lose, and what
/// its claim rests on.
pub struct Dispatch {
    pub act: ActScope,
    pub notional: Q,
    pub worst_loss: Q,
    pub basis: ClaimBasis,
}

/// A reduction on an account as it is put to a recovery mandate.
pub struct Reduction {
    pub account: Agreement,
    pub act: ActScope,
    pub recovery_loss: Q,
}

fn both(left: bool, right: bool) -> bool {
    if left {
        right
    } else {
        false
    }
}

fn either(left: bool, right: bool) -> bool {
    if left {
        true
    } else {
        right
    }
}

fn mag_at_most(left: &Mag, right: &Mag) -> bool {
    match left.compare(right) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    }
}

fn mag_under(left: &Mag, right: &Mag) -> bool {
    match left.compare(right) {
        Cmp::Less => true,
        Cmp::Equal | Cmp::Greater => false,
    }
}

fn q_at_most(left: &Q, right: &Q) -> bool {
    match left.compare(right) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    }
}

/// Whether a stop's scope reaches an act. `Authority.lean`'s `StopScope.coversAct`.
pub fn covers(scope: &StopScope, act: &ActScope) -> bool {
    match scope {
        StopScope::AllAccounts => true,
        StopScope::Account { account } => match act {
            ActScope::OrderOnRoute {
                route,
                protocol: _,
                step: _,
            } => route.account == *account,
            ActScope::CancelOnRoute { route, protocol: _ } => route.account == *account,
            ActScope::TransferOnRail {
                rail: _,
                from_account,
                to_account,
                asset: _,
            } => {
                let out_of_it = *from_account == *account;
                let into_it = *to_account == *account;
                either(out_of_it, into_it)
            }
            ActScope::Exercise {
                account: of,
                agreement: _,
                provision: _,
            } => *of == *account,
            ActScope::DeskWork {
                kind: _,
                cost_asset: _,
            } => false,
        },
        StopScope::Route { route } => match act {
            ActScope::OrderOnRoute {
                route: of,
                protocol: _,
                step: _,
            } => *of == *route,
            ActScope::CancelOnRoute {
                route: of,
                protocol: _,
            } => *of == *route,
            ActScope::TransferOnRail {
                rail: _,
                from_account: _,
                to_account: _,
                asset: _,
            }
            | ActScope::Exercise {
                account: _,
                agreement: _,
                provision: _,
            }
            | ActScope::DeskWork {
                kind: _,
                cost_asset: _,
            } => false,
        },
    }
}

/// Whether an act is one of these.
fn is_among(acts: &[ActScope], act: &ActScope) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < acts.len() {
        let is_it = acts[i] == *act;
        found = either(found, is_it);
        i += 1;
    }
    found
}

/// Whether a digest is one of these.
fn holds_digest(digests: &[Digest], one: &Digest) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < digests.len() {
        let is_it = digests[i] == *one;
        found = either(found, is_it);
        i += 1;
    }
    found
}

/// These digests and one more, where it is not among them.
fn with_digest(so_far: Vec<Digest>, one: &Digest) -> Vec<Digest> {
    if holds_digest(&so_far, one) {
        so_far
    } else {
        let mut out = so_far;
        out.push(one.clone());
        out
    }
}

/// These digests and the head a statement extends, where it extends one.
fn and_head(so_far: Vec<Digest>, head: &Opt<Digest>) -> Vec<Digest> {
    match head {
        Opt::Some { value } => with_digest(so_far, value),
        Opt::None => so_far,
    }
}

/// Whether a statement stands as the principal's at a cut: the principal attested it, and
/// the desk has it.
fn stands(principal: &Party, attested: &Attested, after: &Mag, cut: &Mag) -> bool {
    let by_principal = *attested.party() == *principal;
    let on_tape = mag_at_most(after, cut);
    both(by_principal, on_tape)
}

/// What is reached, and with it what one statement follows, where that statement stands as
/// the principal's at the cut and is among what is reached.
fn through(reached: Vec<Digest>, principal: &Party, entry: &Issued, cut: &Mag) -> Vec<Digest> {
    match &entry.attested {
        Opt::Some { value } => {
            let standing = stands(principal, value, &entry.after, cut);
            let is_reached = holds_digest(&reached, value.digest());
            if both(standing, is_reached) {
                and_head(reached, &entry.stated.follows)
            } else {
                reached
            }
        }
        Opt::None => reached,
    }
}

/// One pass over what is held: each statement reached gives what it follows.
fn one_step_back(reached: Vec<Digest>, auth: &AuthorityState, cut: &Mag) -> Vec<Digest> {
    let mut out = reached;
    let mut i: usize = 0;
    while i < auth.issued.len() {
        out = through(out, &auth.principal, &auth.issued[i], cut);
        i += 1;
    }
    out
}

/// Every statement a statement was issued after, as far as the desk can witness at a cut:
/// what it follows, what those follow, and so on through the principal's statements the desk
/// holds at that cut. A path is no longer than the statements held, so that many passes reach
/// all there is to reach.
fn ancestors(auth: &AuthorityState, entry: &Issued, cut: &Mag) -> Vec<Digest> {
    let mut reached = and_head(Vec::new(), &entry.stated.follows);
    let mut pass: usize = 0;
    while pass < auth.issued.len() {
        reached = one_step_back(reached, auth, cut);
        pass += 1;
    }
    reached
}

/// Whether what is said is a stop that reaches an act.
fn stops_act(said: &Said, act: &ActScope) -> bool {
    match said {
        Said::Stop { scope } => covers(scope, act),
        Said::Mandate { mandate: _ } | Said::Recovery { mandate: _ } => false,
    }
}

/// Whether one statement is a stop that blocks an act under a mandate at a dispatch cut: the
/// principal's, on the tape at the cut, reaching the act, and not among the statements the
/// mandate was issued after.
fn stop_blocks(
    auth: &AuthorityState,
    entry: &Issued,
    mandate_follows: &[Digest],
    act: &ActScope,
    cut: &Mag,
) -> bool {
    match &entry.attested {
        Opt::Some { value } => {
            let standing = stands(&auth.principal, value, &entry.after, cut);
            let reaches = stops_act(&entry.stated.said, act);
            let acted_after = holds_digest(mandate_follows, value.digest());
            both(both(standing, reaches), !acted_after)
        }
        Opt::None => false,
    }
}

/// Whether a stop is active for an act under a mandate at a dispatch cut. `StopActive`, with
/// the order of the two taken from the principal's log: a stop blocks every mandate it is not
/// an ancestor of.
pub fn stop_active(auth: &AuthorityState, mandate: &Issued, act: &ActScope, cut: &Mag) -> bool {
    let issued_after = ancestors(auth, mandate, cut);
    let mut active = false;
    let mut i: usize = 0;
    while i < auth.issued.len() {
        let blocks = stop_blocks(auth, &auth.issued[i], &issued_after, act, cut);
        active = either(active, blocks);
        i += 1;
    }
    active
}

/// Whether a mandate's bases admit a claim's basis.
fn basis_admitted(admits: &Admits, basis: &ClaimBasis) -> bool {
    match basis {
        ClaimBasis::Certified => true,
        ClaimBasis::RiskBudgeted { downside_budget } => match admits {
            Admits::CertifiedOnly => false,
            Admits::RiskBudgetedUpTo { limit } => q_at_most(downside_budget, limit),
        },
    }
}

/// Whether a mandate that is held and attested authorizes a dispatch at a cut and an instant:
/// every conjunct of `LiveDispatchAuthorized` under its `∃ m`.
fn mandate_authorizes(
    auth: &AuthorityState,
    entry: &Issued,
    attested: &Attested,
    mandate: &Mandate,
    dispatch: &Dispatch,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> bool {
    let bounds = &mandate.bounds;
    let id = attested.digest();
    let standing = stands(&auth.principal, attested, &entry.after, cut);
    let stopped = stop_active(auth, entry, &dispatch.act, cut);
    let covered = is_among(&mandate.covered_acts, &dispatch.act);
    let attempts_left = mag_under(&auth.attempts_used(id), bounds.max_attempts.as_mag());
    let within_notional = q_at_most(&dispatch.notional, &bounds.max_notional_per_act.to_q());
    let loss_after = auth.worst_loss_used(id).add(&dispatch.worst_loss);
    let within_loss = q_at_most(&loss_after, &bounds.max_loss);
    let begun = at_utc.starts_at_or_after(&bounds.valid_from);
    let not_over = at_utc.ends_at_or_before(&bounds.valid_until);
    let admitted = basis_admitted(&bounds.admits, &dispatch.basis);
    let permitted = both(both(standing, !stopped), covered);
    let within = both(both(attempts_left, within_notional), within_loss);
    let in_window = both(begun, not_over);
    both(both(permitted, within), both(in_window, admitted))
}

/// Whether one statement is a mandate that authorizes a dispatch.
fn authorizes(
    auth: &AuthorityState,
    entry: &Issued,
    dispatch: &Dispatch,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> bool {
    match &entry.attested {
        Opt::Some { value } => match &entry.stated.said {
            Said::Mandate { mandate } => {
                mandate_authorizes(auth, entry, value, mandate, dispatch, cut, at_utc)
            }
            Said::Stop { scope: _ } | Said::Recovery { mandate: _ } => false,
        },
        Opt::None => false,
    }
}

/// Whether some mandate of the principal authorizes a dispatch. `LiveDispatchAuthorized`.
pub fn live_dispatch_authorized(
    auth: &AuthorityState,
    dispatch: &Dispatch,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < auth.issued.len() {
        let holds = authorizes(auth, &auth.issued[i], dispatch, cut, at_utc);
        found = either(found, holds);
        i += 1;
    }
    found
}

/// Whether a held statement is the one a digest names.
fn is_called(entry: &Issued, id: &Digest) -> bool {
    match &entry.attested {
        Opt::Some { value } => *value.digest() == *id,
        Opt::None => false,
    }
}

/// Whether one statement is the one named and authorizes the dispatch.
fn named_and_authorizes(
    auth: &AuthorityState,
    entry: &Issued,
    id: &Digest,
    dispatch: &Dispatch,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> bool {
    let named = is_called(entry, id);
    let holds = authorizes(auth, entry, dispatch, cut, at_utc);
    both(named, holds)
}

/// Whether the mandate a digest names authorizes a dispatch: `LiveDispatchAuthorized` with
/// its mandate named, which is what an instruction states and what is then charged.
pub fn authorized_under(
    auth: &AuthorityState,
    id: &Digest,
    dispatch: &Dispatch,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < auth.issued.len() {
        let holds = named_and_authorizes(auth, &auth.issued[i], id, dispatch, cut, at_utc);
        found = either(found, holds);
        i += 1;
    }
    found
}

/// Whether a recovery mandate permits a reduction at an instant: the conjuncts of
/// `RecoveryDispatchAuthorized` that are of the mandate's own words.
fn recovery_permits(
    recovery: &RecoveryMandate,
    reduction: &Reduction,
    at_utc: &UtcInstant,
) -> bool {
    let of_account = recovery.account == reduction.account;
    let permitted = is_among(&recovery.permitted_reductions, &reduction.act);
    let within_loss = q_at_most(&reduction.recovery_loss, &recovery.max_recovery_loss);
    let not_over = at_utc.ends_at_or_before(&recovery.valid_until);
    both(both(of_account, permitted), both(within_loss, not_over))
}

/// Whether what is said is a recovery mandate that permits a reduction.
fn permits_reduction(said: &Said, reduction: &Reduction, at_utc: &UtcInstant) -> bool {
    match said {
        Said::Recovery { mandate } => recovery_permits(mandate, reduction, at_utc),
        Said::Mandate { mandate: _ } | Said::Stop { scope: _ } => false,
    }
}

/// Whether one statement is a recovery mandate of the principal's that authorizes a
/// reduction.
fn recovery_authorizes(
    auth: &AuthorityState,
    entry: &Issued,
    reduction: &Reduction,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> bool {
    match &entry.attested {
        Opt::Some { value } => {
            let standing = stands(&auth.principal, value, &entry.after, cut);
            let permits = permits_reduction(&entry.stated.said, reduction, at_utc);
            both(standing, permits)
        }
        Opt::None => false,
    }
}

/// Whether some recovery mandate of the principal authorizes a reduction on a distressed
/// account. `RecoveryDispatchAuthorized`.
pub fn recovery_dispatch_authorized(
    auth: &AuthorityState,
    reduction: &Reduction,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < auth.issued.len() {
        let holds = recovery_authorizes(auth, &auth.issued[i], reduction, cut, at_utc);
        found = either(found, holds);
        i += 1;
    }
    found
}

/// Whether a mandate that is held and attested still stands for an act already charged to
/// it: every conjunct of `HandoffRecheckAuthorized` under its `∃ m`, which asks nothing of
/// usage.
fn mandate_still_stands(
    auth: &AuthorityState,
    entry: &Issued,
    attested: &Attested,
    mandate: &Mandate,
    act: &ActScope,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> bool {
    let bounds = &mandate.bounds;
    let standing = stands(&auth.principal, attested, &entry.after, cut);
    let stopped = stop_active(auth, entry, act, cut);
    let covered = is_among(&mandate.covered_acts, act);
    let begun = at_utc.starts_at_or_after(&bounds.valid_from);
    let not_over = at_utc.ends_at_or_before(&bounds.valid_until);
    let permitted = both(both(standing, !stopped), covered);
    both(permitted, both(begun, not_over))
}

/// Whether one statement is the mandate named and still stands for the act.
fn still_stands(
    auth: &AuthorityState,
    entry: &Issued,
    id: &Digest,
    act: &ActScope,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> bool {
    match &entry.attested {
        Opt::Some { value } => match &entry.stated.said {
            Said::Mandate { mandate } => {
                let named = *value.digest() == *id;
                let holds = mandate_still_stands(auth, entry, value, mandate, act, cut, at_utc);
                both(named, holds)
            }
            Said::Stop { scope: _ } | Said::Recovery { mandate: _ } => false,
        },
        Opt::None => false,
    }
}

/// Whether an attempt already charged to the mandate a digest names may still be handed off:
/// no stop is active and the instant is in the mandate's window. It charges nothing, so the
/// attempt is not counted twice. `HandoffRecheckAuthorized`.
pub fn handoff_recheck_authorized(
    auth: &AuthorityState,
    id: &Digest,
    act: &ActScope,
    cut: &Mag,
    at_utc: &UtcInstant,
) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < auth.issued.len() {
        let holds = still_stands(auth, &auth.issued[i], id, act, cut, at_utc);
        found = either(found, holds);
        i += 1;
    }
    found
}

/// One attempt, where a charge is to this mandate.
fn charge_count(charge: &Charge, id: &Digest) -> Mag {
    if charge.mandate == *id {
        Mag::one()
    } else {
        Mag::zero()
    }
}

/// A charge's loss, where it is to this mandate.
fn charge_loss(charge: &Charge, id: &Digest) -> Q {
    if charge.mandate == *id {
        charge.worst_loss.clone()
    } else {
        Q::zero()
    }
}

/// Whether a held statement is this one: the same words, attested the same.
fn same_statement(one: &Issued, stated: &Statement, attested: &Opt<Attested>) -> bool {
    let same_words = one.stated == *stated;
    let same_attestation = one.attested == *attested;
    both(same_words, same_attestation)
}

fn is_held(issued: &[Issued], stated: &Statement, attested: &Opt<Attested>) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < issued.len() {
        let is_it = same_statement(&issued[i], stated, attested);
        found = either(found, is_it);
        i += 1;
    }
    found
}

fn with_statement(
    issued: Vec<Issued>,
    stated: Statement,
    attested: Opt<Attested>,
    after: Mag,
) -> Vec<Issued> {
    if is_held(&issued, &stated, &attested) {
        issued
    } else {
        let mut out = issued;
        out.push(Issued {
            stated,
            attested,
            after,
        });
        out
    }
}

fn with_charge(so_far: Vec<Charge>, charge: Charge) -> Vec<Charge> {
    let mut charges = so_far;
    charges.push(charge);
    charges
}

impl AuthorityState {
    /// The authority of a principal who has stated nothing.
    pub fn of(principal: &Code) -> AuthorityState {
        AuthorityState {
            principal: Party::of(Scoped::of(
                principal.registry.bytes(),
                principal.code.bytes(),
            )),
            issued: Vec::new(),
            charges: Vec::new(),
        }
    }

    pub fn principal(&self) -> &Party {
        &self.principal
    }

    /// Every statement made on the principal's channel, each once, in the order the desk came
    /// to hold them.
    pub fn issued(&self) -> &Vec<Issued> {
        &self.issued
    }

    /// How many attempts have been charged to the mandate a digest names.
    pub fn attempts_used(&self, id: &Digest) -> Mag {
        let mut total = Mag::zero();
        let mut i: usize = 0;
        while i < self.charges.len() {
            total = total.add(&charge_count(&self.charges[i], id));
            i += 1;
        }
        total
    }

    /// The most the attempts charged to the mandate a digest names can lose together.
    pub fn worst_loss_used(&self, id: &Digest) -> Q {
        let mut total = Q::zero();
        let mut i: usize = 0;
        while i < self.charges.len() {
            total = total.add(&charge_loss(&self.charges[i], id));
            i += 1;
        }
        total
    }

    /// With one more statement, attested as its record was, which the desk has from this cut.
    /// A statement already held with the same attestation is that statement, and nothing is
    /// added.
    pub fn stating(
        self,
        statement: Statement,
        attested: Opt<Attested>,
        after: Mag,
    ) -> AuthorityState {
        let AuthorityState {
            principal,
            issued,
            charges,
        } = self;
        AuthorityState {
            principal,
            issued: with_statement(issued, statement, attested, after),
            charges,
        }
    }

    /// With one attempt charged to the mandate a digest names, and the most it can lose.
    pub fn charged(self, id: &Digest, worst_loss: &Q) -> AuthorityState {
        let AuthorityState {
            principal,
            issued,
            charges,
        } = self;
        AuthorityState {
            principal,
            issued,
            charges: with_charge(
                charges,
                Charge {
                    mandate: id.clone(),
                    worst_loss: worst_loss.clone(),
                },
            ),
        }
    }
}

// The form of a statement: reading a tree.

pub(crate) fn with_item(so_far: Vec<Node>, item: Node) -> Vec<Node> {
    let mut items = so_far;
    items.push(item);
    items
}

pub(crate) fn array(items: Vec<Node>) -> Node {
    Node::Array { items }
}

fn pair(first: Node, second: Node) -> Node {
    array(with_item(with_item(Vec::new(), first), second))
}

/// The items of an array.
fn items_of(node: &Node) -> Option<&[Node]> {
    match node {
        Node::Array { items } => Some(items),
        Node::Object { members: _ }
        | Node::Text { bytes: _ }
        | Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null => None,
    }
}

/// The items of an array of exactly this many.
pub(crate) fn exactly(node: &Node, count: usize) -> Option<&[Node]> {
    match items_of(node) {
        Some(items) => {
            if items.len() == count {
                Some(items)
            } else {
                None
            }
        }
        None => None,
    }
}

fn text_of(node: &Node) -> Option<&Text> {
    match node {
        Node::Text { bytes } => Some(bytes),
        Node::Object { members: _ }
        | Node::Array { items: _ }
        | Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null => None,
    }
}

fn number_bytes(node: &Node) -> Option<&[u8]> {
    match node {
        Node::Number { bytes } => Some(bytes.bytes()),
        Node::Object { members: _ }
        | Node::Array { items: _ }
        | Node::Text { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null => None,
    }
}

/// The natural number the decimal digits from `start` to the end of the bytes are, where
/// there is one digit at least and nothing else.
fn digits_from(bytes: &[u8], start: usize) -> Option<Mag> {
    let ten = Mag::from_u64(10);
    let mut value = Mag::zero();
    let mut i: usize = start;
    while i < bytes.len() {
        match digit(bytes[i]) {
            Some(d) => {
                value = value.mul(&ten).add(&Mag::from_u64(d.word));
                i += 1;
            }
            None => return None,
        }
    }
    if i > start {
        Some(value)
    } else {
        None
    }
}

fn natural_from(node: &Node) -> Option<Mag> {
    match number_bytes(node) {
        Some(bytes) => digits_from(bytes, 0),
        None => None,
    }
}

/// Whether the byte at a place is a minus sign.
fn is_minus_at(bytes: &[u8], place: usize) -> bool {
    place < bytes.len() && bytes[place] == 45
}

fn signed(sign: Sign, size: Option<Mag>) -> Option<Int> {
    match size {
        Some(size) => Some(Int::of(sign, size)),
        None => None,
    }
}

fn integer_from(node: &Node) -> Option<Int> {
    match number_bytes(node) {
        Some(bytes) => {
            if is_minus_at(bytes, 0) {
                signed(Sign::Neg, digits_from(bytes, 1))
            } else {
                signed(Sign::Pos, digits_from(bytes, 0))
            }
        }
        None => None,
    }
}

fn positive_natural_from(node: &Node) -> Option<PosMag> {
    match natural_from(node) {
        Some(n) => PosMag::from_mag(n),
        None => None,
    }
}

pub(crate) fn rational_from(node: &Node) -> Option<Q> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let numer = match integer_from(&items[0]) {
        Some(numer) => numer,
        None => return None,
    };
    match positive_natural_from(&items[1]) {
        Some(denom) => Some(numer.to_q().over(Sign::Pos, &PosQ::whole(denom))),
        None => None,
    }
}

fn positive_rational_from(node: &Node) -> Option<PosQ> {
    match rational_from(node) {
        Some(q) => match q {
            Q::Zero => None,
            Q::Of { sign, size } => match sign {
                Sign::Pos => Some(size),
                Sign::Neg => None,
            },
        },
        None => None,
    }
}

/// The small number a tree's numeral is, which is how a sum says which of its forms it is.
pub(crate) fn tag_from(node: &Node) -> Option<u64> {
    match natural_from(node) {
        Some(n) => match n {
            Mag::Small { value } => Some(value),
            Mag::Wide { limbs: _ } => None,
        },
        None => None,
    }
}

/// A sum's tree: which form, and the array that holds it.
pub(crate) struct Kinded<'a> {
    pub(crate) tag: u64,
    pub(crate) items: &'a [Node],
}

fn holds(items: &[Node], place: usize) -> bool {
    place < items.len()
}

pub(crate) fn kinded(node: &Node) -> Option<Kinded<'_>> {
    let items = match items_of(node) {
        Some(items) => items,
        None => return None,
    };
    if !holds(items, 0) {
        return None;
    }
    match tag_from(&items[0]) {
        Some(tag) => Some(Kinded { tag, items }),
        None => None,
    }
}

/// The value of a lowercase hexadecimal digit.
fn hex_value(byte: u8) -> Option<u8> {
    if byte < 48 {
        None
    } else if byte <= 57 {
        Some(byte - 48)
    } else if byte < 97 {
        None
    } else if byte <= 102 {
        Some(byte - 87)
    } else {
        None
    }
}

/// The byte two hexadecimal digits are.
fn hex_pair(high: u8, low: u8) -> Option<u8> {
    match hex_value(high) {
        Some(sixteens) => match hex_value(low) {
            Some(ones) => Some(sixteens * 16 + ones),
            None => None,
        },
        None => None,
    }
}

/// The digest 64 lowercase hexadecimal digits are.
pub(crate) fn digest_from(node: &Node) -> Option<Digest> {
    let held = match text_of(node) {
        Some(held) => held,
        None => return None,
    };
    let written = held.bytes();
    if written.len() != 64 {
        return None;
    }
    let mut bytes: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < 32 {
        match hex_pair(written[2 * i], written[2 * i + 1]) {
            Some(byte) => {
                bytes.push(byte);
                i += 1;
            }
            None => return None,
        }
    }
    Digest::from_bytes(&bytes)
}

fn named_head(items: &[Node]) -> Option<Opt<Digest>> {
    if items.len() != 2 {
        return None;
    }
    match digest_from(&items[1]) {
        Some(value) => Some(Opt::Some { value }),
        None => None,
    }
}

/// The head a statement extends: none, or a statement by its digest.
pub(crate) fn head_from(node: &Node) -> Option<Opt<Digest>> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => {
                if form.items.len() == 1 {
                    Some(Opt::None)
                } else {
                    None
                }
            }
            1 => named_head(form.items),
            _ => None,
        },
    }
}

pub(crate) fn scoped_from(node: &Node) -> Option<Scoped> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let registry = match text_of(&items[0]) {
        Some(registry) => registry,
        None => return None,
    };
    match text_of(&items[1]) {
        Some(code) => Some(Scoped::of(registry.bytes(), code.bytes())),
        None => None,
    }
}

/// A name of a kind, read as its registry and code.
macro_rules! named {
    ($( $read:ident, $kind:ident; )+) => {
        $(
            pub(crate) fn $read(node: &Node) -> Option<$kind> {
                match scoped_from(node) {
                    Some(id) => Some($kind::of(id)),
                    None => None,
                }
            }
        )+
    };
}

named! {
    agreement_from, Agreement;
    asset_from, Asset;
    protocol_from, Protocol;
    step_from, Step;
    source_from, Source;
    clock_from, Clock;
}

fn utc_from(node: &Node) -> Option<UtcInstant> {
    let items = match exactly(node, 3) {
        Some(items) => items,
        None => return None,
    };
    let clock = match clock_from(&items[0]) {
        Some(clock) => clock,
        None => return None,
    };
    let ticks = match integer_from(&items[1]) {
        Some(ticks) => ticks,
        None => return None,
    };
    match positive_natural_from(&items[2]) {
        Some(step) => Some(UtcInstant::on(clock, ticks, Precision::of(step))),
        None => None,
    }
}

pub(crate) fn provision_from(node: &Node) -> Option<ProvisionId> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let source = match source_from(&items[0]) {
        Some(source) => source,
        None => return None,
    };
    match text_of(&items[1]) {
        Some(locator) => Some(ProvisionId {
            source,
            locator: locator.clone(),
        }),
        None => None,
    }
}

fn and_agreement(
    so_far: Option<Vec<Agreement>>,
    next: Option<Agreement>,
) -> Option<Vec<Agreement>> {
    match so_far {
        None => None,
        Some(held) => match next {
            None => None,
            Some(one) => {
                let mut held = held;
                held.push(one);
                Some(held)
            }
        },
    }
}

fn agreements_from(node: &Node) -> Option<Vec<Agreement>> {
    match items_of(node) {
        None => None,
        Some(items) => {
            let mut so_far: Option<Vec<Agreement>> = Some(Vec::new());
            let mut i: usize = 0;
            while i < items.len() {
                so_far = and_agreement(so_far, agreement_from(&items[i]));
                i += 1;
            }
            so_far
        }
    }
}

pub(crate) fn route_from(node: &Node) -> Option<Route> {
    let items = match exactly(node, 3) {
        Some(items) => items,
        None => return None,
    };
    let account = match agreement_from(&items[0]) {
        Some(account) => account,
        None => return None,
    };
    let agreements = match agreements_from(&items[1]) {
        Some(agreements) => agreements,
        None => return None,
    };
    match agreement_from(&items[2]) {
        Some(listing) => Some(Route {
            account,
            agreements,
            listing,
        }),
        None => None,
    }
}

pub(crate) fn work_from(node: &Node) -> Option<DeskWorkKind> {
    match tag_from(node) {
        Some(tag) => match tag {
            0 => Some(DeskWorkKind::Fetch),
            1 => Some(DeskWorkKind::Inquire),
            2 => Some(DeskWorkKind::AcquireSource),
            3 => Some(DeskWorkKind::Compute),
            4 => Some(DeskWorkKind::Train),
            _ => None,
        },
        None => None,
    }
}

fn order_from(items: &[Node]) -> Option<ActScope> {
    if items.len() != 4 {
        return None;
    }
    let route = match route_from(&items[1]) {
        Some(route) => route,
        None => return None,
    };
    let protocol = match protocol_from(&items[2]) {
        Some(protocol) => protocol,
        None => return None,
    };
    match step_from(&items[3]) {
        Some(step) => Some(ActScope::OrderOnRoute {
            route,
            protocol,
            step,
        }),
        None => None,
    }
}

fn cancel_from(items: &[Node]) -> Option<ActScope> {
    if items.len() != 3 {
        return None;
    }
    let route = match route_from(&items[1]) {
        Some(route) => route,
        None => return None,
    };
    match protocol_from(&items[2]) {
        Some(protocol) => Some(ActScope::CancelOnRoute { route, protocol }),
        None => None,
    }
}

fn transfer_from(items: &[Node]) -> Option<ActScope> {
    if items.len() != 5 {
        return None;
    }
    let rail = match agreement_from(&items[1]) {
        Some(rail) => rail,
        None => return None,
    };
    let from_account = match agreement_from(&items[2]) {
        Some(from_account) => from_account,
        None => return None,
    };
    let to_account = match agreement_from(&items[3]) {
        Some(to_account) => to_account,
        None => return None,
    };
    match asset_from(&items[4]) {
        Some(asset) => Some(ActScope::TransferOnRail {
            rail,
            from_account,
            to_account,
            asset,
        }),
        None => None,
    }
}

fn exercise_from(items: &[Node]) -> Option<ActScope> {
    if items.len() != 4 {
        return None;
    }
    let account = match agreement_from(&items[1]) {
        Some(account) => account,
        None => return None,
    };
    let agreement = match agreement_from(&items[2]) {
        Some(agreement) => agreement,
        None => return None,
    };
    match provision_from(&items[3]) {
        Some(provision) => Some(ActScope::Exercise {
            account,
            agreement,
            provision,
        }),
        None => None,
    }
}

fn work_act_from(items: &[Node]) -> Option<ActScope> {
    if items.len() != 3 {
        return None;
    }
    let kind = match work_from(&items[1]) {
        Some(kind) => kind,
        None => return None,
    };
    match asset_from(&items[2]) {
        Some(cost_asset) => Some(ActScope::DeskWork { kind, cost_asset }),
        None => None,
    }
}

fn act_from(node: &Node) -> Option<ActScope> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => order_from(form.items),
            1 => cancel_from(form.items),
            2 => transfer_from(form.items),
            3 => exercise_from(form.items),
            4 => work_act_from(form.items),
            _ => None,
        },
    }
}

fn and_act(so_far: Option<Vec<ActScope>>, next: Option<ActScope>) -> Option<Vec<ActScope>> {
    match so_far {
        None => None,
        Some(held) => match next {
            None => None,
            Some(one) => {
                let mut held = held;
                held.push(one);
                Some(held)
            }
        },
    }
}

fn acts_from(node: &Node) -> Option<Vec<ActScope>> {
    match items_of(node) {
        None => None,
        Some(items) => {
            let mut so_far: Option<Vec<ActScope>> = Some(Vec::new());
            let mut i: usize = 0;
            while i < items.len() {
                so_far = and_act(so_far, act_from(&items[i]));
                i += 1;
            }
            so_far
        }
    }
}

fn limit_from(items: &[Node]) -> Option<Admits> {
    if items.len() != 2 {
        return None;
    }
    match rational_from(&items[1]) {
        Some(limit) => Some(Admits::RiskBudgetedUpTo { limit }),
        None => None,
    }
}

fn admits_from(node: &Node) -> Option<Admits> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => {
                if form.items.len() == 1 {
                    Some(Admits::CertifiedOnly)
                } else {
                    None
                }
            }
            1 => limit_from(form.items),
            _ => None,
        },
    }
}

fn bounds_from(node: &Node) -> Option<MandateBounds> {
    let items = match exactly(node, 6) {
        Some(items) => items,
        None => return None,
    };
    let max_loss = match rational_from(&items[0]) {
        Some(max_loss) => max_loss,
        None => return None,
    };
    let max_notional = match positive_rational_from(&items[1]) {
        Some(max_notional) => max_notional,
        None => return None,
    };
    let max_attempts = match positive_natural_from(&items[2]) {
        Some(max_attempts) => max_attempts,
        None => return None,
    };
    let valid_from = match utc_from(&items[3]) {
        Some(valid_from) => valid_from,
        None => return None,
    };
    let valid_until = match utc_from(&items[4]) {
        Some(valid_until) => valid_until,
        None => return None,
    };
    match admits_from(&items[5]) {
        Some(admits) => MandateBounds::of(
            max_loss,
            max_notional,
            max_attempts,
            valid_from,
            valid_until,
            admits,
        ),
        None => None,
    }
}

fn mandate_from(node: &Node) -> Option<Mandate> {
    let items = match exactly(node, 2) {
        Some(items) => items,
        None => return None,
    };
    let covered_acts = match acts_from(&items[0]) {
        Some(covered_acts) => covered_acts,
        None => return None,
    };
    match bounds_from(&items[1]) {
        Some(bounds) => Some(Mandate {
            covered_acts,
            bounds,
        }),
        None => None,
    }
}

fn account_scope_from(items: &[Node]) -> Option<StopScope> {
    if items.len() != 2 {
        return None;
    }
    match agreement_from(&items[1]) {
        Some(account) => Some(StopScope::Account { account }),
        None => None,
    }
}

fn route_scope_from(items: &[Node]) -> Option<StopScope> {
    if items.len() != 2 {
        return None;
    }
    match route_from(&items[1]) {
        Some(route) => Some(StopScope::Route { route }),
        None => None,
    }
}

fn stop_scope_from(node: &Node) -> Option<StopScope> {
    match kinded(node) {
        None => None,
        Some(form) => match form.tag {
            0 => {
                if form.items.len() == 1 {
                    Some(StopScope::AllAccounts)
                } else {
                    None
                }
            }
            1 => account_scope_from(form.items),
            2 => route_scope_from(form.items),
            _ => None,
        },
    }
}

fn recovery_from(node: &Node) -> Option<RecoveryMandate> {
    let items = match exactly(node, 4) {
        Some(items) => items,
        None => return None,
    };
    let account = match agreement_from(&items[0]) {
        Some(account) => account,
        None => return None,
    };
    let permitted = match acts_from(&items[1]) {
        Some(permitted) => permitted,
        None => return None,
    };
    let max_recovery_loss = match rational_from(&items[2]) {
        Some(max_recovery_loss) => max_recovery_loss,
        None => return None,
    };
    match utc_from(&items[3]) {
        Some(valid_until) => {
            RecoveryMandate::of(account, permitted, max_recovery_loss, valid_until)
        }
        None => None,
    }
}

fn said_mandate(body: &Node) -> Option<Said> {
    match mandate_from(body) {
        Some(mandate) => Some(Said::Mandate { mandate }),
        None => None,
    }
}

fn said_stop(body: &Node) -> Option<Said> {
    match stop_scope_from(body) {
        Some(scope) => Some(Said::Stop { scope }),
        None => None,
    }
}

fn said_recovery(body: &Node) -> Option<Said> {
    match recovery_from(body) {
        Some(mandate) => Some(Said::Recovery { mandate }),
        None => None,
    }
}

/// What is said, of the kind a number names.
fn said_from(tag: u64, body: &Node) -> Option<Said> {
    match tag {
        0 => said_mandate(body),
        1 => said_stop(body),
        2 => said_recovery(body),
        _ => None,
    }
}

/// The statement a tree is, where it is one: the statement it was issued after, which kind
/// of thing it says, and that thing.
pub fn statement_from(node: &Node) -> Option<Statement> {
    let items = match exactly(node, 3) {
        Some(items) => items,
        None => return None,
    };
    let follows = match head_from(&items[0]) {
        Some(follows) => follows,
        None => return None,
    };
    let tag = match tag_from(&items[1]) {
        Some(tag) => tag,
        None => return None,
    };
    match said_from(tag, &items[2]) {
        Some(said) => Some(Statement { follows, said }),
        None => None,
    }
}

/// The statement in a frame of one of the desk's own channels, where the frame is a statement
/// beside its attestation's bytes, as text.
pub(crate) fn signed_part(root: &Node) -> Option<&Node> {
    let items = match exactly(root, 2) {
        Some(items) => items,
        None => return None,
    };
    match text_of(&items[1]) {
        Some(_) => Some(&items[0]),
        None => None,
    }
}

/// What a principal's frame states, where it is a statement beside its attestation's bytes.
pub fn principal_stated(root: &Node) -> Option<Statement> {
    match signed_part(root) {
        Some(part) => statement_from(part),
        None => None,
    }
}

// The form of a statement: writing a tree.

/// The byte of the last decimal digit of a number that is less than ten. What a number leaves
/// of ten is less than ten, and of such a number the remainder taken here is the number.
fn digit_byte(rem: &Mag) -> u8 {
    48 + rem.limb_at(0).to_le_bytes()[0] % 10
}

fn with_byte(so_far: Vec<u8>, byte: u8) -> Vec<u8> {
    let mut bytes = so_far;
    bytes.push(byte);
    bytes
}

/// These bytes after a first one.
fn after_byte(first: u8, rest: &[u8]) -> Vec<u8> {
    let mut out = with_byte(Vec::new(), first);
    let mut i: usize = 0;
    while i < rest.len() {
        out.push(rest[i]);
        i += 1;
    }
    out
}

/// These bytes, last first.
fn turned(bytes: &[u8]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let mut left = bytes.len();
    while left > 0 {
        left -= 1;
        out.push(bytes[left]);
    }
    out
}

/// A natural number's decimal digits.
pub(crate) fn numeral(n: &Mag) -> Vec<u8> {
    let ten = PosMag::after(&Mag::from_u64(9));
    let mut rest = n.clone();
    let mut backwards: Vec<u8> = Vec::new();
    loop {
        let DivRem { quot, rem } = rest.div_rem(&ten);
        backwards.push(digit_byte(&rem));
        if quot.is_zero() {
            return turned(&backwards);
        }
        rest = quot;
    }
}

fn natural_to(n: &Mag) -> Node {
    Node::Number {
        bytes: Text::of(numeral(n)),
    }
}

fn integer_to(n: &Int) -> Node {
    match n {
        Int::Zero => natural_to(&Mag::zero()),
        Int::Of { sign, mag } => match sign {
            Sign::Pos => natural_to(mag.as_mag()),
            Sign::Neg => Node::Number {
                bytes: Text::of(after_byte(45, &numeral(mag.as_mag()))),
            },
        },
    }
}

pub(crate) fn rational_to(q: &Q) -> Node {
    match q {
        Q::Zero => pair(natural_to(&Mag::zero()), natural_to(&Mag::one())),
        Q::Of { sign, size } => pair(
            integer_to(&Int::Of {
                sign: *sign,
                mag: size.numer().clone(),
            }),
            natural_to(size.denom().as_mag()),
        ),
    }
}

pub(crate) fn tag_to(tag: u64) -> Node {
    natural_to(&Mag::from_u64(tag))
}

fn text_to(bytes: &[u8]) -> Node {
    Node::Text {
        bytes: Text::from_bytes(bytes),
    }
}

/// The lowercase hexadecimal digit of a number under sixteen. Half a byte is under sixteen,
/// and of such a number the remainder taken here is the number.
fn hex_digit(half: u8) -> u8 {
    if half < 10 {
        48 + half
    } else {
        87 + half % 16
    }
}

pub(crate) fn digest_to(digest: &Digest) -> Node {
    let bytes = digest.bytes();
    let mut written: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < bytes.len() {
        written.push(hex_digit(bytes[i] / 16));
        written.push(hex_digit(bytes[i] % 16));
        i += 1;
    }
    Node::Text {
        bytes: Text::of(written),
    }
}

pub(crate) fn head_to(head: &Opt<Digest>) -> Node {
    match head {
        Opt::None => array(with_item(Vec::new(), tag_to(0))),
        Opt::Some { value } => pair(tag_to(1), digest_to(value)),
    }
}

pub(crate) fn scoped_to(id: &Scoped) -> Node {
    pair(text_to(id.registry()), text_to(id.code()))
}

fn utc_to(at_utc: &UtcInstant) -> Node {
    let items = with_item(Vec::new(), scoped_to(at_utc.clock().id()));
    let items = with_item(items, integer_to(at_utc.ticks_ns()));
    array(with_item(
        items,
        natural_to(at_utc.precision().step_ns().as_mag()),
    ))
}

pub(crate) fn provision_to(provision: &ProvisionId) -> Node {
    pair(
        scoped_to(provision.source.id()),
        text_to(provision.locator.bytes()),
    )
}

fn agreements_to(agreements: &[Agreement]) -> Node {
    let mut items: Vec<Node> = Vec::new();
    let mut i: usize = 0;
    while i < agreements.len() {
        items.push(scoped_to(agreements[i].id()));
        i += 1;
    }
    array(items)
}

pub(crate) fn route_to(route: &Route) -> Node {
    let items = with_item(Vec::new(), scoped_to(route.account.id()));
    let items = with_item(items, agreements_to(&route.agreements));
    array(with_item(items, scoped_to(route.listing.id())))
}

pub(crate) fn work_to(kind: DeskWorkKind) -> Node {
    match kind {
        DeskWorkKind::Fetch => tag_to(0),
        DeskWorkKind::Inquire => tag_to(1),
        DeskWorkKind::AcquireSource => tag_to(2),
        DeskWorkKind::Compute => tag_to(3),
        DeskWorkKind::Train => tag_to(4),
    }
}

fn act_to(act: &ActScope) -> Node {
    match act {
        ActScope::OrderOnRoute {
            route,
            protocol,
            step,
        } => {
            let items = with_item(Vec::new(), tag_to(0));
            let items = with_item(items, route_to(route));
            let items = with_item(items, scoped_to(protocol.id()));
            array(with_item(items, scoped_to(step.id())))
        }
        ActScope::CancelOnRoute { route, protocol } => {
            let items = with_item(Vec::new(), tag_to(1));
            let items = with_item(items, route_to(route));
            array(with_item(items, scoped_to(protocol.id())))
        }
        ActScope::TransferOnRail {
            rail,
            from_account,
            to_account,
            asset,
        } => {
            let items = with_item(Vec::new(), tag_to(2));
            let items = with_item(items, scoped_to(rail.id()));
            let items = with_item(items, scoped_to(from_account.id()));
            let items = with_item(items, scoped_to(to_account.id()));
            array(with_item(items, scoped_to(asset.id())))
        }
        ActScope::Exercise {
            account,
            agreement,
            provision,
        } => {
            let items = with_item(Vec::new(), tag_to(3));
            let items = with_item(items, scoped_to(account.id()));
            let items = with_item(items, scoped_to(agreement.id()));
            array(with_item(items, provision_to(provision)))
        }
        ActScope::DeskWork { kind, cost_asset } => {
            let items = with_item(Vec::new(), tag_to(4));
            let items = with_item(items, work_to(*kind));
            array(with_item(items, scoped_to(cost_asset.id())))
        }
    }
}

fn acts_to(acts: &[ActScope]) -> Node {
    let mut items: Vec<Node> = Vec::new();
    let mut i: usize = 0;
    while i < acts.len() {
        items.push(act_to(&acts[i]));
        i += 1;
    }
    array(items)
}

fn admits_to(admits: &Admits) -> Node {
    match admits {
        Admits::CertifiedOnly => array(with_item(Vec::new(), tag_to(0))),
        Admits::RiskBudgetedUpTo { limit } => pair(tag_to(1), rational_to(limit)),
    }
}

fn bounds_to(bounds: &MandateBounds) -> Node {
    let items = with_item(Vec::new(), rational_to(&bounds.max_loss));
    let items = with_item(items, rational_to(&bounds.max_notional_per_act.to_q()));
    let items = with_item(items, natural_to(bounds.max_attempts.as_mag()));
    let items = with_item(items, utc_to(&bounds.valid_from));
    let items = with_item(items, utc_to(&bounds.valid_until));
    array(with_item(items, admits_to(&bounds.admits)))
}

fn mandate_to(mandate: &Mandate) -> Node {
    pair(acts_to(&mandate.covered_acts), bounds_to(&mandate.bounds))
}

fn stop_scope_to(scope: &StopScope) -> Node {
    match scope {
        StopScope::AllAccounts => array(with_item(Vec::new(), tag_to(0))),
        StopScope::Account { account } => pair(tag_to(1), scoped_to(account.id())),
        StopScope::Route { route } => pair(tag_to(2), route_to(route)),
    }
}

fn recovery_to(recovery: &RecoveryMandate) -> Node {
    let items = with_item(Vec::new(), scoped_to(recovery.account.id()));
    let items = with_item(items, acts_to(&recovery.permitted_reductions));
    let items = with_item(items, rational_to(&recovery.max_recovery_loss));
    array(with_item(items, utc_to(&recovery.valid_until)))
}

/// A statement's tree from its three parts.
fn stated_to(follows: &Opt<Digest>, tag: u64, body: Node) -> Node {
    let items = with_item(Vec::new(), head_to(follows));
    let items = with_item(items, tag_to(tag));
    array(with_item(items, body))
}

/// The tree of a statement.
pub fn statement_to(statement: &Statement) -> Node {
    match &statement.said {
        Said::Mandate { mandate } => stated_to(&statement.follows, 0, mandate_to(mandate)),
        Said::Stop { scope } => stated_to(&statement.follows, 1, stop_scope_to(scope)),
        Said::Recovery { mandate } => stated_to(&statement.follows, 2, recovery_to(mandate)),
    }
}

#[cfg(test)]
mod tests {
    //! `Authority.lean`'s claims and wrong-system witnesses, on statements only this crate can
    //! make; the principal's own order against the order of delivery; and the form of a
    //! statement read back.

    use super::{
        authorized_under, handoff_recheck_authorized, live_dispatch_authorized, principal_stated,
        recovery_dispatch_authorized, statement_from, statement_to, ActScope, Admits,
        AuthorityState, ClaimBasis, Dispatch, Mandate, MandateBounds, RecoveryMandate, Reduction,
        Said, Statement, StopScope,
    };
    use crate::description::Code;
    use crate::evidence::Attested;
    use crate::history::DeskWorkKind;
    use crate::instant::{Precision, UtcInstant};
    use crate::name::{Agreement, Asset, Clock, Party, Protocol, Scoped, Source, Step};
    use crate::num::{Int, Mag, PosMag, PosQ, Sign, Q};
    use crate::opt::Opt;
    use crate::schema::{Digest, ProvisionId, Route};
    use crate::text::Text;
    use crate::tree::Node;

    fn scoped(code: &str) -> Scoped {
        Scoped::of(b"a registry", code.as_bytes())
    }

    fn agreement(code: &str) -> Agreement {
        Agreement::of(scoped(code))
    }

    fn the_principal() -> Code {
        Code {
            registry: Text::from_bytes(b"a registry"),
            code: Text::from_bytes(b"the principal"),
        }
    }

    /// The digest a test calls by a small number.
    fn d(id: u8) -> Digest {
        Digest::from_bytes(&[id; 32]).expect("32 bytes are a digest")
    }

    /// The head a test's statement extends: none, or the statement of one digest.
    fn head(follows: &[u8]) -> Opt<Digest> {
        match follows {
            [] => Opt::None,
            [id] => Opt::Some { value: d(*id) },
            _ => panic!("a statement extends one head"),
        }
    }

    /// Attested by a party, as the statement of this digest.
    fn by(code: &str, id: u8) -> Opt<Attested> {
        Opt::Some {
            value: Attested::of(Party::of(scoped(code)), d(id)),
        }
    }

    /// Attested by the principal, as the statement of this digest.
    fn p(id: u8) -> Opt<Attested> {
        by("the principal", id)
    }

    fn whole(ns: i64) -> Int {
        let sign = if ns < 0 { Sign::Neg } else { Sign::Pos };
        Int::of(sign, Mag::from_u64(ns.unsigned_abs()))
    }

    /// The reading `[ticks, ticks + step)` of a clock.
    fn utc(ticks: i64, step: u64) -> UtcInstant {
        UtcInstant::on(
            Clock::of(scoped("utc")),
            whole(ticks),
            Precision::of(PosMag::from_u64(step).expect("a test's step is not zero")),
        )
    }

    /// A cut of the tape.
    fn n(value: u64) -> Mag {
        Mag::from_u64(value)
    }

    fn q(value: u64) -> Q {
        Q::from_u64(value)
    }

    fn route(account: &str) -> Route {
        Route {
            account: agreement(account),
            agreements: vec![agreement(account), agreement("a clearing house")],
            listing: agreement("a listing"),
        }
    }

    fn order(account: &str) -> ActScope {
        ActScope::OrderOnRoute {
            route: route(account),
            protocol: Protocol::of(scoped("a book")),
            step: Step::of(scoped("create")),
        }
    }

    fn cancel(account: &str) -> ActScope {
        ActScope::CancelOnRoute {
            route: route(account),
            protocol: Protocol::of(scoped("a book")),
        }
    }

    fn transfer(out_of: &str, into: &str) -> ActScope {
        ActScope::TransferOnRail {
            rail: agreement("a rail"),
            from_account: agreement(out_of),
            to_account: agreement(into),
            asset: Asset::of(scoped("USD")),
        }
    }

    fn exercise(account: &str) -> ActScope {
        ActScope::Exercise {
            account: agreement(account),
            agreement: agreement("an option"),
            provision: ProvisionId {
                source: Source::of(scoped("a rulebook")),
                locator: Text::from_bytes(b"Rule 7(b)"),
            },
        }
    }

    fn work() -> ActScope {
        ActScope::DeskWork {
            kind: DeskWorkKind::Inquire,
            cost_asset: Asset::of(scoped("USD")),
        }
    }

    /// Bounds valid over `[1000, 2001)`: a loss of 20 in all, 10 an act, this many attempts.
    fn bounds(attempts: u64, admits: Admits) -> MandateBounds {
        MandateBounds::of(
            q(20),
            PosQ::whole(PosMag::from_u64(10).expect("ten")),
            PosMag::from_u64(attempts).expect("a test's attempts are not zero"),
            utc(1000, 1),
            utc(2000, 1),
            admits,
        )
        .expect("the loss allowed is not negative")
    }

    /// A mandate issued after the statement of this digest, where after any.
    fn mandate(follows: &[u8], acts: Vec<ActScope>, attempts: u64, admits: Admits) -> Statement {
        Statement {
            follows: head(follows),
            said: Said::Mandate {
                mandate: Mandate {
                    covered_acts: acts,
                    bounds: bounds(attempts, admits),
                },
            },
        }
    }

    /// A mandate for orders on account `A`, five attempts, certified claims.
    fn orders_on_a(follows: &[u8]) -> Statement {
        mandate(follows, vec![order("A")], 5, Admits::CertifiedOnly)
    }

    fn stop(follows: &[u8], scope: StopScope) -> Statement {
        Statement {
            follows: head(follows),
            said: Said::Stop { scope },
        }
    }

    fn stop_all(follows: &[u8]) -> Statement {
        stop(follows, StopScope::AllAccounts)
    }

    fn stop_account(follows: &[u8], code: &str) -> Statement {
        stop(
            follows,
            StopScope::Account {
                account: agreement(code),
            },
        )
    }

    fn nothing_stated() -> AuthorityState {
        AuthorityState::of(&the_principal())
    }

    /// A state in which the desk has each statement from its cut, attested as given.
    fn stating(statements: Vec<(Statement, Opt<Attested>, u64)>) -> AuthorityState {
        let mut auth = nothing_stated();
        for (statement, attested, after) in statements {
            auth = auth.stating(statement, attested, n(after));
        }
        auth
    }

    fn certified(act: ActScope, notional: u64, worst_loss: u64) -> Dispatch {
        Dispatch {
            act,
            notional: q(notional),
            worst_loss: q(worst_loss),
            basis: ClaimBasis::Certified,
        }
    }

    /// Whether an order on `A` of notional 4 that can lose 4 is authorized at a cut, at the
    /// instant `[1500, 1501)`.
    fn authorized_at(auth: &AuthorityState, cut: u64) -> bool {
        live_dispatch_authorized(auth, &certified(order("A"), 4, 4), &n(cut), &utc(1500, 1))
    }

    /// The same, at cut 9.
    fn authorized(auth: &AuthorityState) -> bool {
        authorized_at(auth, 9)
    }

    /// `dispatch_without_mandate_unauthorized`.
    #[test]
    fn no_mandate_no_dispatch() {
        assert!(!authorized(&nothing_stated()));
    }

    /// A mandate of the principal authorizes an act it covers, within its bounds and its
    /// window, from the cut the desk has it, and each bound alone refuses.
    #[test]
    fn a_mandate_authorizes_what_it_covers_within_its_bounds() {
        let auth = stating(vec![(orders_on_a(&[]), p(1), 3)]);
        let at = |act: ActScope, notional: u64, at_cut: u64, when: UtcInstant| {
            live_dispatch_authorized(&auth, &certified(act, notional, 4), &n(at_cut), &when)
        };
        assert!(at(order("A"), 4, 9, utc(1500, 1)));
        // An act it does not cover: another account's order, and a cancel on the same route.
        assert!(!at(order("B"), 4, 9, utc(1500, 1)));
        assert!(!at(cancel("A"), 4, 9, utc(1500, 1)));
        // More than one act may be.
        assert!(at(order("A"), 10, 9, utc(1500, 1)));
        assert!(!at(order("A"), 11, 9, utc(1500, 1)));
        // A cut before the desk had the mandate.
        assert!(at(order("A"), 4, 3, utc(1500, 1)));
        assert!(!at(order("A"), 4, 2, utc(1500, 1)));
        // The window, held to the whole of the dispatch's interval.
        assert!(at(order("A"), 4, 9, utc(1000, 1)));
        assert!(!at(order("A"), 4, 9, utc(999, 1)));
        assert!(at(order("A"), 4, 9, utc(2000, 1)));
        assert!(!at(order("A"), 4, 9, utc(2001, 1)));
    }

    /// `coarse_straddling_dispatch_instant_unauthorized`: a coarse instant that begins within
    /// the window and ends past it is not within it.
    #[test]
    fn an_instant_that_straddles_the_window_s_end_is_not_within_it() {
        let auth = stating(vec![(orders_on_a(&[]), p(1), 3)]);
        let at = |when: UtcInstant| {
            live_dispatch_authorized(&auth, &certified(order("A"), 4, 4), &n(9), &when)
        };
        assert!(at(utc(1999, 2)));
        assert!(!at(utc(2000, 2)));
        assert!(!at(utc(999, 2)));
    }

    /// A mandate counts where the principal attested it, and nowhere else.
    #[test]
    fn only_the_principal_s_mandate_counts() {
        assert!(authorized(&stating(vec![(orders_on_a(&[]), p(1), 3)])));
        assert!(!authorized(&stating(vec![(
            orders_on_a(&[]),
            by("another", 1),
            3
        )])));
        assert!(!authorized(&stating(vec![(
            orders_on_a(&[]),
            Opt::None,
            3
        )])));
    }

    /// `global_stop_blocks_dispatch`, and what a stop does not reach: a dispatch at a cut
    /// before the desk had it, and a stop that is not the principal's.
    #[test]
    fn a_stop_blocks_what_the_principal_mandated_before_it() {
        let stopped = stating(vec![(orders_on_a(&[]), p(1), 3), (stop_all(&[1]), p(2), 5)]);
        assert!(!authorized(&stopped));
        // At a cut before the desk had the stop, the dispatch was authorized.
        assert!(authorized_at(&stopped, 4));
        // Another party's stop stops nothing.
        assert!(authorized(&stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (stop_all(&[1]), by("another", 2), 5),
        ])));
    }

    /// The order of a stop and a mandate is the principal's, not the order the desk came to
    /// hold them: a stop blocks every mandate it is not an ancestor of.
    #[test]
    fn the_principal_s_order_is_not_the_order_of_delivery() {
        // Signed before the stop, first delivered after it: it does not name the stop.
        let delivered_late = stating(vec![(stop_all(&[1]), p(2), 3), (orders_on_a(&[]), p(1), 5)]);
        assert!(!authorized(&delivered_late));
        // Issued after the stop, which it names: the principal resumed.
        let resumed = stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (stop_all(&[1]), p(2), 5),
            (orders_on_a(&[2]), p(3), 7),
        ]);
        assert!(authorized(&resumed));
        // Issued after the stop and delivered before it: the stop does not reach it.
        let delivered_early = stating(vec![
            (orders_on_a(&[2]), p(3), 3),
            (stop_all(&[1]), p(2), 5),
        ]);
        assert!(authorized(&delivered_early));
        // Signed against a head from before the stop, however late: it never acted after it.
        let against_an_old_head = stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (stop_all(&[1]), p(2), 5),
            (
                mandate(&[1], vec![order("A")], 6, Admits::CertifiedOnly),
                p(4),
                7,
            ),
        ]);
        assert!(!authorized(&against_an_old_head));
        // After the stop through a statement between: ancestry goes through what is held.
        let through_another = resumed.stating(orders_on_a(&[3]), p(5), n(8));
        assert!(authorized(&through_another.charged(&d(3), &q(20))));
    }

    /// Ancestry is witnessed through the principal's statements the desk holds at the cut: a
    /// mandate whose path back to a stop is not yet on the tape is stopped until it is, and a
    /// link only another party attested is no link.
    #[test]
    fn a_mandate_is_after_a_stop_only_by_a_path_the_desk_holds() {
        // The mandate of digest 5 follows 9, which follows the stop, and 9 is not held.
        let missing_a_link = stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (stop_all(&[1]), p(2), 4),
            (orders_on_a(&[9]), p(5), 5),
        ]);
        assert!(!authorized(&missing_a_link));
        let link = || mandate(&[2], vec![cancel("A")], 5, Admits::CertifiedOnly);
        // The link attested by another party is not a statement of the principal's log.
        let by_another = stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (stop_all(&[1]), p(2), 4),
            (orders_on_a(&[9]), p(5), 5),
            (link(), by("another", 9), 7),
        ]);
        assert!(!authorized(&by_another));
        // With the principal's link on the tape the path is held, from the cut it is.
        let linked = missing_a_link.stating(link(), p(9), n(7));
        assert!(authorized(&linked));
        assert!(!authorized_at(&linked, 6));
    }

    /// The kernel has no rule for a log with two successors to one head: each statement it
    /// holds is a statement under the one law. A stop that extends a head blocks a mandate
    /// that extends the same head, and two mandates are two mandates, each with its own usage.
    #[test]
    fn every_statement_held_is_under_the_one_law() {
        let stop_beside_a_grant = stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (stop_all(&[1]), p(2), 4),
            (orders_on_a(&[1]), p(3), 5),
        ]);
        assert!(!authorized(&stop_beside_a_grant));
        let two_grants = stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (
                mandate(&[], vec![order("A")], 6, Admits::CertifiedOnly),
                p(6),
                4,
            ),
        ]);
        assert!(two_grants.issued().len() == 2);
        let used_up = two_grants.charged(&d(1), &q(20)).charged(&d(1), &q(0));
        assert!(used_up.attempts_used(&d(6)) == Mag::zero());
        assert!(authorized(&used_up));
    }

    /// A stop reaches the acts of its scope: every act, the acts of an account, or the orders
    /// and cancels of a route. `StopScope.coversAct`, row by row.
    #[test]
    fn a_stop_reaches_the_acts_of_its_scope() {
        let reaches = |scope: StopScope, act: ActScope| super::covers(&scope, &act);
        let account = |code: &str| StopScope::Account {
            account: agreement(code),
        };
        let of_route = |code: &str| StopScope::Route { route: route(code) };
        for act in [
            order("A"),
            cancel("A"),
            transfer("A", "B"),
            exercise("A"),
            work(),
        ] {
            assert!(reaches(StopScope::AllAccounts, act));
        }
        assert!(reaches(account("A"), order("A")));
        assert!(reaches(account("A"), cancel("A")));
        assert!(reaches(account("A"), transfer("A", "B")));
        assert!(reaches(account("A"), transfer("B", "A")));
        assert!(reaches(account("A"), exercise("A")));
        assert!(!reaches(account("A"), work()));
        assert!(!reaches(account("A"), order("B")));
        assert!(!reaches(account("A"), transfer("B", "C")));
        assert!(reaches(of_route("A"), order("A")));
        assert!(reaches(of_route("A"), cancel("A")));
        assert!(!reaches(of_route("A"), order("B")));
        assert!(!reaches(of_route("A"), transfer("A", "B")));
        assert!(!reaches(of_route("A"), exercise("A")));
        assert!(!reaches(of_route("A"), work()));
        // And a stop of another account leaves this one's mandate standing.
        assert!(authorized(&stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (stop_account(&[1], "B"), p(2), 5),
        ])));
        assert!(!authorized(&stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (stop_account(&[1], "A"), p(2), 5),
        ])));
    }

    /// The same signed bytes observed again are the same statement, from the cut the desk
    /// first had it.
    #[test]
    fn a_statement_observed_again_is_the_statement() {
        let observed_twice = stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (orders_on_a(&[]), p(1), 7),
        ]);
        assert!(observed_twice.issued().len() == 1);
        assert!(*observed_twice.issued()[0].after() == n(3));
        assert!(authorized_at(&observed_twice, 3));
        // The same words attested by another party are that party's statement.
        let also_by_another = stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (orders_on_a(&[]), by("another", 1), 4),
        ]);
        assert!(also_by_another.issued().len() == 2);
        assert!(authorized(&also_by_another));
    }

    /// `exhausted_attempts_blocks_dispatch`, and the cumulative loss: usage is the charges,
    /// and each mandate has its own.
    #[test]
    fn a_mandate_is_used_up_by_what_is_charged_to_it() {
        let two_attempts = || mandate(&[], vec![order("A")], 2, Admits::CertifiedOnly);
        let auth = stating(vec![(two_attempts(), p(1), 3)]);
        assert!(authorized(&auth));
        let once = auth.charged(&d(1), &q(4));
        assert!(once.attempts_used(&d(1)) == n(1));
        assert!(authorized(&once));
        let twice = once.charged(&d(1), &q(4));
        assert!(twice.worst_loss_used(&d(1)) == q(8));
        assert!(!authorized(&twice));
        // A charge to another mandate uses nothing of this one.
        let other = stating(vec![(two_attempts(), p(1), 3)])
            .charged(&d(7), &q(4))
            .charged(&d(7), &q(4));
        assert!(other.attempts_used(&d(1)) == Mag::zero());
        assert!(authorized(&other));
        // The loss allowed in all is 20: after 15, an act that can lose 5 fits and 6 does not.
        let spent = stating(vec![(orders_on_a(&[]), p(1), 3)]).charged(&d(1), &q(15));
        let losing = |worst_loss: u64| {
            live_dispatch_authorized(
                &spent,
                &certified(order("A"), 4, worst_loss),
                &n(9),
                &utc(1500, 1),
            )
        };
        assert!(losing(5));
        assert!(!losing(6));
    }

    /// `handoff_recheck_does_not_double_charge`: an attempt already charged, which leaves no
    /// attempt, may still be handed off, where a fresh dispatch may not; and a stop or the
    /// window's end still refuses it.
    #[test]
    fn a_recheck_of_a_charged_attempt_charges_nothing() {
        let one_attempt = || mandate(&[], vec![order("A")], 1, Admits::CertifiedOnly);
        let charged = stating(vec![(one_attempt(), p(1), 3)]).charged(&d(1), &q(4));
        assert!(!authorized(&charged));
        let recheck = |auth: &AuthorityState, id: u8, when: UtcInstant| {
            handoff_recheck_authorized(auth, &d(id), &order("A"), &n(9), &when)
        };
        assert!(recheck(&charged, 1, utc(1500, 1)));
        assert!(!recheck(&charged, 2, utc(1500, 1)));
        assert!(!recheck(&charged, 1, utc(2001, 1)));
        let stopped = charged.stating(stop_all(&[1]), p(2), n(5));
        assert!(!recheck(&stopped, 1, utc(1500, 1)));
    }

    /// `unapproved_riskBudgeted_blocks_dispatch`: a risk-budgeted claim needs a mandate that
    /// admits it, and its downside within that mandate's limit.
    #[test]
    fn a_risk_budgeted_act_needs_a_mandate_that_admits_it() {
        let budgeted = |admits: Admits, downside: u64| {
            let auth = stating(vec![(mandate(&[], vec![order("A")], 5, admits), p(1), 3)]);
            let dispatch = Dispatch {
                act: order("A"),
                notional: q(4),
                worst_loss: q(4),
                basis: ClaimBasis::RiskBudgeted {
                    downside_budget: q(downside),
                },
            };
            live_dispatch_authorized(&auth, &dispatch, &n(9), &utc(1500, 1))
        };
        assert!(!budgeted(Admits::CertifiedOnly, 0));
        assert!(budgeted(Admits::RiskBudgetedUpTo { limit: q(2) }, 2));
        assert!(!budgeted(Admits::RiskBudgetedUpTo { limit: q(2) }, 3));
        // A certified claim is admitted by either.
        assert!(authorized(&stating(vec![(
            mandate(
                &[],
                vec![order("A")],
                5,
                Admits::RiskBudgetedUpTo { limit: q(2) }
            ),
            p(1),
            3
        )])));
    }

    /// An instruction names its mandate by its digest: the dispatch is authorized under that
    /// one, and another mandate that would authorize it is not it.
    #[test]
    fn a_dispatch_is_authorized_under_the_mandate_it_names() {
        let auth = stating(vec![
            (orders_on_a(&[]), p(1), 3),
            (
                mandate(&[1], vec![cancel("A")], 5, Admits::CertifiedOnly),
                p(2),
                3,
            ),
        ]);
        let under = |id: u8, act: ActScope| {
            authorized_under(&auth, &d(id), &certified(act, 4, 4), &n(9), &utc(1500, 1))
        };
        assert!(under(1, order("A")));
        assert!(!under(2, order("A")));
        assert!(under(2, cancel("A")));
        assert!(!under(1, cancel("A")));
        assert!(!under(3, order("A")));
    }

    fn recovery(follows: &[u8]) -> Statement {
        Statement {
            follows: head(follows),
            said: Said::Recovery {
                mandate: RecoveryMandate::of(agreement("A"), vec![cancel("A")], q(5), utc(2000, 1))
                    .expect("the loss allowed is not negative"),
            },
        }
    }

    /// `RecoveryDispatchAuthorized`: a reduction on a distressed account is authorized by the
    /// principal's recovery mandate for that account, for a reduction it permits, within its
    /// loss and its time, from the cut the desk has it. A stop does not reach it.
    #[test]
    fn a_recovery_mandate_authorizes_the_reductions_it_permits() {
        let auth = stating(vec![(recovery(&[]), p(1), 3), (stop_all(&[1]), p(2), 4)]);
        let reducing = |auth: &AuthorityState, account: &str, act: ActScope, loss: u64, when| {
            recovery_dispatch_authorized(
                auth,
                &Reduction {
                    account: agreement(account),
                    act,
                    recovery_loss: q(loss),
                },
                &n(9),
                &when,
            )
        };
        assert!(reducing(&auth, "A", cancel("A"), 5, utc(1500, 1)));
        assert!(!reducing(&auth, "B", cancel("A"), 5, utc(1500, 1)));
        assert!(!reducing(&auth, "A", order("A"), 5, utc(1500, 1)));
        assert!(!reducing(&auth, "A", cancel("A"), 6, utc(1500, 1)));
        assert!(!reducing(&auth, "A", cancel("A"), 5, utc(2001, 1)));
        let by_another = stating(vec![(recovery(&[]), by("another", 1), 3)]);
        assert!(!reducing(&by_another, "A", cancel("A"), 5, utc(1500, 1)));
        let not_yet = stating(vec![(recovery(&[]), p(1), 10)]);
        assert!(!reducing(&not_yet, "A", cancel("A"), 5, utc(1500, 1)));
        // A loss that is negative is no loss a mandate allows.
        let negative = Q::from_u64(1).neg();
        assert!(RecoveryMandate::of(agreement("A"), Vec::new(), negative, utc(1, 1)).is_none());
    }

    fn every_act() -> Vec<ActScope> {
        vec![
            order("A"),
            cancel("A"),
            transfer("A", "B"),
            exercise("A"),
            work(),
        ]
    }

    fn third() -> Q {
        Q::from_u64_ratio(Sign::Pos, 1, PosMag::from_u64(3).expect("three"))
    }

    /// A mandate that uses every form: each act, a rational no decimal writes, an instant
    /// before the epoch, a risk budget, and a head.
    fn a_full_mandate() -> Statement {
        Statement {
            follows: head(&[255]),
            said: Said::Mandate {
                mandate: Mandate {
                    covered_acts: every_act(),
                    bounds: MandateBounds::of(
                        Q::zero(),
                        PosQ::of(
                            PosMag::from_u64(7).expect("seven"),
                            PosMag::from_u64(3).expect("three"),
                        ),
                        PosMag::from_u64(1_000_000).expect("a million"),
                        utc(-5, 1_000_000_000),
                        utc(1_765_152_000_000_000_000, 1),
                        Admits::RiskBudgetedUpTo { limit: third() },
                    )
                    .expect("the loss allowed is not negative"),
                },
            },
        }
    }

    fn a_full_recovery() -> Statement {
        Statement {
            follows: head(&[171]),
            said: Said::Recovery {
                mandate: RecoveryMandate::of(agreement("A"), every_act(), third(), utc(2000, 1))
                    .expect("the loss allowed is not negative"),
            },
        }
    }

    /// Every statement is read back from its own tree as itself.
    #[test]
    fn a_statement_is_read_back_from_its_tree() {
        let all = [
            a_full_mandate(),
            orders_on_a(&[]),
            mandate(&[1], Vec::new(), 1, Admits::CertifiedOnly),
            stop_all(&[2]),
            stop_account(&[3], "A"),
            stop(&[4], StopScope::Route { route: route("A") }),
            a_full_recovery(),
        ];
        for statement in all {
            let read = statement_from(&statement_to(&statement));
            assert!(read == Some(statement));
        }
    }

    fn number(digits: &str) -> Node {
        Node::Number {
            bytes: Text::from_bytes(digits.as_bytes()),
        }
    }

    fn text(written: &str) -> Node {
        Node::Text {
            bytes: Text::from_bytes(written.as_bytes()),
        }
    }

    fn items(node: Node) -> Vec<Node> {
        match node {
            Node::Array { items } => items,
            Node::Object { .. }
            | Node::Text { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null => panic!("the node is an array"),
        }
    }

    /// The tree of `orders_on_a(&[1])`, with one part of its bounds replaced.
    fn with_bound(place: usize, part: Node) -> Node {
        let mut statement = items(statement_to(&orders_on_a(&[1])));
        let mut said = items(statement.remove(2));
        let mut bounds = items(said.remove(1));
        bounds[place] = part;
        said.push(Node::Array { items: bounds });
        statement.push(Node::Array { items: said });
        Node::Array { items: statement }
    }

    /// The same tree, with the form of the head it extends replaced.
    fn following(form: Vec<Node>) -> Node {
        let mut statement = items(statement_to(&orders_on_a(&[1])));
        statement[0] = Node::Array { items: form };
        Node::Array { items: statement }
    }

    /// The form of a head named by these hexadecimal digits.
    fn named(written: &str) -> Vec<Node> {
        vec![number("1"), text(written)]
    }

    fn ratio(numer: &str, denom: &str) -> Node {
        Node::Array {
            items: vec![number(numer), number(denom)],
        }
    }

    /// A tree that is not the form of a statement is no statement: a part missing or one too
    /// many, a form no sum has, a number that is no numeral or is out of what its part holds,
    /// a digest that is not 64 lowercase hexadecimal digits.
    #[test]
    fn a_tree_that_is_not_a_statement_s_form_is_none() {
        // The control: the tree with a part replaced by an equal one is the statement.
        assert!(statement_from(&with_bound(2, number("5"))) == Some(orders_on_a(&[1])));
        assert!(statement_from(&with_bound(0, ratio("20", "1"))) == Some(orders_on_a(&[1])));
        assert!(statement_from(&with_bound(0, ratio("40", "2"))) == Some(orders_on_a(&[1])));
        let one = "01".repeat(32);
        assert!(statement_from(&following(named(&one))) == Some(orders_on_a(&[1])));
        assert!(statement_from(&following(vec![number("0")])) == Some(orders_on_a(&[])));
        // No attempts, attempts that are no digits, and digits with a sign.
        assert!(statement_from(&with_bound(2, number("0"))).is_none());
        assert!(statement_from(&with_bound(2, number("five"))).is_none());
        assert!(statement_from(&with_bound(2, number("+5"))).is_none());
        assert!(statement_from(&with_bound(2, number(""))).is_none());
        assert!(statement_from(&with_bound(2, number("5.0"))).is_none());
        // A loss allowed that is negative, over nothing, or a bare number.
        assert!(statement_from(&with_bound(0, ratio("-1", "1"))).is_none());
        assert!(statement_from(&with_bound(0, ratio("20", "0"))).is_none());
        assert!(statement_from(&with_bound(0, ratio("20", "-1"))).is_none());
        assert!(statement_from(&with_bound(0, number("20"))).is_none());
        assert!(statement_from(&with_bound(0, ratio("-", "1"))).is_none());
        // A notional of nothing.
        assert!(statement_from(&with_bound(1, ratio("0", "1"))).is_none());
        // A form of what is admitted that there is not.
        assert!(statement_from(&with_bound(
            5,
            Node::Array {
                items: vec![number("2")]
            }
        ))
        .is_none());
        // A head that is short, long, in capitals, not hexadecimal, or not text; a head
        // beside the form that says there is none; and a form there is not.
        assert!(statement_from(&following(named(&"01".repeat(31)))).is_none());
        assert!(statement_from(&following(named(&"01".repeat(33)))).is_none());
        assert!(statement_from(&following(named(&"AB".repeat(32)))).is_none());
        assert!(statement_from(&following(named(&"0g".repeat(32)))).is_none());
        assert!(statement_from(&following(vec![number("1"), number("1")])).is_none());
        assert!(statement_from(&following(vec![number("1")])).is_none());
        assert!(statement_from(&following(vec![number("0"), text(&one)])).is_none());
        assert!(statement_from(&following(vec![number("2"), text(&one)])).is_none());
        assert!(statement_from(&following(named(&"ab".repeat(32)))) == Some(orders_on_a(&[171])));
        // A statement with a part too many, a part missing, and a kind there is not.
        let whole = || items(statement_to(&orders_on_a(&[1])));
        let mut too_many = whole();
        too_many.push(Node::Null);
        assert!(statement_from(&Node::Array { items: too_many }).is_none());
        let mut too_few = whole();
        too_few.pop();
        assert!(statement_from(&Node::Array { items: too_few }).is_none());
        let mut another_kind = whole();
        another_kind[1] = number("3");
        assert!(statement_from(&Node::Array {
            items: another_kind
        })
        .is_none());
        // A mandate's body under the number of a stop.
        let mut as_a_stop = whole();
        as_a_stop[1] = number("1");
        assert!(statement_from(&Node::Array { items: as_a_stop }).is_none());
        assert!(statement_from(&Node::Null).is_none());
        assert!(statement_from(&Node::Array { items: Vec::new() }).is_none());
    }

    /// A principal's frame is a statement beside its attestation's bytes, both.
    #[test]
    fn a_principal_s_frame_is_a_statement_and_its_attestation() {
        let attestation = || text("a signature");
        let framed = |parts: Vec<Node>| principal_stated(&Node::Array { items: parts });
        let said = || statement_to(&orders_on_a(&[]));
        assert!(framed(vec![said(), attestation()]) == Some(orders_on_a(&[])));
        assert!(framed(vec![said()]).is_none());
        assert!(framed(vec![said(), Node::Null]).is_none());
        assert!(framed(vec![attestation(), said()]).is_none());
        assert!(framed(vec![said(), attestation(), attestation()]).is_none());
        assert!(principal_stated(&said()).is_none());
    }
}
