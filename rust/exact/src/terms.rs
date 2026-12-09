//! The terms an act is judged under: what each step of an origin's protocol asks of the origin,
//! and what the origin charges for it.
//!
//! A protocol is the lifecycle of one kind of interest at an origin (an order, an RFQ, a
//! subscription), named by the origin and the interest's kind; or an origin's request and reply,
//! one per origin, for the requests that open no interest, whose one state, answered, is
//! terminal. A protocol is not a document: one origin may state one protocol's steps across many.
//! A protocol is a state machine: a step leaves one of a set of states (none, for a step that
//! opens an interest) and reaches one of a set, never empty, the outcomes its origin may give, so
//! one step may end in several states and one state be reached by several steps. No step leaves
//! a terminal state. Each step says what it is (`StepEffect`): information alone, or a change of
//! state the client asks, or a change the origin makes on its own, unasked: an acceptance, a
//! fill, an expiry, a rejection. That is by the origin's own statement of the step. It is not
//! what the step costs, which the pay terms and schedules say.
//!
//! A pay term is `Schema.lean`'s `Conduct.pay` on a step's cause: the asset, and the amount as an
//! expression over the step's named numbers, by their quantity names. A **schedule** says that the
//! pay terms of the protocols it covers are the whole of what the origin charges for their steps,
//! with the passages that make it so: the schedule's own text, and where that does not say it is
//! exhaustive, the origin's rule or agreement clause that makes the fees it posts the fees. So the
//! cost of a step is fixed by closure: under a schedule, a step of a covered protocol is charged
//! exactly its pay terms, and a step no pay term is on is charged nothing; a step of a protocol no
//! schedule covers has no cost the terms fix, whatever terms are on it, since nothing says they
//! are all. A source's own statement that its use is free, scoped as it scopes it, is such a
//! schedule, with no pay terms.
//!
//! The closure rests on premises these terms do not establish:
//!
//! - A schedule covers the protocols of one agreement and every account under it, at the revision
//!   in hand. An origin that serves under two agreements names a protocol for each, and every
//!   credential a row admits acts under the agreement whose protocol the row names, so two
//!   credentials on one route under different terms are a row named wrongly.
//! - No charge beyond the schedule has been agreed with or communicated to the account. Only its
//!   holder can say so, and the cash law checks it posting by posting.
//! - Who pays a charge is the terms' to say, never the request's authentication: a request that
//!   names no account can still put a charge on the desk (S3 bills an unsigned read to the
//!   bucket's owner). So a read that names no account is closed by its source's terms like any
//!   other.
//! - The terms are the revision in hand when the view is made. Until terms arrive as records, a
//!   replay of an earlier tape is judged under today's terms and not under the terms usable at its
//!   own cut.
//!
//! The fold admits an act under the law of information only where the terms in hand fix that it
//! costs nothing.
//!
//! The terms are written as plain data, which anyone may put together (`ProtocolWritten`,
//! `ScheduleWritten`, `PayWritten`), and `in_force` makes them the terms in force where they are a
//! set: no protocol twice; in each, no state twice and no step twice, each step's states its
//! protocol's, and each step's code in its protocol's registry, since a step's code is a name only
//! within its protocol; each protocol a schedule covers one the terms state, and none covered more
//! than once; each pay term of a step there is, its expression reading only its inputs; and every
//! protocol, step, schedule and pay term citing at least one passage, since a term that rests on
//! no passage is no term. Where they are not a set, `first_fault` names the first term that breaks
//! a rule, by its place among them, and the rule it breaks. Whether a passage is the one that
//! governs the agreement and revision in hand is the archive's provenance, which the citation's
//! digest names. The view takes the terms at construction, as it takes the descriptions, until
//! terms arrive as records.
//!
//! A venue that charges by the fill states a charge on fills per liquidity role, in force for the
//! listings whose terms name its branch (a Kalshi series' fee formula) and reading the listing's
//! numbers it names (that series' fee multiplier); a protocol with branches charges a fill of a
//! listing no branch is in force for nothing the terms fix, never zero. Where the venue rounds an
//! order's charges together, a **fold** carries amounts from one fill of an interest to the next,
//! and gives each fill's charge from its trade charge, its revenue, the account's balance grid and
//! what came before it: Kalshi's fee accumulator, which rebates an order's rounding in steps of the
//! grid, and Polymarket US's cap on an order's rounded total are folds.
//!
//! An order protocol also states the least quantity its interests fill in, every fill a whole
//! number of it, either as one quantum or as the quantum each listing's own terms state, and the
//! precision an account's balance in an asset is held to under the agreement the protocol is of,
//! the balance a whole number of it after every fill. Kalshi fills in hundredths of a contract and
//! holds a direct member's dollars to $0.0001; Polymarket US states each market's step as the
//! market's own. Where two agreements a listing is under state one of its terms, a **precedence**
//! the venue states says whose stands: Kalshi's event over its series for the event's fee. With the charges, they
//! bound what a take can debit: its fills are whole numbers of the least fill, and each fill's
//! debit is aligned to the balance's precision.
//!
//! What a fill takes from the buying power of its pool is a **draw**, by the side of its listing's
//! book and whether it opens a position or closes one, on the keeper's statement of that buying
//! power (its attestation's projection, Kalshi's available balance). An **order** a step opens is
//! stated by the step's named numbers that are its quantity and its limit price. With the draw,
//! the charge on fills, the least fill and the balance's precision, that is what bounds the most an
//! order can take however it fills (`funding::order_debit`).
//!
//! What a unit held from a fill is **paid** when the venue settles its listing is the venue's own
//! statement too: the provision under which the venue's power fixes the listing's payout (a fix the
//! power writes on the listing), and what a unit held from a fill on each side of the book is paid
//! from the value fixed. Kalshi fixes what a contract's YES side is paid, which a buy holds; a sale
//! of YES is a purchase of NO, paid the rest of the dollar. With the fills, that is what makes a
//! position's outcome cash.
//!
//! Where these differ from `Schema.lean`: a step holds only what the laws here read, its states
//! and what it asks. Its sender's role, its fields' specifications, its validity and what it
//! spawns come with the laws that read them.

use alloc::vec::Vec;

use crate::amount::{Inputs, Rounding, ScalarExpr};
use crate::description::{Citation, Code};
use crate::history::{NamedNumber, Side};
use crate::name::{Asset, Protocol, Quantity, Role, Scoped, State, Step};
use crate::num::{PosQ, Sign, Q};
use crate::opt::Opt;
use crate::schema::{Param, ParamValue};
use crate::text::{same_bytes, Text};

/// What a step asks of its origin, by the origin's own statement of it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StepEffect {
    /// Information alone: the client requests no change of state at the origin. For HTTP, a safe
    /// method says so (RFC 9110 section 9.2.1), or the origin's own statement that an operation of
    /// another method only returns information; a subscription's commands ask for its stream,
    /// which lasts as long as the stream. This says nothing of what the step costs, which the pay
    /// terms fix under a schedule, nor of what the origin does unasked.
    Informs,
    /// A change of state at the origin that the client asks: an order placed or cancelled, a
    /// transfer.
    Acts,
    /// A change of state the origin makes on its own, which no frame of the client's asks: an
    /// order accepted, filled, expired or rejected.
    Moves,
}

/// One state of a protocol, by its code within the protocol, and whether it is terminal.
pub struct StateWritten {
    pub code: Text,
    pub terminal: bool,
}

/// One step of a protocol: its code, in its protocol's registry; the states it may leave, none
/// for a step that opens an interest; the states it may reach, at least one; what it is; and the
/// passages that state it.
pub struct StepWritten {
    pub step: Code,
    pub from: Vec<Text>,
    pub to: Vec<Text>,
    pub effect: StepEffect,
    pub passages: Vec<Citation>,
}

/// A protocol as it is written: its name, its states, its steps, and the passages that state it.
pub struct ProtocolWritten {
    pub protocol: Code,
    pub states: Vec<StateWritten>,
    pub steps: Vec<StepWritten>,
    pub passages: Vec<Citation>,
}

/// A pay term as it is written: the step whose cause it is on, the asset it is paid in, the
/// quantity names of the step's named numbers it reads, its amount as an expression over those
/// by their order, and the passages that state it.
pub struct PayWritten {
    pub protocol: Code,
    pub step: Code,
    pub asset: Code,
    pub inputs: Vec<Code>,
    pub amount: ScalarExpr<usize>,
    pub passages: Vec<Citation>,
}

/// A term of a listing and the code the listing's terms name by it: a charge on fills is in force
/// for a listing whose terms name this code by this term, as a Kalshi series names its fee
/// formula.
pub struct TermIs {
    pub term: Code,
    pub is: Code,
}

/// A charge on each fill of an interest of a protocol in one liquidity role, as it is written:
/// the protocol, the role (a taker's fill or a maker's), the asset it is paid in, the terms of the
/// fill's listing it is in force under (none, where it is in force for every listing), the
/// listing's numbers its amount reads, by name, its amount as an expression over the fill's
/// quantity (input 0), its price (input 1) and each number it reads in order (inputs 2, 3, …),
/// and the passages that state it. A venue that charges by the fill charges each fill by its own
/// numbers and role, which no step of the desk's says: a taker's fill happens inside the step that
/// crossed, at prices that step does not state, and a maker's is the origin's own move.
pub struct FillPayWritten {
    pub protocol: Code,
    pub role: Code,
    pub asset: Code,
    pub when: Vec<TermIs>,
    pub reads: Vec<Code>,
    pub amount: ScalarExpr<usize>,
    pub passages: Vec<Citation>,
}

/// What a fill of an order on one side of its listing's book does to the buying power of the pool
/// it is funded from, as the venue states it: the order's protocol; the side of the book, `Buy` or
/// `Sell` (on a venue whose listing is one instrument, that instrument's book); whether the fill
/// opens a position or closes one; the asset the pool's buying power is in; the keeper's statement
/// of that buying power, by the projection of the account's attestation of it (Kalshi's available
/// balance); how much buying power the fill takes, an expression over its quantity (input 0) and
/// price (input 1), negative where it frees buying power; and the passages that state it. Buying
/// power, not cash: a venue that holds margin against a short takes the margin, as PMUS takes
/// $1.00 a contract from a sale of YES not held, and gives the proceeds back.
pub struct DrawWritten {
    pub protocol: Code,
    pub side: Side,
    pub opens: bool,
    pub asset: Code,
    pub projection: Code,
    pub amount: ScalarExpr<usize>,
    pub passages: Vec<Citation>,
}

/// What a draw is on: the asset of the pool's buying power, and the projection of the keeper's
/// attestation that states it.
#[derive(Clone, PartialEq, Eq)]
pub struct DrawnOn {
    pub asset: Code,
    pub projection: Code,
}

/// An order a step of a protocol opens, as the venue states it: the protocol and the step; the
/// step's named numbers that are the order's quantity and its limit price, by their quantity names;
/// the named number of the venue's statement of where the order stands that is the quantity filled
/// so far (FIX's CumQty), by its quantity name; and the passages that state it. The least quantity
/// a fill of it can be is its protocol's (`LeastFillWritten`).
pub struct OrderWritten {
    pub protocol: Code,
    pub step: Code,
    pub quantity: Code,
    pub limit: Code,
    pub filled: Code,
    pub passages: Vec<Citation>,
}

/// An order as its step's named numbers state it, with its protocol's least fill: its quantity,
/// its limit price, and the least quantity a fill of it can be.
#[derive(Clone, PartialEq, Eq)]
pub struct Ordered {
    pub quantity: Q,
    pub limit: Q,
    pub least: PosQ,
}

/// What an interest of a protocol carries from one of its fills to the next, as written: the
/// amounts the interest carries, by name, each zero before its first fill; the amounts each price
/// it fills at carries, by name, each zero before its first fill at that price; and for each fill,
/// in the order the origin takes them, the charge it makes and each amount's next value, the
/// interest's and its price's. Each is an expression over the fill's trade charge (input 0, what
/// the charge on fills in force for it gives), its revenue (input 1, what the fill moves the
/// account's balance by before any charge, negative for a buyer), the grid the account's balance is
/// held to (input 2), the interest's amounts carried into it (inputs 3, 4, …, in order), and then
/// its price's; the cap the venue holds an interest's charges to, where it states one, an
/// expression over the interest's cumulative trade charge (input 0); and the passages that state
/// it. A venue that rounds an order's charges together charges a fill by what came before it in its
/// order, and one that keeps an order's quantity filled at each price by what came before it at its
/// price. Where a cap is stated, the fold's charge is the uncapped rule: each fill is charged the
/// lesser of it and what is left under the cap of the interest's cumulative trade charge with the
/// fill's, less what the interest has been charged, which two amounts the terms carry themselves
/// before the fold's own.
pub struct FoldWritten {
    pub protocol: Code,
    pub asset: Code,
    pub state: Vec<Code>,
    pub per_price: Vec<Code>,
    pub cap: Opt<ScalarExpr<usize>>,
    pub charge: ScalarExpr<usize>,
    pub next: Vec<ScalarExpr<usize>>,
    pub next_per_price: Vec<ScalarExpr<usize>>,
    pub passages: Vec<Citation>,
}

/// A fill through its protocol's fold: what it is charged, and the amounts its interest carries
/// on to its next fill.
pub struct Folded {
    pub charge: Q,
    pub state: Vec<Q>,
    pub per_price: Vec<Q>,
}

/// A schedule as it is written: the protocols whose steps' pay terms it makes the whole of what
/// the origin charges for them, under one agreement, and the passages that make it so.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ChargeScope {
    All,
    Public,
    Account,
}

impl ChargeScope {
    pub fn includes(self, credentialed: bool) -> bool {
        match self {
            ChargeScope::All => true,
            ChargeScope::Public => !credentialed,
            ChargeScope::Account => credentialed,
        }
    }
}

pub struct ScheduleWritten {
    pub access: ChargeScope,
    pub protocols: Vec<Code>,
    pub passages: Vec<Citation>,
}

/// What every fill of an interest of a protocol is a whole number of, as the protocol states it:
/// one quantum whatever the listing, or the quantum each listing's own terms state under a term.
#[derive(Clone, PartialEq, Eq)]
pub enum LeastFill {
    /// This quantum, on every listing: Kalshi fills an order in hundredths of a contract.
    Quantum { quantum: PosQ },
    /// The positive number the listing's terms state under this term, said once: Polymarket US
    /// states each market's step as the market's own.
    ListingTerm { term: Code },
}

/// The least quantity an interest of a protocol fills in, as written: every fill of an interest
/// of the protocol is a whole number of it; and the passages that state it.
pub struct LeastFillWritten {
    pub protocol: Code,
    pub least: LeastFill,
    pub passages: Vec<Citation>,
}

/// The precision an account's balance in an asset is held to under the agreement a protocol is
/// of, as written: after every fill of an interest of the protocol, the balance is a whole number
/// of it; and the passages that state it. Kalshi holds a direct member's dollars to $0.0001 and a
/// non-direct member's to $0.01, so the two memberships are two agreements, and their orders two
/// protocols.
pub struct BalancePrecisionWritten {
    pub protocol: Code,
    pub asset: Code,
    pub quantum: PosQ,
    pub passages: Vec<Citation>,
}

/// Whose statement of a term stands where two agreements a listing is under both state it, as the
/// venue states it: the term; the registry of the agreements whose statement stands, and of those
/// whose statement yields to it; and the passages that state it. Kalshi's event states its fee
/// formula and multiplier over its series' for the event's markets. Where two agreements a listing
/// is under state a term differently and no precedence orders them, the term is not in force for
/// the listing: no source says which it is.
pub struct PrecedenceWritten {
    pub term: Code,
    pub over: Text,
    pub under: Text,
    pub passages: Vec<Citation>,
}

/// What one unit held from a fill on one side of a listing's book is paid when the venue settles
/// the listing, as the venue states it: the order protocol; the side of the book (a buy holds the
/// book's own instrument, a sale what selling it holds, which where a sale of YES is a purchase of
/// NO is the other side); the provision under which the venue's power fixes the listing's payout
/// (`ExerciseEntry::Fix`, which the power writes on the listing), by the registry of its source and
/// the issuer's locator for it; the listing's numbers it reads, by name; what a unit is paid, an
/// expression over the value the fix states (input 0, in the fix's own unit) and each number it
/// reads in order (inputs 1, 2, …); and the passages that state it. Kalshi fixes what a
/// contract's YES side is paid, which a buy holds, and a sale holds NO, paid the rest of the
/// contract's notional value, a number of the market's terms.
pub struct PayoutWritten {
    pub protocol: Code,
    pub side: Side,
    pub source: Text,
    pub locator: Text,
    pub reads: Vec<Code>,
    pub paid: ScalarExpr<usize>,
    pub passages: Vec<Citation>,
}

/// The provision a listing's payout is fixed under, as a payout term names it: the registry of its
/// source, and the issuer's locator for it.
#[derive(Clone, PartialEq, Eq)]
pub struct FixedUnder {
    pub source: Text,
    pub locator: Text,
}

/// The values a term a charge's conditions name can hold, as the venue states them: the term,
/// each code it can name, and the passages that state them. Where every term the conditions of a
/// protocol's charges in one role name has its values stated, those charges partition every
/// assignment of the values: each assignment is held by exactly one charge. So where a fill's
/// parameters leave such a term unsaid, the charge is one of those the assignments consistent with
/// what is said hold, and the most of them bounds it: PMUS's maker rebate tier, stated only through
/// an API our key does not reach, bounds a straight's maker fill at Tier 1's nothing.
pub struct TermValuesWritten {
    pub term: Code,
    pub values: Vec<Code>,
    pub passages: Vec<Citation>,
}

/// The terms in force: protocols, schedules and pay terms of which none is said twice, each
/// schedule of protocols there are, and each pay term of a step there is.
pub struct Terms {
    protocols: Vec<ProtocolWritten>,
    schedules: Vec<ScheduleWritten>,
    pay: Vec<PayWritten>,
    fill_pay: Vec<FillPayWritten>,
    draws: Vec<DrawWritten>,
    folds: Vec<FoldWritten>,
    least_fills: Vec<LeastFillWritten>,
    balance_precisions: Vec<BalancePrecisionWritten>,
    orders: Vec<OrderWritten>,
    precedences: Vec<PrecedenceWritten>,
    payouts: Vec<PayoutWritten>,
    term_values: Vec<TermValuesWritten>,
}

/// A rule of what makes written terms a set.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Rule {
    /// A protocol is said twice, or a state or a step twice in one protocol.
    SaidTwice,
    /// A protocol, a step, a schedule or a pay term cites no passage.
    Uncited,
    /// A step leaves or reaches a state its protocol does not state.
    NotItsProtocolsState,
    /// A step names one state twice among those it leaves, or among those it reaches.
    StateTwiceInAStep,
    /// A step reaches no state.
    ReachesNoState,
    /// A step leaves a terminal state.
    LeavesATerminalState,
    /// A step's code is not in its protocol's registry.
    NotInItsRegistry,
    /// A schedule covers a protocol the terms do not state.
    NoSuchProtocol,
    /// A protocol is covered more than once: by two schedules, or twice by one.
    CoveredTwice,
    /// A pay term is on no step the terms state.
    NoSuchStep,
    /// A pay term's amount reads past the inputs it names.
    PastItsInputs,
    /// A fold's next values are not one for each amount it carries.
    NotOnePerAmount,
    /// A precedence puts an agreement over its own kind, or over one another precedence of the
    /// same term puts over it.
    BothWays,
    /// An assignment of the values the terms state for a protocol's charges in one role is held by
    /// none of them, or a term's values are stated as none.
    Uncovered,
    /// A charge's condition names a code its term's stated values do not hold.
    NotAStatedValue,
}

/// Where written terms first break a rule: the term, by its place among them, and the rule.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Fault {
    /// The protocol at this place.
    Protocol { at: usize, rule: Rule },
    /// A state of a protocol, by the protocol's place and its own.
    State {
        protocol: usize,
        at: usize,
        rule: Rule,
    },
    /// A step of a protocol, by the protocol's place and its own.
    Step {
        protocol: usize,
        at: usize,
        rule: Rule,
    },
    /// The schedule at this place.
    Schedule { at: usize, rule: Rule },
    /// A protocol a schedule covers, by the schedule's place and its place in the schedule.
    Covered {
        schedule: usize,
        at: usize,
        rule: Rule,
    },
    /// The pay term at this place.
    Pay { at: usize, rule: Rule },
    /// The charge on fills at this place.
    FillPay { at: usize, rule: Rule },
    /// What fills draw on buying power, the term at this place.
    Draw { at: usize, rule: Rule },
    /// What an interest carries from one fill to the next, the fold at this place.
    Fold { at: usize, rule: Rule },
    /// The least fill at this place.
    LeastFill { at: usize, rule: Rule },
    /// The statement of a term's values at this place.
    TermValues { at: usize, rule: Rule },
    /// The balance precision at this place.
    BalancePrecision { at: usize, rule: Rule },
    /// An order a step opens, the statement at this place.
    Order { at: usize, rule: Rule },
    /// Whose statement of a term stands, the precedence at this place.
    Precedence { at: usize, rule: Rule },
    /// What a unit held is paid at settlement, the payout term at this place.
    Payout { at: usize, rule: Rule },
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

fn same_code(left: &Code, right: &Code) -> bool {
    let registry = same_bytes(left.registry.bytes(), right.registry.bytes());
    let code = same_bytes(left.code.bytes(), right.code.bytes());
    both(registry, code)
}

/// Whether a code names this name: the same registry and the same code.
fn names(code: &Code, registry: &[u8], named: &[u8]) -> bool {
    let of_registry = same_bytes(code.registry.bytes(), registry);
    let of_code = same_bytes(code.code.bytes(), named);
    both(of_registry, of_code)
}

fn is_protocol(written: &ProtocolWritten, protocol: &Protocol) -> bool {
    names(
        &written.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    )
}

fn is_step(written: &StepWritten, step: &Step) -> bool {
    names(&written.step, step.id().registry(), step.id().code())
}

// What makes written terms a set.

fn protocol_before(protocols: &[ProtocolWritten], before: usize, protocol: &Code) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_code(&protocols[j].protocol, protocol);
        found = either(found, same);
        j += 1;
    }
    found
}

fn state_before(states: &[StateWritten], before: usize, code: &[u8]) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = states[j].code.is(code);
        found = either(found, same);
        j += 1;
    }
    found
}

fn is_state(states: &[StateWritten], code: &[u8]) -> bool {
    state_before(states, states.len(), code)
}

fn step_before(steps: &[StepWritten], before: usize, step: &Code) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_code(&steps[j].step, step);
        found = either(found, same);
        j += 1;
    }
    found
}

/// Every state of these is a state of the protocol.
fn all_its_states(states: &[StateWritten], these: &[Text]) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < these.len() {
        let here = is_state(states, these[i].bytes());
        all = both(all, here);
        i += 1;
    }
    all
}

/// Whether one state is named twice among these.
fn names_a_state_twice(these: &[Text]) -> bool {
    let mut twice = false;
    let mut i: usize = 0;
    while i < these.len() {
        let mut j: usize = 0;
        while j < i {
            let same = these[j].is(these[i].bytes());
            twice = either(twice, same);
            j += 1;
        }
        i += 1;
    }
    twice
}

/// Whether the protocol states this state, and states it terminal.
fn is_terminal(states: &[StateWritten], code: &[u8]) -> bool {
    let mut terminal = false;
    let mut j: usize = 0;
    while j < states.len() {
        let here = both(states[j].code.is(code), states[j].terminal);
        terminal = either(terminal, here);
        j += 1;
    }
    terminal
}

/// Whether one of these states is terminal.
fn any_terminal(states: &[StateWritten], these: &[Text]) -> bool {
    let mut any = false;
    let mut i: usize = 0;
    while i < these.len() {
        let here = is_terminal(states, these[i].bytes());
        any = either(any, here);
        i += 1;
    }
    any
}

/// Whether a protocol written is this protocol and has a step of this code.
fn has_step(written: &ProtocolWritten, protocol: &Code, step: &Code) -> bool {
    if same_code(&written.protocol, protocol) {
        step_before(&written.steps, written.steps.len(), step)
    } else {
        false
    }
}

/// Whether some protocol written has a step of this protocol and this code.
fn step_is_there(protocols: &[ProtocolWritten], protocol: &Code, step: &Code) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < protocols.len() {
        let here = has_step(&protocols[i], protocol, step);
        found = either(found, here);
        i += 1;
    }
    found
}

/// An expression reads only inputs before `gathered`, the number of inputs its term names.
fn reads_within(expr: &ScalarExpr<usize>, gathered: usize) -> bool {
    match expr {
        ScalarExpr::Const { value: _ } => true,
        ScalarExpr::Input { name: input } => *input < gathered,
        ScalarExpr::Neg { a } => reads_within(a, gathered),
        ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => reads_within(a, gathered),
        ScalarExpr::Add { a, b } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            both(of_a, of_b)
        }
        ScalarExpr::Mul { a, b } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            both(of_a, of_b)
        }
        ScalarExpr::Least { a, b } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            both(of_a, of_b)
        }
        ScalarExpr::Greatest { a, b } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            both(of_a, of_b)
        }
        ScalarExpr::DivOr { a, b, otherwise } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            let of_otherwise = reads_within(otherwise, gathered);
            both(of_a, both(of_b, of_otherwise))
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            let of_when = reads_within(when_le, gathered);
            let of_otherwise = reads_within(otherwise, gathered);
            both(both(of_a, of_b), both(of_when, of_otherwise))
        }
    }
}

/// One where two names are one, and none where they are not.
fn one_if(same: bool) -> usize {
    if same {
        1
    } else {
        0
    }
}

/// How many times a schedule names a protocol among those it covers.
fn times_in(schedule: &ScheduleWritten, protocol: &Code) -> usize {
    let mut count: usize = 0;
    let mut i: usize = 0;
    while i < schedule.protocols.len() {
        let same = same_code(&schedule.protocols[i], protocol);
        count += one_if(same);
        i += 1;
    }
    count
}

/// How many times the schedules together cover a protocol.
fn times_covered(schedules: &[ScheduleWritten], protocol: &Code, credentialed: bool) -> usize {
    let mut count: usize = 0;
    let mut i: usize = 0;
    while i < schedules.len() {
        if schedules[i].access.includes(credentialed) {
            count += times_in(&schedules[i], protocol);
        }
        i += 1;
    }
    count
}

// Which term first breaks a rule. Each term's own rules are read in one order, and the terms in
// theirs, so the fault named is the first in that order.

/// The fault found so far, or else this one.
fn or_first(so_far: Option<Fault>, next: Option<Fault>) -> Option<Fault> {
    match so_far {
        Some(fault) => Some(fault),
        None => next,
    }
}

/// The rule a protocol itself breaks, where it breaks one: it was said before, or cites nothing.
fn protocol_rule(twice: bool, cited: bool) -> Option<Rule> {
    if twice {
        Some(Rule::SaidTwice)
    } else if cited {
        None
    } else {
        Some(Rule::Uncited)
    }
}

/// How a step stands to its protocol's states: whether every state it leaves and reaches is the
/// protocol's, whether it reaches one, and whether it leaves a terminal one.
struct Between {
    of_its_states: bool,
    each_once: bool,
    reaches: bool,
    leaves_terminal: bool,
}

/// The rule a step breaks, where it breaks one.
fn step_rule(twice: bool, between: Between, named: bool, cited: bool) -> Option<Rule> {
    if twice {
        Some(Rule::SaidTwice)
    } else if !between.of_its_states {
        Some(Rule::NotItsProtocolsState)
    } else if !between.each_once {
        Some(Rule::StateTwiceInAStep)
    } else if !between.reaches {
        Some(Rule::ReachesNoState)
    } else if between.leaves_terminal {
        Some(Rule::LeavesATerminalState)
    } else if !named {
        Some(Rule::NotInItsRegistry)
    } else if cited {
        None
    } else {
        Some(Rule::Uncited)
    }
}

/// The rule a protocol a schedule covers breaks, where it breaks one.
fn covered_rule(stated: bool, once: bool) -> Option<Rule> {
    if !stated {
        Some(Rule::NoSuchProtocol)
    } else if once {
        None
    } else {
        Some(Rule::CoveredTwice)
    }
}

/// The rule a pay term breaks, where it breaks one.
fn pay_rule(of_a_step: bool, within: bool, cited: bool) -> Option<Rule> {
    if !of_a_step {
        Some(Rule::NoSuchStep)
    } else if !within {
        Some(Rule::PastItsInputs)
    } else if cited {
        None
    } else {
        Some(Rule::Uncited)
    }
}

/// The fault of a state of the protocol at `protocol`, where the protocol said it before.
fn state_fault(written: &ProtocolWritten, protocol: usize, at: usize) -> Option<Fault> {
    let twice = state_before(&written.states, at, written.states[at].code.bytes());
    if twice {
        Some(Fault::State {
            protocol,
            at,
            rule: Rule::SaidTwice,
        })
    } else {
        None
    }
}

/// The fault of a step of the protocol at `protocol`, where it breaks a rule.
fn step_fault(written: &ProtocolWritten, protocol: usize, at: usize) -> Option<Fault> {
    let step = &written.steps[at];
    let twice = step_before(&written.steps, at, &step.step);
    let left = all_its_states(&written.states, &step.from);
    let reached = all_its_states(&written.states, &step.to);
    let between = Between {
        of_its_states: both(left, reached),
        each_once: !either(
            names_a_state_twice(&step.from),
            names_a_state_twice(&step.to),
        ),
        reaches: !step.to.is_empty(),
        leaves_terminal: any_terminal(&written.states, &step.from),
    };
    let named = same_bytes(step.step.registry.bytes(), written.protocol.code.bytes());
    let cited = !step.passages.is_empty();
    match step_rule(twice, between, named, cited) {
        Some(rule) => Some(Fault::Step { protocol, at, rule }),
        None => None,
    }
}

/// The fault of the protocol at `at` itself, where it breaks a rule.
fn protocol_own_fault(at: usize, twice: bool, cited: bool) -> Option<Fault> {
    match protocol_rule(twice, cited) {
        Some(rule) => Some(Fault::Protocol { at, rule }),
        None => None,
    }
}

/// The first fault of the protocol at `at`: its own, then its states', then its steps'.
fn protocol_fault(protocols: &[ProtocolWritten], at: usize) -> Option<Fault> {
    let written = &protocols[at];
    let twice = protocol_before(protocols, at, &written.protocol);
    let cited = !written.passages.is_empty();
    let mut found = protocol_own_fault(at, twice, cited);
    let mut j: usize = 0;
    while j < written.states.len() {
        found = or_first(found, state_fault(written, at, j));
        j += 1;
    }
    let mut k: usize = 0;
    while k < written.steps.len() {
        found = or_first(found, step_fault(written, at, k));
        k += 1;
    }
    found
}

/// The fault of a protocol a schedule covers, where it is none the terms state or is covered more
/// than once.
fn covered_fault(
    protocols: &[ProtocolWritten],
    schedules: &[ScheduleWritten],
    schedule: usize,
    at: usize,
) -> Option<Fault> {
    let code = &schedules[schedule].protocols[at];
    let stated = protocol_before(protocols, protocols.len(), code);
    let access = schedules[schedule].access;
    let public_once = either(
        !access.includes(false),
        times_covered(schedules, code, false) == 1,
    );
    let account_once = either(
        !access.includes(true),
        times_covered(schedules, code, true) == 1,
    );
    let once = both(public_once, account_once);
    match covered_rule(stated, once) {
        Some(rule) => Some(Fault::Covered { schedule, at, rule }),
        None => None,
    }
}

/// The fault of the schedule at `at` itself, where it cites no passage.
fn schedule_own_fault(at: usize, cited: bool) -> Option<Fault> {
    if cited {
        None
    } else {
        Some(Fault::Schedule {
            at,
            rule: Rule::Uncited,
        })
    }
}

/// The first fault of the schedule at `at`: its own, then that of each protocol it covers.
fn schedule_fault(
    protocols: &[ProtocolWritten],
    schedules: &[ScheduleWritten],
    at: usize,
) -> Option<Fault> {
    let cited = !schedules[at].passages.is_empty();
    let mut found = schedule_own_fault(at, cited);
    let mut j: usize = 0;
    while j < schedules[at].protocols.len() {
        found = or_first(found, covered_fault(protocols, schedules, at, j));
        j += 1;
    }
    found
}

/// The fault of the pay term at `at`, where it breaks a rule.
fn pay_fault(protocols: &[ProtocolWritten], pay: &[PayWritten], at: usize) -> Option<Fault> {
    let term = &pay[at];
    let of_a_step = step_is_there(protocols, &term.protocol, &term.step);
    let within = reads_within(&term.amount, term.inputs.len());
    let cited = !term.passages.is_empty();
    match pay_rule(of_a_step, within, cited) {
        Some(rule) => Some(Fault::Pay { at, rule }),
        None => None,
    }
}

/// Whether a listing's terms can hold both of these terms: they are of different terms, or name
/// one code by the same term.
fn terms_agree(left: &TermIs, right: &TermIs) -> bool {
    let same_term = same_code(&left.term, &right.term);
    let same_is = same_code(&left.is, &right.is);
    either(!same_term, same_is)
}

/// Whether a term agrees with every one of these.
fn agrees_with_all(term: &TermIs, these: &[TermIs]) -> bool {
    let mut all = true;
    let mut j: usize = 0;
    while j < these.len() {
        let here = terms_agree(term, &these[j]);
        all = both(all, here);
        j += 1;
    }
    all
}

/// Whether some listing's terms can hold every term of both of these: no term of one names
/// another code than the other names by it.
fn whens_overlap(left: &[TermIs], right: &[TermIs]) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < left.len() {
        let here = agrees_with_all(&left[i], right);
        all = both(all, here);
        i += 1;
    }
    all
}

/// Whether two charges on fills can be in force for one fill: of one protocol and role, under
/// terms of the listing that some listing can hold together.
fn same_charge(left: &FillPayWritten, right: &FillPayWritten) -> bool {
    let of_protocol = same_code(&left.protocol, &right.protocol);
    let of_role = same_code(&left.role, &right.role);
    let overlap = whens_overlap(&left.when, &right.when);
    both(both(of_protocol, of_role), overlap)
}

/// Whether a charge on fills before this place can be in force for a fill this one is.
fn fill_pay_before(fill_pay: &[FillPayWritten], before: usize, term: &FillPayWritten) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_charge(&fill_pay[j], term);
        found = either(found, same);
        j += 1;
    }
    found
}

/// The fault of the charge on fills at `at`, where it breaks a rule: its protocol is none the terms
/// state; a charge on the same protocol's fills in the same role, in force under terms a listing
/// can hold with its own, came before it; its amount reads past the fill's two numbers and the
/// listing's numbers it names; or it cites no passage.
fn fill_pay_fault(
    protocols: &[ProtocolWritten],
    fill_pay: &[FillPayWritten],
    at: usize,
) -> Option<Fault> {
    let term = &fill_pay[at];
    let stated = protocol_before(protocols, protocols.len(), &term.protocol);
    let twice = fill_pay_before(fill_pay, at, term);
    let width = 2 + term.reads.len();
    let within = reads_within(&term.amount, width);
    let cited = !term.passages.is_empty();
    match fill_pay_rule(stated, twice, within, cited) {
        Some(rule) => Some(Fault::FillPay { at, rule }),
        None => None,
    }
}

/// The rule a charge on fills breaks, from what holds of it: whether its protocol is stated,
/// whether a charge of the same protocol and role came before it, whether its amount reads within
/// the fill's numbers, and whether it cites a passage.
fn fill_pay_rule(stated: bool, twice: bool, within: bool, cited: bool) -> Option<Rule> {
    if !stated {
        Some(Rule::NoSuchProtocol)
    } else if twice {
        Some(Rule::SaidTwice)
    } else if !within {
        Some(Rule::PastItsInputs)
    } else if cited {
        None
    } else {
        Some(Rule::Uncited)
    }
}

/// Whether a charge on fills is of this protocol and role.
fn is_fill_pay_of(term: &FillPayWritten, protocol: &Protocol, role: &Role) -> bool {
    let of_protocol = names(
        &term.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    );
    let of_role = names(&term.role, role.id().registry(), role.id().code());
    both(of_protocol, of_role)
}

/// Whether a parameter of a listing names this code by this term: it is the term, and holds the
/// named code.
fn param_names(param: &Param, term: &TermIs) -> bool {
    let of_term = names(
        &term.term,
        param.quantity.id().registry(),
        param.quantity.id().code(),
    );
    let is_code = match &param.value {
        ParamValue::Quantity { quantity } => {
            names(&term.is, quantity.id().registry(), quantity.id().code())
        }
        ParamValue::Scalar { value: _ }
        | ParamValue::Instant { value: _ }
        | ParamValue::Asset { asset: _ }
        | ParamValue::Flag { value: _ }
        | ParamValue::Legs { items: _ }
        | ParamValue::Agreement { agreement: _ }
        | ParamValue::Source { source: _ }
        | ParamValue::Inline { source: _, text: _ } => false,
    };
    both(of_term, is_code)
}

/// Whether a listing's terms name this code by this term.
fn term_holds(term: &TermIs, listing: &[Param]) -> bool {
    let mut found = false;
    let mut k: usize = 0;
    while k < listing.len() {
        let here = param_names(&listing[k], term);
        found = either(found, here);
        k += 1;
    }
    found
}

/// Whether a listing's terms hold every one of these.
fn when_holds(when: &[TermIs], listing: &[Param]) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < when.len() {
        let here = term_holds(&when[i], listing);
        all = both(all, here);
        i += 1;
    }
    all
}

/// What a listing's readings of one number come to, with one more parameter, where it is of the
/// name and holds a number. The name is `named`, since in the model Aeneas writes a parameter
/// called `name` hides the module `name` that `Quantity` and `Scoped` are read from.
fn param_said_with(so_far: Said, param: &Param, named: &Code) -> Said {
    let of_name = names(
        named,
        param.quantity.id().registry(),
        param.quantity.id().code(),
    );
    if of_name {
        match &param.value {
            ParamValue::Scalar { value } => said_again(so_far, value),
            ParamValue::Instant { value: _ }
            | ParamValue::Asset { asset: _ }
            | ParamValue::Quantity { quantity: _ }
            | ParamValue::Flag { value: _ }
            | ParamValue::Legs { items: _ }
            | ParamValue::Agreement { agreement: _ }
            | ParamValue::Source { source: _ }
            | ParamValue::Inline { source: _, text: _ } => Said::Disagree,
        }
    } else {
        so_far
    }
}

/// What the readings so far come to, with one more value of the number.
fn said_again(so_far: Said, value: &Q) -> Said {
    match so_far {
        Said::Unsaid => Said::One {
            value: value.clone(),
        },
        Said::One { value: held } => {
            if held == *value {
                Said::One { value: held }
            } else {
                Said::Disagree
            }
        }
        Said::Disagree => Said::Disagree,
    }
}

/// The number a listing's terms state by this name, where every parameter of the name holds one
/// number and the same one.
fn number_named(name: &Code, listing: &[Param]) -> Opt<Q> {
    let mut said = Said::Unsaid;
    let mut k: usize = 0;
    while k < listing.len() {
        said = param_said_with(said, &listing[k], name);
        k += 1;
    }
    match said {
        Said::One { value } => Opt::Some { value },
        Said::Unsaid | Said::Disagree => Opt::None,
    }
}

/// The values an expression reads so far, and whether every one of them is said.
struct Reading {
    values: Vec<Q>,
    said: bool,
}

/// The values read so far, and the listing's number of this name after them, where it is said.
fn with_number(so_far: Reading, name: &Code, listing: &[Param]) -> Reading {
    match number_named(name, listing) {
        Opt::Some { value } => Reading {
            values: and_value(so_far.values, value),
            said: so_far.said,
        },
        Opt::None => Reading {
            values: so_far.values,
            said: false,
        },
    }
}

/// What a charge on fills charges a fill of this quantity at this price of a listing with these
/// terms, where every number of the listing it reads is said.
fn fill_pay_amount(term: &FillPayWritten, qty: &Q, price: &Q, listing: &[Param]) -> Opt<Q> {
    let mut reading = Reading {
        values: and_value(and_value(Vec::new(), qty.clone()), price.clone()),
        said: true,
    };
    let mut i: usize = 0;
    while i < term.reads.len() {
        reading = with_number(reading, &term.reads[i], listing);
        i += 1;
    }
    if reading.said {
        Opt::Some {
            value: term.amount.eval(&Read {
                values: reading.values,
            }),
        }
    } else {
        Opt::None
    }
}

/// Values with one more after them. Written out, since `vec!` with elements reaches Aeneas through
/// `MaybeUninit`, a type the model has no definition of.
fn and_value(so_far: Vec<Q>, value: Q) -> Vec<Q> {
    let mut out = so_far;
    out.push(value);
    out
}

/// What the charges on fills say of one fill so far: none is of its protocol and role; some are,
/// none in force for its listing; or one is in force, with its charge where what it reads is
/// said.
enum Found {
    NoCharge,
    NoneInForce,
    InForce { charge: Opt<Q> },
}

/// What is found so far, with a charge of the fill's protocol and role not in force for its
/// listing.
fn none_in_force(so_far: Found) -> Found {
    match so_far {
        Found::NoCharge => Found::NoneInForce,
        Found::NoneInForce => Found::NoneInForce,
        Found::InForce { charge } => Found::InForce { charge },
    }
}

/// What is found for a fill with one more charge on fills: its charge, where it is of the fill's
/// protocol and role and in force for its listing; otherwise what was found so far.
fn found_with(
    so_far: Found,
    term: &FillPayWritten,
    protocol: &Protocol,
    role: &Role,
    qty: &Q,
    price: &Q,
    listing: &[Param],
) -> Found {
    let of_it = is_fill_pay_of(term, protocol, role);
    let in_force = when_holds(&term.when, listing);
    if of_it {
        if in_force {
            Found::InForce {
                charge: fill_pay_amount(term, qty, price, listing),
            }
        } else {
            none_in_force(so_far)
        }
    } else {
        so_far
    }
}

/// The charge found for a fill: the one in force; nothing, where no charge is of its protocol and
/// role and a schedule covers the protocol; and no charge the terms fix where charges of its
/// protocol and role are stated and none is in force for its listing.
fn charge_of_found(found: Found, is_covered: bool) -> Opt<Q> {
    match found {
        Found::NoCharge => charge_or_nothing(Opt::None, is_covered),
        Found::NoneInForce => Opt::None,
        Found::InForce { charge } => charge,
    }
}

/// The charge found; or nothing, where none is and a schedule covers the protocol; or no charge.
fn charge_or_nothing(charged: Opt<Q>, is_covered: bool) -> Opt<Q> {
    match charged {
        Opt::Some { value } => Opt::Some { value },
        Opt::None => {
            if is_covered {
                Opt::Some { value: Q::zero() }
            } else {
                Opt::None
            }
        }
    }
}

fn same_side(left: Side, right: Side) -> bool {
    match left {
        Side::Buy => match right {
            Side::Buy => true,
            Side::Sell => false,
        },
        Side::Sell => match right {
            Side::Buy => false,
            Side::Sell => true,
        },
    }
}

fn same_bool(left: bool, right: bool) -> bool {
    if left {
        right
    } else {
        !right
    }
}

/// Whether a draw term is of this protocol, side and opening.
fn draw_is_of(term: &DrawWritten, protocol: &Code, side: Side, opens: bool) -> bool {
    let of_protocol = same_code(&term.protocol, protocol);
    let of_side = both(same_side(term.side, side), same_bool(term.opens, opens));
    both(of_protocol, of_side)
}

/// Whether a draw term before this place is of this protocol, side and opening.
fn draw_before(
    draws: &[DrawWritten],
    before: usize,
    protocol: &Code,
    side: Side,
    opens: bool,
) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = draw_is_of(&draws[j], protocol, side, opens);
        found = either(found, same);
        j += 1;
    }
    found
}

/// The fault of the draw term at `at`, where it breaks a rule: its protocol is none the terms
/// state; a draw of the same protocol, side and opening came before it; its amount reads past the
/// fill's two numbers; or it cites no passage. The rules are a charge on fills' rules.
fn draw_fault(protocols: &[ProtocolWritten], draws: &[DrawWritten], at: usize) -> Option<Fault> {
    let term = &draws[at];
    let stated = protocol_before(protocols, protocols.len(), &term.protocol);
    let twice = draw_before(draws, at, &term.protocol, term.side, term.opens);
    let within = reads_within(&term.amount, 2);
    let cited = !term.passages.is_empty();
    match fill_pay_rule(stated, twice, within, cited) {
        Some(rule) => Some(Fault::Draw { at, rule }),
        None => None,
    }
}

/// The first draw term that breaks a rule over these protocols, in their order. None where they
/// are a set.
pub fn first_draw_fault(protocols: &[ProtocolWritten], draws: &[DrawWritten]) -> Option<Fault> {
    let mut found: Option<Fault> = None;
    let mut d: usize = 0;
    while d < draws.len() {
        found = or_first(found, draw_fault(protocols, draws, d));
        d += 1;
    }
    found
}

/// Whether a payout term is of this protocol and side.
fn payout_is_of(term: &PayoutWritten, protocol: &Code, side: Side) -> bool {
    let of_protocol = same_code(&term.protocol, protocol);
    both(of_protocol, same_side(term.side, side))
}

/// Whether a payout term before this place is of this protocol and side.
fn payout_before(payouts: &[PayoutWritten], before: usize, protocol: &Code, side: Side) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = payout_is_of(&payouts[j], protocol, side);
        found = either(found, same);
        j += 1;
    }
    found
}

/// The fault of the payout term at `at`, where it breaks a rule: its protocol is none the terms
/// state; a payout of the same protocol and side came before it; what it pays reads past the value
/// fixed and the numbers it names; or it cites no passage. The rules are a charge on fills' rules.
fn payout_fault(
    protocols: &[ProtocolWritten],
    payouts: &[PayoutWritten],
    at: usize,
) -> Option<Fault> {
    let term = &payouts[at];
    let stated = protocol_before(protocols, protocols.len(), &term.protocol);
    let twice = payout_before(payouts, at, &term.protocol, term.side);
    let within = reads_within(&term.paid, 1 + term.reads.len());
    let cited = !term.passages.is_empty();
    match fill_pay_rule(stated, twice, within, cited) {
        Some(rule) => Some(Fault::Payout { at, rule }),
        None => None,
    }
}

/// The first payout term that breaks a rule over these protocols, in their order. None where they
/// are a set.
pub fn first_payout_fault(
    protocols: &[ProtocolWritten],
    payouts: &[PayoutWritten],
) -> Option<Fault> {
    let mut found: Option<Fault> = None;
    let mut p: usize = 0;
    while p < payouts.len() {
        found = or_first(found, payout_fault(protocols, payouts, p));
        p += 1;
    }
    found
}

/// Whether a payout term is of this protocol and side, by the protocol's name.
fn payout_names(term: &PayoutWritten, protocol: &Protocol, side: Side) -> bool {
    let of_protocol = names(
        &term.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    );
    both(of_protocol, same_side(term.side, side))
}

/// The provision this payout term names, where it is of the protocol and side; or what was found
/// so far.
fn fixed_under_if(
    term: &PayoutWritten,
    protocol: &Protocol,
    side: Side,
    so_far: Opt<FixedUnder>,
) -> Opt<FixedUnder> {
    if payout_names(term, protocol, side) {
        Opt::Some {
            value: FixedUnder {
                source: term.source.clone(),
                locator: term.locator.clone(),
            },
        }
    } else {
        so_far
    }
}

/// What a payout term pays a unit held where the payout is fixed at this value, on a listing with
/// these terms, where every number of the listing it reads is said.
fn payout_amount(term: &PayoutWritten, fixed: &Q, listing: &[Param]) -> Opt<Q> {
    let mut reading = Reading {
        values: and_value(Vec::new(), fixed.clone()),
        said: true,
    };
    let mut i: usize = 0;
    while i < term.reads.len() {
        reading = with_number(reading, &term.reads[i], listing);
        i += 1;
    }
    if reading.said {
        Opt::Some {
            value: term.paid.eval(&Read {
                values: reading.values,
            }),
        }
    } else {
        Opt::None
    }
}

/// What this payout term pays a unit held where the payout is fixed at this value, on a listing
/// with these terms, where it is of the protocol and side; or what was found so far.
fn paid_if(
    term: &PayoutWritten,
    protocol: &Protocol,
    side: Side,
    fixed: &Q,
    listing: &[Param],
    so_far: Opt<Q>,
) -> Opt<Q> {
    if payout_names(term, protocol, side) {
        payout_amount(term, fixed, listing)
    } else {
        so_far
    }
}

/// The provision a listing's payout to a unit held from a fill of this protocol on this side is
/// fixed under, by these payout terms. Outside `impl Terms`, as `terms_with_draws_unless` is.
fn fixed_under_in(payouts: &[PayoutWritten], protocol: &Protocol, side: Side) -> Opt<FixedUnder> {
    let mut found: Opt<FixedUnder> = Opt::None;
    let mut i: usize = 0;
    while i < payouts.len() {
        found = fixed_under_if(&payouts[i], protocol, side, found);
        i += 1;
    }
    found
}

/// What a unit held from a fill of this protocol on this side is paid where its listing's payout
/// is fixed at this value, on a listing with these terms, by these payout terms. Outside `impl
/// Terms`, as `terms_with_draws_unless` is.
fn paid_in(
    payouts: &[PayoutWritten],
    protocol: &Protocol,
    side: Side,
    fixed: &Q,
    listing: &[Param],
) -> Opt<Q> {
    let mut found: Opt<Q> = Opt::None;
    let mut i: usize = 0;
    while i < payouts.len() {
        found = paid_if(&payouts[i], protocol, side, fixed, listing, found);
        i += 1;
    }
    found
}

/// Whether a draw term is of this protocol, side and opening, by the protocol's name.
fn draw_names(term: &DrawWritten, protocol: &Protocol, side: Side, opens: bool) -> bool {
    let of_protocol = names(
        &term.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    );
    let of_side = both(same_side(term.side, side), same_bool(term.opens, opens));
    both(of_protocol, of_side)
}

/// What this draw term takes from buying power for a fill of this quantity at this price, where
/// it is of the fill's protocol, side and opening; or what was found so far.
fn drawn_if(
    term: &DrawWritten,
    protocol: &Protocol,
    side: Side,
    opens: bool,
    qty: &Q,
    price: &Q,
    so_far: Opt<Q>,
) -> Opt<Q> {
    if draw_names(term, protocol, side, opens) {
        let values = and_value(and_value(Vec::new(), qty.clone()), price.clone());
        Opt::Some {
            value: term.amount.eval(&Read { values }),
        }
    } else {
        so_far
    }
}

/// Whether a fold before this place is of this protocol.
fn fold_before(folds: &[FoldWritten], before: usize, protocol: &Code) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_code(&folds[j].protocol, protocol);
        found = either(found, same);
        j += 1;
    }
    found
}

/// Whether every one of these expressions reads only inputs below `width`.
fn all_within(exprs: &[ScalarExpr<usize>], width: usize) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < exprs.len() {
        let here = reads_within(&exprs[i], width);
        all = both(all, here);
        i += 1;
    }
    all
}

/// The rule a fold breaks, from what holds of it: whether its protocol is stated, whether a fold
/// of the protocol came before it, whether its next values are one for each amount it carries
/// (the interest's and each price's),
/// whether its expressions read within their inputs, and whether it cites a passage.
fn fold_rule(
    stated: bool,
    twice: bool,
    per_amount: bool,
    within: bool,
    cited: bool,
) -> Option<Rule> {
    if !stated {
        Some(Rule::NoSuchProtocol)
    } else if twice {
        Some(Rule::SaidTwice)
    } else if !per_amount {
        Some(Rule::NotOnePerAmount)
    } else if !within {
        Some(Rule::PastItsInputs)
    } else if cited {
        None
    } else {
        Some(Rule::Uncited)
    }
}

/// The fault of the fold at `at`, where it breaks a rule: its protocol is none the terms state; a
/// fold of the same protocol came before it; its next values are not one for each amount it
/// carries; an expression of it reads past the fill's three numbers and the amounts carried; or it
/// cites no passage.
fn fold_fault(protocols: &[ProtocolWritten], folds: &[FoldWritten], at: usize) -> Option<Fault> {
    let term = &folds[at];
    let stated = protocol_before(protocols, protocols.len(), &term.protocol);
    let twice = fold_before(folds, at, &term.protocol);
    let per_interest_amount = term.next.len() == term.state.len();
    let per_price_amount = term.next_per_price.len() == term.per_price.len();
    let per_amount = both(per_interest_amount, per_price_amount);
    let width = 3 + term.state.len() + term.per_price.len();
    let charge_within = reads_within(&term.charge, width);
    let next_within = all_within(&term.next, width);
    let next_per_price_within = all_within(&term.next_per_price, width);
    let cap_within = match &term.cap {
        Opt::Some { value } => reads_within(value, 1),
        Opt::None => true,
    };
    let within = both(
        both(charge_within, cap_within),
        both(next_within, next_per_price_within),
    );
    let cited = !term.passages.is_empty();
    match fold_rule(stated, twice, per_amount, within, cited) {
        Some(rule) => Some(Fault::Fold { at, rule }),
        None => None,
    }
}

/// Whether an order statement before this place is of this protocol's step.
fn order_before(orders: &[OrderWritten], before: usize, protocol: &Code, step: &Code) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let of_protocol = same_code(&orders[j].protocol, protocol);
        let of_step = same_code(&orders[j].step, step);
        found = either(found, both(of_protocol, of_step));
        j += 1;
    }
    found
}

/// The rule an order statement breaks, from what holds of it: whether its step is one the terms
/// state, whether a statement of the same step came before it, and whether it cites a passage.
fn order_rule(of_a_step: bool, twice: bool, cited: bool) -> Option<Rule> {
    if !of_a_step {
        Some(Rule::NoSuchStep)
    } else if twice {
        Some(Rule::SaidTwice)
    } else if cited {
        None
    } else {
        Some(Rule::Uncited)
    }
}

/// The fault of the order statement at `at`, where it breaks a rule: its step is none the terms
/// state; a statement of the same step came before it; or it cites no passage.
fn order_fault(protocols: &[ProtocolWritten], orders: &[OrderWritten], at: usize) -> Option<Fault> {
    let term = &orders[at];
    let of_a_step = step_is_there(protocols, &term.protocol, &term.step);
    let twice = order_before(orders, at, &term.protocol, &term.step);
    let cited = !term.passages.is_empty();
    match order_rule(of_a_step, twice, cited) {
        Some(rule) => Some(Fault::Order { at, rule }),
        None => None,
    }
}

/// The first order statement that breaks a rule over these protocols, in their order. None where
/// they are a set.
pub fn first_order_fault(protocols: &[ProtocolWritten], orders: &[OrderWritten]) -> Option<Fault> {
    let mut found: Option<Fault> = None;
    let mut o: usize = 0;
    while o < orders.len() {
        found = or_first(found, order_fault(protocols, orders, o));
        o += 1;
    }
    found
}

/// The place of the order statement of this protocol's step, where it is this one, or the place
/// found so far.
fn order_place_if(
    term: &OrderWritten,
    protocol: &Protocol,
    step: &Step,
    at: usize,
    so_far: Opt<usize>,
) -> Opt<usize> {
    let of_protocol = names(
        &term.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    );
    let of_step = names(&term.step, step.id().registry(), step.id().code());
    if both(of_protocol, of_step) {
        Opt::Some { value: at }
    } else {
        so_far
    }
}

/// The place of the order statement of this protocol's step among these, where one is stated.
fn order_place(orders: &[OrderWritten], protocol: &Protocol, step: &Step) -> Opt<usize> {
    let mut found: Opt<usize> = Opt::None;
    let mut i: usize = 0;
    while i < orders.len() {
        found = order_place_if(&orders[i], protocol, step, i, found);
        i += 1;
    }
    found
}

/// The order of a quantity and a limit, where the step says each.
fn ordered_if(quantity: Option<Q>, limit: Option<Q>, least: &PosQ) -> Opt<Ordered> {
    match quantity {
        Some(quantity) => match limit {
            Some(limit) => Opt::Some {
                value: Ordered {
                    quantity,
                    limit,
                    least: least.clone(),
                },
            },
            None => Opt::None,
        },
        None => Opt::None,
    }
}

/// The order a step's named numbers state by its order statement: its quantity and its limit, where
/// the step says each once, with its protocol's least fill, where one is stated. Outside `impl
/// Terms`, as `terms_with_draws_unless` is.
fn order_in(
    orders: &[OrderWritten],
    protocol: &Protocol,
    step: &Step,
    fields: &[NamedNumber],
    least: Opt<PosQ>,
) -> Opt<Ordered> {
    match least {
        Opt::None => Opt::None,
        Opt::Some { value: least } => match order_place(orders, protocol, step) {
            Opt::Some { value } => {
                let term = &orders[value];
                let quantity = field_of(fields, &term.quantity);
                let limit = field_of(fields, &term.limit);
                ordered_if(quantity, limit, &least)
            }
            Opt::None => Opt::None,
        },
    }
}

/// What this draw term is on, where it is of the protocol, side and opening; or what was found so
/// far.
fn drawn_on_if(
    term: &DrawWritten,
    protocol: &Protocol,
    side: Side,
    opens: bool,
    so_far: Opt<DrawnOn>,
) -> Opt<DrawnOn> {
    if draw_names(term, protocol, side, opens) {
        Opt::Some {
            value: DrawnOn {
                asset: term.asset.clone(),
                projection: term.projection.clone(),
            },
        }
    } else {
        so_far
    }
}

/// The most found so far, with one more charge: not shown where either is not.
fn most_with(so_far: Opt<Q>, charge: Opt<Q>) -> Opt<Q> {
    match so_far {
        Opt::None => Opt::None,
        Opt::Some { value: most } => match charge {
            Opt::None => Opt::None,
            Opt::Some { value } => Opt::Some {
                value: most.max(&value),
            },
        },
    }
}

/// A charge on fills' role, as the name it is.
fn role_of(term: &FillPayWritten) -> Role {
    Role::of(Scoped::of(
        term.role.registry.bytes(),
        term.role.code.bytes(),
    ))
}

/// The most found so far, with what the terms charge a fill in this charge's role, where it is of
/// the protocol.
fn charged_most(
    stated: &Terms,
    term: &FillPayWritten,
    protocol: &Protocol,
    qty: &Q,
    price: &Q,
    listing: &[Param],
    so_far: Opt<Q>,
) -> Opt<Q> {
    let of_it = names(
        &term.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    );
    if of_it {
        let charge = stated.fill_charge(protocol, &role_of(term), qty, price, listing);
        most_with(so_far, charge)
    } else {
        so_far
    }
}

fn is_up(mode: Rounding) -> bool {
    match mode {
        Rounding::Up => true,
        Rounding::Down | Rounding::HalfUp | Rounding::HalfEven => false,
    }
}

/// Whether every rounding in an amount rounds up, and none lies under a negation, a division or a
/// choice, where rounding up could come out as rounding down. An amount so rounded charges a fill of
/// `m` least fills no more than `m` times what it charges one, since `m` amounts rounded up are no
/// less than their sum rounded up: what bounds an order's charges by its least fills (Lean's
/// `partition_debit_sum_le`). A charge rounded to the nearest does not: PMUS's half-even cent on a
/// fill of 0.01 contract at 0.50 is nothing, and on the order of 10 it is $0.17.
fn rounds_only_up(expr: &ScalarExpr<usize>, guarded: bool) -> bool {
    match expr {
        ScalarExpr::Const { value: _ } => true,
        ScalarExpr::Input { name: _ } => true,
        ScalarExpr::Neg { a } => rounds_only_up(a, true),
        ScalarExpr::Round {
            mode,
            quantum: _,
            a,
        } => {
            let up = both(is_up(*mode), !guarded);
            both(up, rounds_only_up(a, guarded))
        }
        ScalarExpr::Add { a, b } => both(rounds_only_up(a, guarded), rounds_only_up(b, guarded)),
        ScalarExpr::Mul { a, b } => both(rounds_only_up(a, guarded), rounds_only_up(b, guarded)),
        ScalarExpr::Least { a, b } => both(rounds_only_up(a, guarded), rounds_only_up(b, guarded)),
        ScalarExpr::Greatest { a, b } => {
            both(rounds_only_up(a, guarded), rounds_only_up(b, guarded))
        }
        ScalarExpr::DivOr { a, b, otherwise } => {
            let of_a = rounds_only_up(a, true);
            let of_b = rounds_only_up(b, true);
            both(both(of_a, of_b), rounds_only_up(otherwise, true))
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            let of_a = rounds_only_up(a, true);
            let of_b = rounds_only_up(b, true);
            let of_when = rounds_only_up(when_le, true);
            both(
                both(of_a, of_b),
                both(of_when, rounds_only_up(otherwise, true)),
            )
        }
    }
}

/// Whether every charge found so far rounds only up, with one more, where it is of the protocol.
fn rounds_up_if(term: &FillPayWritten, protocol: &Protocol, so_far: bool) -> bool {
    let of_it = names(
        &term.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    );
    if of_it {
        both(so_far, rounds_only_up(&term.amount, false))
    } else {
        so_far
    }
}

/// The most charged, where some charge on fills names the protocol; otherwise what any fill of it is
/// charged: nothing where a schedule covers the protocol, no charge the terms fix where none does.
fn most_or_unnamed(most: Opt<Q>, named: bool, is_covered: bool) -> Opt<Q> {
    if named {
        most
    } else {
        charge_or_nothing(Opt::None, is_covered)
    }
}

/// The first fold that breaks a rule over these protocols, in their order. None where they are a
/// set.
pub fn first_fold_fault(protocols: &[ProtocolWritten], folds: &[FoldWritten]) -> Option<Fault> {
    let mut found: Option<Fault> = None;
    let mut f: usize = 0;
    while f < folds.len() {
        found = or_first(found, fold_fault(protocols, folds, f));
        f += 1;
    }
    found
}

/// The rule a least fill or a balance precision breaks, from what holds of it: whether its
/// protocol is stated, whether one of the same protocol (and, for a precision, the same asset)
/// came before it, and whether it cites a passage. That it is more than zero its type holds.
fn quantum_rule(stated: bool, twice: bool, cited: bool) -> Option<Rule> {
    if !stated {
        Some(Rule::NoSuchProtocol)
    } else if twice {
        Some(Rule::SaidTwice)
    } else if cited {
        None
    } else {
        Some(Rule::Uncited)
    }
}

/// Whether a least fill before this place is of this protocol.
fn least_fill_before(least_fills: &[LeastFillWritten], before: usize, protocol: &Code) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_code(&least_fills[j].protocol, protocol);
        found = either(found, same);
        j += 1;
    }
    found
}

/// The fault of the least fill at `at`, where it breaks a rule: its protocol is none the terms
/// state; a least fill of the same protocol came before it; or it cites no passage.
fn least_fill_fault(
    protocols: &[ProtocolWritten],
    least_fills: &[LeastFillWritten],
    at: usize,
) -> Option<Fault> {
    let term = &least_fills[at];
    let stated = protocol_before(protocols, protocols.len(), &term.protocol);
    let twice = least_fill_before(least_fills, at, &term.protocol);
    let cited = !term.passages.is_empty();
    match quantum_rule(stated, twice, cited) {
        Some(rule) => Some(Fault::LeastFill { at, rule }),
        None => None,
    }
}

/// The first least fill that breaks a rule over these protocols, in their order. None where they
/// are a set.
pub fn first_least_fill_fault(
    protocols: &[ProtocolWritten],
    least_fills: &[LeastFillWritten],
) -> Option<Fault> {
    let mut found: Option<Fault> = None;
    let mut l: usize = 0;
    while l < least_fills.len() {
        found = or_first(found, least_fill_fault(protocols, least_fills, l));
        l += 1;
    }
    found
}

/// Whether two precedences are of one term.
fn same_term(left: &PrecedenceWritten, right: &PrecedenceWritten) -> bool {
    same_code(&left.term, &right.term)
}

/// Whether an earlier precedence says the same as this one.
fn said_before(earlier: &PrecedenceWritten, term: &PrecedenceWritten) -> bool {
    let over = same_bytes(earlier.over.bytes(), term.over.bytes());
    let under = same_bytes(earlier.under.bytes(), term.under.bytes());
    both(same_term(earlier, term), both(over, under))
}

/// Whether an earlier precedence puts the other way round the two agreements this one orders.
fn reversed_before(earlier: &PrecedenceWritten, term: &PrecedenceWritten) -> bool {
    let over = same_bytes(earlier.over.bytes(), term.under.bytes());
    let under = same_bytes(earlier.under.bytes(), term.over.bytes());
    both(same_term(earlier, term), both(over, under))
}

/// What the precedences before this place say of it: whether one says the same, and whether one
/// says the reverse.
struct Before {
    twice: bool,
    reversed: bool,
}

fn before_with(so_far: Before, earlier: &PrecedenceWritten, term: &PrecedenceWritten) -> Before {
    let twice = said_before(earlier, term);
    let reversed = reversed_before(earlier, term);
    Before {
        twice: either(so_far.twice, twice),
        reversed: either(so_far.reversed, reversed),
    }
}

fn precedence_rule(itself: bool, before: Before, cited: bool) -> Option<Rule> {
    if either(itself, before.reversed) {
        Some(Rule::BothWays)
    } else if before.twice {
        Some(Rule::SaidTwice)
    } else if cited {
        None
    } else {
        Some(Rule::Uncited)
    }
}

/// The fault of the precedence at `at`, where it breaks a rule: it puts an agreement over its own
/// kind, or an earlier precedence of its term puts its two the other way round; an earlier one
/// says the same; or it cites no passage.
fn precedence_fault(precedences: &[PrecedenceWritten], at: usize) -> Option<Fault> {
    let term = &precedences[at];
    let itself = same_bytes(term.over.bytes(), term.under.bytes());
    let mut before = Before {
        twice: false,
        reversed: false,
    };
    let mut j: usize = 0;
    while j < at {
        before = before_with(before, &precedences[j], term);
        j += 1;
    }
    let cited = !term.passages.is_empty();
    match precedence_rule(itself, before, cited) {
        Some(rule) => Some(Fault::Precedence { at, rule }),
        None => None,
    }
}

/// The first precedence that breaks a rule, in their order. None where they are a set.
pub fn first_precedence_fault(precedences: &[PrecedenceWritten]) -> Option<Fault> {
    let mut found: Option<Fault> = None;
    let mut p: usize = 0;
    while p < precedences.len() {
        found = or_first(found, precedence_fault(precedences, p));
        p += 1;
    }
    found
}

/// Whether a balance precision is of this protocol and asset.
fn precision_is_of(term: &BalancePrecisionWritten, protocol: &Code, asset: &Code) -> bool {
    let of_protocol = same_code(&term.protocol, protocol);
    let of_asset = same_code(&term.asset, asset);
    both(of_protocol, of_asset)
}

/// Whether a balance precision before this place is of this protocol and asset.
fn precision_before(
    precisions: &[BalancePrecisionWritten],
    before: usize,
    protocol: &Code,
    asset: &Code,
) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = precision_is_of(&precisions[j], protocol, asset);
        found = either(found, same);
        j += 1;
    }
    found
}

/// The fault of the balance precision at `at`, where it breaks a rule: its protocol is none the
/// terms state; a precision of the same protocol and asset came before it; or it cites no passage.
fn precision_fault(
    protocols: &[ProtocolWritten],
    precisions: &[BalancePrecisionWritten],
    at: usize,
) -> Option<Fault> {
    let term = &precisions[at];
    let stated = protocol_before(protocols, protocols.len(), &term.protocol);
    let twice = precision_before(precisions, at, &term.protocol, &term.asset);
    let cited = !term.passages.is_empty();
    match quantum_rule(stated, twice, cited) {
        Some(rule) => Some(Fault::BalancePrecision { at, rule }),
        None => None,
    }
}

/// The first balance precision that breaks a rule over these protocols, in their order. None where
/// they are a set.
pub fn first_balance_precision_fault(
    protocols: &[ProtocolWritten],
    precisions: &[BalancePrecisionWritten],
) -> Option<Fault> {
    let mut found: Option<Fault> = None;
    let mut b: usize = 0;
    while b < precisions.len() {
        found = or_first(found, precision_fault(protocols, precisions, b));
        b += 1;
    }
    found
}

/// The least fill statement of this protocol, where this one is of it; or what was found so far.
fn least_fill_if(
    term: &LeastFillWritten,
    protocol: &Protocol,
    so_far: Opt<LeastFill>,
) -> Opt<LeastFill> {
    let of_it = names(
        &term.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    );
    if of_it {
        Opt::Some {
            value: term.least.clone(),
        }
    } else {
        so_far
    }
}

/// The least fill statement of a protocol among these, where one is stated.
fn least_fill_in(least_fills: &[LeastFillWritten], protocol: &Protocol) -> Opt<LeastFill> {
    let mut found: Opt<LeastFill> = Opt::None;
    let mut i: usize = 0;
    while i < least_fills.len() {
        found = least_fill_if(&least_fills[i], protocol, found);
        i += 1;
    }
    found
}

/// A term's value as a positive rational, where it is one.
fn positive_value(value: &ParamValue) -> Opt<PosQ> {
    match value {
        ParamValue::Scalar { value } => match value {
            Q::Of { sign, size } => match sign {
                Sign::Pos => Opt::Some {
                    value: size.clone(),
                },
                Sign::Neg => Opt::None,
            },
            Q::Zero => Opt::None,
        },
        ParamValue::Instant { value: _ }
        | ParamValue::Asset { asset: _ }
        | ParamValue::Quantity { quantity: _ }
        | ParamValue::Flag { value: _ }
        | ParamValue::Legs { items: _ }
        | ParamValue::Agreement { agreement: _ }
        | ParamValue::Source { source: _ }
        | ParamValue::Inline { source: _, text: _ } => Opt::None,
    }
}

/// How many of a listing's terms seen so far are of one term, and the value of the last of them as
/// a positive rational, where it is one.
struct NamedQuantum {
    count: usize,
    value: Opt<PosQ>,
}

fn named_quantum_with(so_far: NamedQuantum, param: &Param, term: &Code) -> NamedQuantum {
    let of_it = names(
        term,
        param.quantity.id().registry(),
        param.quantity.id().code(),
    );
    if of_it {
        NamedQuantum {
            count: so_far.count + 1,
            value: positive_value(&param.value),
        }
    } else {
        so_far
    }
}

/// The positive number a listing's terms state under a term, where they state it once.
fn listing_quantum(listing: &[Param], term: &Code) -> Opt<PosQ> {
    let mut found = NamedQuantum {
        count: 0,
        value: Opt::None,
    };
    let mut i: usize = 0;
    while i < listing.len() {
        found = named_quantum_with(found, &listing[i], term);
        i += 1;
    }
    if found.count == 1 {
        found.value
    } else {
        Opt::None
    }
}

/// The least fill a statement gives on a listing with these terms.
fn least_on(least: &LeastFill, listing: &[Param]) -> Opt<PosQ> {
    match least {
        LeastFill::Quantum { quantum } => Opt::Some {
            value: quantum.clone(),
        },
        LeastFill::ListingTerm { term } => listing_quantum(listing, term),
    }
}

/// The least fill of a protocol's interests on a listing with these terms, where the protocol
/// states one and the listing what it reads. Outside `impl Terms`, as `terms_with_draws_unless` is.
fn least_fill_on(
    least_fills: &[LeastFillWritten],
    protocol: &Protocol,
    listing: &[Param],
) -> Opt<PosQ> {
    match least_fill_in(least_fills, protocol) {
        Opt::Some { value } => least_on(&value, listing),
        Opt::None => Opt::None,
    }
}

/// The balance precision of this protocol and asset, where this one is of them; or what was found
/// so far.
fn precision_if(
    term: &BalancePrecisionWritten,
    protocol: &Protocol,
    asset: &Asset,
    so_far: Opt<PosQ>,
) -> Opt<PosQ> {
    let of_protocol = names(
        &term.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    );
    let of_asset = names(&term.asset, asset.id().registry(), asset.id().code());
    if both(of_protocol, of_asset) {
        Opt::Some {
            value: term.quantum.clone(),
        }
    } else {
        so_far
    }
}

/// The balance precision of a protocol and an asset among these, where one is stated.
fn precision_in(
    precisions: &[BalancePrecisionWritten],
    protocol: &Protocol,
    asset: &Asset,
) -> Opt<PosQ> {
    let mut found: Opt<PosQ> = Opt::None;
    let mut i: usize = 0;
    while i < precisions.len() {
        found = precision_if(&precisions[i], protocol, asset, found);
        i += 1;
    }
    found
}

/// Whether a fold is of this protocol, by the protocol's name.
fn fold_names(term: &FoldWritten, protocol: &Protocol) -> bool {
    names(
        &term.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    )
}

/// The place of the fold of this protocol, where one is found here, or the place found so far.
fn fold_place_if(
    term: &FoldWritten,
    protocol: &Protocol,
    at: usize,
    so_far: Opt<usize>,
) -> Opt<usize> {
    if fold_names(term, protocol) {
        Opt::Some { value: at }
    } else {
        so_far
    }
}

/// The place of the fold of this protocol among these, where one is stated.
fn fold_place(folds: &[FoldWritten], protocol: &Protocol) -> Opt<usize> {
    let mut found: Opt<usize> = Opt::None;
    let mut i: usize = 0;
    while i < folds.len() {
        found = fold_place_if(&folds[i], protocol, i, found);
        i += 1;
    }
    found
}

/// Zero, this many times.
fn zeros(count: usize) -> Vec<Q> {
    let mut out: Vec<Q> = Vec::new();
    let mut i: usize = 0;
    while i < count {
        out = and_value(out, Q::zero());
        i += 1;
    }
    out
}

/// The values a fold reads for one fill: its trade charge, its revenue, the account's grid, the
/// interest's amounts carried into it, and its price's.
fn fold_values(pay: &Q, revenue: &Q, grid: &Q, state: &[Q], at_price: &[Q]) -> Vec<Q> {
    let mut values = and_value(
        and_value(and_value(Vec::new(), pay.clone()), revenue.clone()),
        grid.clone(),
    );
    let mut i: usize = 0;
    while i < state.len() {
        values = and_value(values, state[i].clone());
        i += 1;
    }
    let mut j: usize = 0;
    while j < at_price.len() {
        values = and_value(values, at_price[j].clone());
        j += 1;
    }
    values
}

/// Each of these expressions' value on one fill's values.
fn next_values(next: &[ScalarExpr<usize>], read: &Read) -> Vec<Q> {
    let mut out: Vec<Q> = Vec::new();
    let mut i: usize = 0;
    while i < next.len() {
        out = and_value(out, next[i].eval(read));
        i += 1;
    }
    out
}

/// How many amounts the terms carry for an interest beside its fold's own: its cumulative trade
/// charge and what it has been charged, where the fold states a cap, and none where it does not.
fn capped_amounts(fold: &FoldWritten) -> usize {
    match &fold.cap {
        Opt::Some { .. } => 2,
        Opt::None => 0,
    }
}

/// These amounts from the one at `from` on.
fn amounts_from(state: &[Q], from: usize) -> Vec<Q> {
    let mut out: Vec<Q> = Vec::new();
    let mut i: usize = from;
    while i < state.len() {
        out = and_value(out, state[i].clone());
        i += 1;
    }
    out
}

/// A cap at a cumulative trade charge.
fn cap_value(cap: &ScalarExpr<usize>, cumulative: &Q) -> Q {
    cap.eval(&Read {
        values: and_value(Vec::new(), cumulative.clone()),
    })
}

/// A fill's charge and the amounts it carries on, its fold's cap applied where the fold states
/// one: the lesser of the fold's own charge and what is left under the cap of the interest's
/// cumulative trade charge with this fill's, less what the interest has been charged; and the two
/// amounts carried on before the fold's own.
fn capped_fold(
    fold: &FoldWritten,
    uncapped: Q,
    pay: &Q,
    state: &[Q],
    next_own: Vec<Q>,
    per_price: Vec<Q>,
) -> Folded {
    match &fold.cap {
        Opt::Some { value } => {
            let cumulative = state[0].add(pay);
            let room = cap_value(value, &cumulative).sub(&state[1]);
            let charge = uncapped.min(&room);
            let charged = state[1].add(&charge);
            let mut carried = and_value(and_value(Vec::new(), cumulative), charged);
            let mut i: usize = 0;
            while i < next_own.len() {
                carried = and_value(carried, next_own[i].clone());
                i += 1;
            }
            Folded {
                charge,
                state: carried,
                per_price,
            }
        }
        Opt::None => Folded {
            charge: uncapped,
            state: next_own,
            per_price,
        },
    }
}

/// A fill through a fold, where the amounts carried into it, the interest's (those the terms carry
/// for its cap first, then the fold's own) and its price's, are the fold's.
fn fold_through(
    fold: &FoldWritten,
    pay: &Q,
    revenue: &Q,
    grid: &Q,
    state: &[Q],
    at_price: &[Q],
) -> Opt<Folded> {
    let kept = capped_amounts(fold);
    let its_amounts = both(
        state.len() == kept + fold.state.len(),
        at_price.len() == fold.per_price.len(),
    );
    if its_amounts {
        let own = amounts_from(state, kept);
        let read = Read {
            values: fold_values(pay, revenue, grid, &own, at_price),
        };
        let uncapped = fold.charge.eval(&read);
        let next_own = next_values(&fold.next, &read);
        let per_price = next_values(&fold.next_per_price, &read);
        Opt::Some {
            value: capped_fold(fold, uncapped, pay, state, next_own, per_price),
        }
    } else {
        Opt::None
    }
}

/// The cap a protocol's fold among these holds an interest's charges to, at a cumulative trade
/// charge, where a fold of the protocol states one. Outside `impl Terms`, as
/// `terms_with_draws_unless` is.
fn fold_cap_in(folds: &[FoldWritten], protocol: &Protocol, cumulative: &Q) -> Opt<Q> {
    match fold_place(folds, protocol) {
        Opt::Some { value } => match &folds[value].cap {
            Opt::Some { value: cap } => Opt::Some {
                value: cap_value(cap, cumulative),
            },
            Opt::None => Opt::None,
        },
        Opt::None => Opt::None,
    }
}

/// A fill of a protocol no fold is stated for: its charge is its trade charge, and it carries
/// nothing, where nothing is carried into it.
fn unfolded(pay: &Q, state: &[Q], at_price: &[Q]) -> Opt<Folded> {
    if both(state.is_empty(), at_price.is_empty()) {
        Opt::Some {
            value: Folded {
                charge: pay.clone(),
                state: Vec::new(),
                per_price: Vec::new(),
            },
        }
    } else {
        Opt::None
    }
}

/// The first term of written terms that breaks a rule of what makes them a set, in their order:
/// the protocols, each with its states and steps, then the schedules, then the pay terms, then
/// the charges on fills. None where they are a set.
pub fn first_fault(
    protocols: &[ProtocolWritten],
    schedules: &[ScheduleWritten],
    pay: &[PayWritten],
    fill_pay: &[FillPayWritten],
) -> Option<Fault> {
    let mut found: Option<Fault> = None;
    let mut i: usize = 0;
    while i < protocols.len() {
        found = or_first(found, protocol_fault(protocols, i));
        i += 1;
    }
    let mut k: usize = 0;
    while k < schedules.len() {
        found = or_first(found, schedule_fault(protocols, schedules, k));
        k += 1;
    }
    let mut j: usize = 0;
    while j < pay.len() {
        found = or_first(found, pay_fault(protocols, pay, j));
        j += 1;
    }
    let mut f: usize = 0;
    while f < fill_pay.len() {
        found = or_first(found, fill_pay_fault(protocols, fill_pay, f));
        f += 1;
    }
    found
}

/// These protocols, schedules, pay terms and charges on fills as the terms in force, where they
/// are a set: where no term of them breaks a rule (`first_fault`).
pub fn in_force(
    protocols: Vec<ProtocolWritten>,
    schedules: Vec<ScheduleWritten>,
    pay: Vec<PayWritten>,
    fill_pay: Vec<FillPayWritten>,
) -> Option<Terms> {
    match first_fault(&protocols, &schedules, &pay, &fill_pay) {
        Some(_) => None,
        None => Some(Terms {
            protocols,
            schedules,
            pay,
            fill_pay,
            draws: Vec::new(),
            folds: Vec::new(),
            least_fills: Vec::new(),
            balance_precisions: Vec::new(),
            orders: Vec::new(),
            precedences: Vec::new(),
            payouts: Vec::new(),
            term_values: Vec::new(),
        }),
    }
}

// What the terms say of a step.

/// What this step asks, where it is the step, or what was found so far.
fn effect_if(written: &StepWritten, step: &Step, so_far: Opt<StepEffect>) -> Opt<StepEffect> {
    if is_step(written, step) {
        Opt::Some {
            value: written.effect,
        }
    } else {
        so_far
    }
}

fn effect_among(steps: &[StepWritten], step: &Step) -> Opt<StepEffect> {
    let mut found: Opt<StepEffect> = Opt::None;
    let mut k: usize = 0;
    while k < steps.len() {
        found = effect_if(&steps[k], step, found);
        k += 1;
    }
    found
}

/// What the step asks, where this is its protocol and it states the step, or what was found so
/// far.
fn effect_in_protocol(
    written: &ProtocolWritten,
    protocol: &Protocol,
    step: &Step,
    so_far: Opt<StepEffect>,
) -> Opt<StepEffect> {
    if is_protocol(written, protocol) {
        match effect_among(&written.steps, step) {
            Opt::Some { value } => Opt::Some { value },
            Opt::None => so_far,
        }
    } else {
        so_far
    }
}

/// What a step of a protocol asks, where the terms state the step.
fn step_in(protocols: &[ProtocolWritten], protocol: &Protocol, step: &Step) -> Opt<StepEffect> {
    let mut found: Opt<StepEffect> = Opt::None;
    let mut i: usize = 0;
    while i < protocols.len() {
        found = effect_in_protocol(&protocols[i], protocol, step, found);
        i += 1;
    }
    found
}

// What the terms say of a state.

/// Whether this state is terminal, where it is the state of this code, or what was found so far.
fn terminal_if(written: &StateWritten, code: &[u8], so_far: Opt<bool>) -> Opt<bool> {
    if same_bytes(written.code.bytes(), code) {
        Opt::Some {
            value: written.terminal,
        }
    } else {
        so_far
    }
}

fn terminal_among(states: &[StateWritten], code: &[u8]) -> Opt<bool> {
    let mut found: Opt<bool> = Opt::None;
    let mut k: usize = 0;
    while k < states.len() {
        found = terminal_if(&states[k], code, found);
        k += 1;
    }
    found
}

/// Whether a state is terminal, where this is its protocol, the state is named in the protocol's
/// own registry, and the protocol states it; or what was found so far.
fn terminal_in_protocol(
    written: &ProtocolWritten,
    protocol: &Protocol,
    state: &State,
    so_far: Opt<bool>,
) -> Opt<bool> {
    let ours = is_protocol(written, protocol);
    let of_it = same_bytes(state.id().registry(), written.protocol.code.bytes());
    if both(ours, of_it) {
        match terminal_among(&written.states, state.id().code()) {
            Opt::Some { value } => Opt::Some { value },
            Opt::None => so_far,
        }
    } else {
        so_far
    }
}

/// Whether a state of a protocol is terminal, where the terms state the state.
fn state_in(protocols: &[ProtocolWritten], protocol: &Protocol, state: &State) -> Opt<bool> {
    let mut found: Opt<bool> = Opt::None;
    let mut i: usize = 0;
    while i < protocols.len() {
        found = terminal_in_protocol(&protocols[i], protocol, state, found);
        i += 1;
    }
    found
}

/// The numbers a pay term reads, each the step's named number of that quantity.
struct Read {
    values: Vec<Q>,
}

impl Inputs<usize> for Read {
    fn value(&self, input: &usize) -> Q {
        self.values[*input].clone()
    }
}

/// What a step's readings of one quantity come to.
enum Said {
    /// None of its named numbers is of the quantity.
    Unsaid,
    /// Every one of them that is says this value.
    One { value: Q },
    /// Two of them say different values, so the step says no one value of it.
    Disagree,
}

/// What the readings so far come to, with one more named number, where it is of the quantity.
fn said_with(so_far: Said, field: &NamedNumber, quantity: &Code) -> Said {
    if names(
        quantity,
        field.quantity.id().registry(),
        field.quantity.id().code(),
    ) {
        match so_far {
            Said::Unsaid => Said::One {
                value: field.value.clone(),
            },
            Said::One { value } => {
                if value == field.value {
                    Said::One { value }
                } else {
                    Said::Disagree
                }
            }
            Said::Disagree => Said::Disagree,
        }
    } else {
        so_far
    }
}

/// The step's named number of a quantity, where the step says it and every reading of it agrees.
/// Readings that disagree leave it unsaid, so a pay term that reads it fixes no charge, in
/// whatever order the row lists them.
fn field_of(fields: &[NamedNumber], quantity: &Code) -> Option<Q> {
    let mut said = Said::Unsaid;
    let mut i: usize = 0;
    while i < fields.len() {
        said = said_with(said, &fields[i], quantity);
        i += 1;
    }
    match said {
        Said::One { value } => Some(value),
        Said::Unsaid | Said::Disagree => None,
    }
}

/// The quantity filled that a statement of where an order of this protocol stands states, by the
/// named number an order statement of the protocol names as filled, where one does and the
/// statement says it once. Outside `impl Terms`, as `terms_with_draws_unless` is.
fn filled_in(orders: &[OrderWritten], protocol: &Protocol, fields: &[NamedNumber]) -> Opt<Q> {
    let mut found: Opt<Q> = Opt::None;
    let mut i: usize = 0;
    while i < orders.len() {
        found = filled_if(&orders[i], protocol, fields, found);
        i += 1;
    }
    found
}

fn filled_if(
    term: &OrderWritten,
    protocol: &Protocol,
    fields: &[NamedNumber],
    so_far: Opt<Q>,
) -> Opt<Q> {
    let of_it = names(
        &term.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    );
    if of_it {
        match field_of(fields, &term.filled) {
            Some(value) => Opt::Some { value },
            None => so_far,
        }
    } else {
        so_far
    }
}

/// What a pay term charges on a step with these named numbers, where every number it reads is
/// said.
fn charge_of(pay: &PayWritten, fields: &[NamedNumber]) -> Option<Q> {
    let mut values: Vec<Q> = Vec::new();
    let mut i: usize = 0;
    while i < pay.inputs.len() {
        match field_of(fields, &pay.inputs[i]) {
            Some(value) => values.push(value),
            None => return None,
        }
        i += 1;
    }
    Some(pay.amount.eval(&Read { values }))
}

fn is_cause(pay: &PayWritten, protocol: &Protocol, step: &Step) -> bool {
    let of_protocol = names(
        &pay.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    );
    let of_step = names(&pay.step, step.id().registry(), step.id().code());
    both(of_protocol, of_step)
}

/// Whether every pay term on a step's cause charges zero so far, with one more term, where it is
/// on the step's cause.
fn and_term(
    all_zero: bool,
    pay: &PayWritten,
    protocol: &Protocol,
    step: &Step,
    fields: &[NamedNumber],
) -> bool {
    if is_cause(pay, protocol, step) {
        let zero = match charge_of(pay, fields) {
            Some(charge) => charge.is_zero(),
            None => false,
        };
        both(all_zero, zero)
    } else {
        all_zero
    }
}

/// Whether a schedule covers a protocol.
fn covers(schedule: &ScheduleWritten, protocol: &Protocol) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < schedule.protocols.len() {
        let named = names(
            &schedule.protocols[i],
            protocol.id().registry(),
            protocol.id().code(),
        );
        found = either(found, named);
        i += 1;
    }
    found
}

/// Whether some schedule covers a protocol.
fn covered(schedules: &[ScheduleWritten], protocol: &Protocol, credentialed: bool) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < schedules.len() {
        let this = both(
            schedules[i].access.includes(credentialed),
            covers(&schedules[i], protocol),
        );
        found = either(found, this);
        i += 1;
    }
    found
}

/// Terms with these draws, where no fault was found in them; none where one was. It stands outside
/// `impl Terms`, since inside it the model Aeneas writes reads `None` as `Terms::none`. Its terms
/// are named `stated`, since a parameter named `terms` would shadow the module's own namespace in
/// that model, and `terms.DrawWritten` would be read as a field of the parameter.
fn terms_with_draws_unless(
    fault: Option<Fault>,
    stated: Terms,
    draws: Vec<DrawWritten>,
) -> Option<Terms> {
    match fault {
        Some(_) => None,
        None => Some(Terms {
            protocols: stated.protocols,
            schedules: stated.schedules,
            pay: stated.pay,
            fill_pay: stated.fill_pay,
            draws,
            folds: stated.folds,
            least_fills: stated.least_fills,
            balance_precisions: stated.balance_precisions,
            orders: stated.orders,
            precedences: stated.precedences,
            payouts: stated.payouts,
            term_values: stated.term_values,
        }),
    }
}

/// Terms with these folds, where no fault was found in them; none where one was. It stands outside
/// `impl Terms` for the reason `terms_with_draws_unless` does, and names its terms `stated` for the
/// same reason.
fn terms_with_folds_unless(
    fault: Option<Fault>,
    stated: Terms,
    folds: Vec<FoldWritten>,
) -> Option<Terms> {
    match fault {
        Some(_) => None,
        None => Some(Terms {
            protocols: stated.protocols,
            schedules: stated.schedules,
            pay: stated.pay,
            fill_pay: stated.fill_pay,
            draws: stated.draws,
            folds,
            least_fills: stated.least_fills,
            balance_precisions: stated.balance_precisions,
            orders: stated.orders,
            precedences: stated.precedences,
            payouts: stated.payouts,
            term_values: stated.term_values,
        }),
    }
}

/// Terms with these least fills, where no fault was found in them; none where one was. Outside
/// `impl Terms`, and naming its terms `stated`, for the reasons `terms_with_draws_unless` gives.
fn terms_with_least_fills_unless(
    fault: Option<Fault>,
    stated: Terms,
    least_fills: Vec<LeastFillWritten>,
) -> Option<Terms> {
    match fault {
        Some(_) => None,
        None => Some(Terms {
            protocols: stated.protocols,
            schedules: stated.schedules,
            pay: stated.pay,
            fill_pay: stated.fill_pay,
            draws: stated.draws,
            folds: stated.folds,
            least_fills,
            balance_precisions: stated.balance_precisions,
            orders: stated.orders,
            precedences: stated.precedences,
            payouts: stated.payouts,
            term_values: stated.term_values,
        }),
    }
}

/// Terms with these balance precisions, where no fault was found in them; none where one was.
/// Outside `impl Terms`, and naming its terms `stated`, for the reasons `terms_with_draws_unless`
/// gives.
fn terms_with_balance_precisions_unless(
    fault: Option<Fault>,
    stated: Terms,
    balance_precisions: Vec<BalancePrecisionWritten>,
) -> Option<Terms> {
    match fault {
        Some(_) => None,
        None => Some(Terms {
            protocols: stated.protocols,
            schedules: stated.schedules,
            pay: stated.pay,
            fill_pay: stated.fill_pay,
            draws: stated.draws,
            folds: stated.folds,
            least_fills: stated.least_fills,
            balance_precisions,
            orders: stated.orders,
            precedences: stated.precedences,
            payouts: stated.payouts,
            term_values: stated.term_values,
        }),
    }
}

/// Terms with these order statements, where no fault was found in them; none where one was. It
/// stands outside `impl Terms` for the reason `terms_with_draws_unless` does, and names its terms
/// `stated` for the same reason.
fn terms_with_orders_unless(
    fault: Option<Fault>,
    stated: Terms,
    orders: Vec<OrderWritten>,
) -> Option<Terms> {
    match fault {
        Some(_) => None,
        None => Some(Terms {
            protocols: stated.protocols,
            schedules: stated.schedules,
            pay: stated.pay,
            fill_pay: stated.fill_pay,
            draws: stated.draws,
            folds: stated.folds,
            least_fills: stated.least_fills,
            balance_precisions: stated.balance_precisions,
            orders,
            precedences: stated.precedences,
            payouts: stated.payouts,
            term_values: stated.term_values,
        }),
    }
}

/// Terms with these precedences, where no fault was found in them; none where one was. Outside
/// `impl Terms`, and naming its terms `stated`, for the reasons `terms_with_draws_unless` gives.
fn terms_with_precedences_unless(
    fault: Option<Fault>,
    stated: Terms,
    precedences: Vec<PrecedenceWritten>,
) -> Option<Terms> {
    match fault {
        Some(_) => None,
        None => Some(Terms {
            protocols: stated.protocols,
            schedules: stated.schedules,
            pay: stated.pay,
            fill_pay: stated.fill_pay,
            draws: stated.draws,
            folds: stated.folds,
            least_fills: stated.least_fills,
            balance_precisions: stated.balance_precisions,
            orders: stated.orders,
            precedences,
            payouts: stated.payouts,
            term_values: stated.term_values,
        }),
    }
}

/// Terms with these payout terms, where no fault was found in them; none where one was. Outside
/// `impl Terms`, and naming its terms `stated`, for the reasons `terms_with_draws_unless` gives.
fn terms_with_payouts_unless(
    fault: Option<Fault>,
    stated: Terms,
    payouts: Vec<PayoutWritten>,
) -> Option<Terms> {
    match fault {
        Some(_) => None,
        None => Some(Terms {
            protocols: stated.protocols,
            schedules: stated.schedules,
            pay: stated.pay,
            fill_pay: stated.fill_pay,
            draws: stated.draws,
            folds: stated.folds,
            least_fills: stated.least_fills,
            balance_precisions: stated.balance_precisions,
            orders: stated.orders,
            precedences: stated.precedences,
            payouts,
            term_values: stated.term_values,
        }),
    }
}

/// Terms with these statements of terms' values, where no fault was found in them; none where one
/// was. Outside `impl Terms`, and naming its terms `stated`, for the reasons
/// `terms_with_draws_unless` gives.
fn terms_with_term_values_unless(
    fault: Option<Fault>,
    stated: Terms,
    term_values: Vec<TermValuesWritten>,
) -> Option<Terms> {
    match fault {
        Some(_) => None,
        None => Some(Terms {
            protocols: stated.protocols,
            schedules: stated.schedules,
            pay: stated.pay,
            fill_pay: stated.fill_pay,
            draws: stated.draws,
            folds: stated.folds,
            least_fills: stated.least_fills,
            balance_precisions: stated.balance_precisions,
            orders: stated.orders,
            precedences: stated.precedences,
            payouts: stated.payouts,
            term_values,
        }),
    }
}

/// A parameter of this term naming each of these codes, in order.
fn params_naming(term: &Code, values: &[Code]) -> Vec<Param> {
    let mut out: Vec<Param> = Vec::new();
    let mut i: usize = 0;
    while i < values.len() {
        out.push(Param {
            quantity: Quantity::of(Scoped::of(term.registry.bytes(), term.code.bytes())),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(
                    values[i].registry.bytes(),
                    values[i].code.bytes(),
                )),
            },
        });
        i += 1;
    }
    out
}

/// The place of the statement of this term's values among these, where one states it.
fn values_place(term_values: &[TermValuesWritten], term: &Code) -> Opt<usize> {
    let mut found: Opt<usize> = Opt::None;
    let mut i: usize = 0;
    while i < term_values.len() {
        found = values_at(same_code(&term_values[i].term, term), i, found);
        i += 1;
    }
    found
}

fn values_at(here: bool, index: usize, found: Opt<usize>) -> Opt<usize> {
    if here {
        Opt::Some { value: index }
    } else {
        found
    }
}

/// Whether one of these codes is this one.
fn holds_code(codes: &[Code], code: &Code) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < codes.len() {
        let here = same_code(&codes[i], code);
        found = either(found, here);
        i += 1;
    }
    found
}

/// Whether a code comes twice among these.
fn a_code_twice(codes: &[Code]) -> bool {
    let mut twice = false;
    let mut i: usize = 0;
    while i < codes.len() {
        let mut j: usize = 0;
        while j < i {
            let same = same_code(&codes[i], &codes[j]);
            twice = either(twice, same);
            j += 1;
        }
        i += 1;
    }
    twice
}

/// The fault of the statement of a term's values at `at`, where it breaks a rule: an earlier one
/// states the same term, or it states a value twice; it states no value; or it cites no passage.
fn term_values_own_fault(term_values: &[TermValuesWritten], at: usize) -> Option<Fault> {
    let it = &term_values[at];
    let mut earlier = false;
    let mut j: usize = 0;
    while j < at {
        let same = same_code(&term_values[j].term, &it.term);
        earlier = either(earlier, same);
        j += 1;
    }
    let twice = either(earlier, a_code_twice(&it.values));
    let rule = if twice {
        Some(Rule::SaidTwice)
    } else if it.values.is_empty() {
        Some(Rule::Uncovered)
    } else if it.passages.is_empty() {
        Some(Rule::Uncited)
    } else {
        None
    };
    match rule {
        Some(rule) => Some(Fault::TermValues { at, rule }),
        None => None,
    }
}

/// Whether two charges on fills are of one protocol and role.
fn of_one_group(left: &FillPayWritten, right: &FillPayWritten) -> bool {
    let of_protocol = same_code(&left.protocol, &right.protocol);
    let of_role = same_code(&left.role, &right.role);
    both(of_protocol, of_role)
}

/// Whether a charge before this place is of its protocol and role, so this one heads no group.
fn group_seen(fill_pay: &[FillPayWritten], at: usize) -> bool {
    let mut seen = false;
    let mut j: usize = 0;
    while j < at {
        let same = of_one_group(&fill_pay[j], &fill_pay[at]);
        seen = either(seen, same);
        j += 1;
    }
    seen
}

/// The places of the statements of the values of every term the conditions of the group headed at
/// `head` name, each once; none where a term they name has no values stated.
fn group_terms(
    fill_pay: &[FillPayWritten],
    term_values: &[TermValuesWritten],
    head: usize,
) -> Opt<Vec<usize>> {
    let mut places: Vec<usize> = Vec::new();
    let mut all_stated = true;
    let mut k: usize = head;
    while k < fill_pay.len() {
        if of_one_group(&fill_pay[k], &fill_pay[head]) {
            let mut w: usize = 0;
            while w < fill_pay[k].when.len() {
                match values_place(term_values, &fill_pay[k].when[w].term) {
                    Opt::Some { value } => {
                        let mut listed = false;
                        let mut p: usize = 0;
                        while p < places.len() {
                            listed = either(listed, places[p] == value);
                            p += 1;
                        }
                        if !listed {
                            places.push(value);
                        }
                    }
                    Opt::None => all_stated = false,
                }
                w += 1;
            }
        }
        k += 1;
    }
    if all_stated {
        Opt::Some { value: places }
    } else {
        Opt::None
    }
}

/// The first charge of the group headed at `head` whose condition names a code its term's stated
/// values do not hold.
fn unstated_value(
    fill_pay: &[FillPayWritten],
    term_values: &[TermValuesWritten],
    head: usize,
) -> Option<Fault> {
    let mut found: Option<Fault> = None;
    let mut k: usize = head;
    while k < fill_pay.len() {
        if of_one_group(&fill_pay[k], &fill_pay[head]) {
            let mut w: usize = 0;
            while w < fill_pay[k].when.len() {
                let stated = condition_value_is_stated(term_values, &fill_pay[k].when[w]);
                found = fault_if_unstated(found, k, stated);
                w += 1;
            }
        }
        k += 1;
    }
    found
}

fn fault_if_unstated(found: Option<Fault>, at: usize, stated: bool) -> Option<Fault> {
    if stated {
        found
    } else {
        or_first(
            found,
            Some(Fault::FillPay {
                at,
                rule: Rule::NotAStatedValue,
            }),
        )
    }
}

fn condition_value_is_stated(term_values: &[TermValuesWritten], condition: &TermIs) -> bool {
    match values_place(term_values, &condition.term) {
        Opt::Some { value } => holds_code(&term_values[value].values, &condition.is),
        Opt::None => true,
    }
}

/// The value the assignment numbered `number` gives the term at `slot` among these, counting the
/// assignments with the first term's values changing fastest.
fn assigned<'a>(
    term_values: &'a [TermValuesWritten],
    places: &[usize],
    number: usize,
    slot: usize,
) -> &'a Code {
    let mut rest = number;
    let mut t: usize = 0;
    while t < slot {
        rest /= term_values[places[t]].values.len();
        t += 1;
    }
    let values = &term_values[places[slot]].values;
    &values[rest % values.len()]
}

/// Whether a charge's conditions hold under the assignment numbered `number` of the values of the
/// terms at these places.
fn holds_under(
    when: &[TermIs],
    term_values: &[TermValuesWritten],
    places: &[usize],
    number: usize,
) -> bool {
    let mut all = true;
    let mut w: usize = 0;
    while w < when.len() {
        let mut slot: usize = 0;
        while slot < places.len() {
            all = both(all, assignment_matches(&when[w], term_values, places, number, slot));
            slot += 1;
        }
        w += 1;
    }
    all
}

fn assignment_matches(
    condition: &TermIs,
    term_values: &[TermValuesWritten],
    places: &[usize],
    number: usize,
    slot: usize,
) -> bool {
    if same_code(&term_values[places[slot]].term, &condition.term) {
        same_code(assigned(term_values, places, number, slot), &condition.is)
    } else {
        true
    }
}

/// Whether some charge of the group headed at `head` holds under the assignment numbered `number`.
fn assignment_held(
    fill_pay: &[FillPayWritten],
    term_values: &[TermValuesWritten],
    places: &[usize],
    head: usize,
    number: usize,
) -> bool {
    let mut held = false;
    let mut k: usize = head;
    while k < fill_pay.len() {
        if of_one_group(&fill_pay[k], &fill_pay[head]) {
            let here = holds_under(&fill_pay[k].when, term_values, places, number);
            held = either(held, here);
        }
        k += 1;
    }
    held
}

/// The fault of the group of charges headed at `head`, where every term its conditions name has
/// its values stated: a condition names a value not stated, or an assignment of the stated values
/// is held by no charge of the group. Two charges holding one assignment at once is refused already,
/// as a charge said twice.
fn group_fault(
    fill_pay: &[FillPayWritten],
    term_values: &[TermValuesWritten],
    head: usize,
) -> Option<Fault> {
    match group_terms(fill_pay, term_values, head) {
        Opt::None => None,
        Opt::Some { value: places } => match unstated_value(fill_pay, term_values, head) {
            Some(fault) => Some(fault),
            None => {
                let mut total: usize = 1;
                let mut t: usize = 0;
                while t < places.len() {
                    total *= term_values[places[t]].values.len();
                    t += 1;
                }
                let mut uncovered = false;
                let mut number: usize = 0;
                while number < total {
                    let held = assignment_held(fill_pay, term_values, &places, head, number);
                    uncovered = either(uncovered, !held);
                    number += 1;
                }
                if uncovered {
                    Some(Fault::FillPay {
                        at: head,
                        rule: Rule::Uncovered,
                    })
                } else {
                    None
                }
            }
        },
    }
}

/// The first statement of a term's values, or group of charges on fills, that breaks a rule: a
/// statement's own, then each group whose conditions name only terms with stated values. None
/// where the charges partition every assignment of the values stated for them.
pub fn first_term_values_fault(
    fill_pay: &[FillPayWritten],
    term_values: &[TermValuesWritten],
) -> Option<Fault> {
    let mut found: Option<Fault> = None;
    let mut v: usize = 0;
    while v < term_values.len() {
        found = or_first(found, term_values_own_fault(term_values, v));
        v += 1;
    }
    let mut head: usize = 0;
    while head < fill_pay.len() {
        if !group_seen(fill_pay, head) {
            found = or_first(found, group_fault(fill_pay, term_values, head));
        }
        head += 1;
    }
    found
}

/// Whether a precedence says that agreements of this registry stand over those of that registry
/// for this term.
fn precedence_states(term: &PrecedenceWritten, of: &Quantity, over: &[u8], under: &[u8]) -> bool {
    let of_term = names(&term.term, of.id().registry(), of.id().code());
    let of_over = same_bytes(term.over.bytes(), over);
    let of_under = same_bytes(term.under.bytes(), under);
    both(of_term, both(of_over, of_under))
}

/// Whether one of these precedences says that agreements of this registry stand over those of that
/// registry for this term. Outside `impl Terms`, as `terms_with_draws_unless` is.
fn stands_over_in(
    precedences: &[PrecedenceWritten],
    of: &Quantity,
    over: &[u8],
    under: &[u8],
) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < precedences.len() {
        let this = precedence_states(&precedences[i], of, over, under);
        found = either(found, this);
        i += 1;
    }
    found
}

/// The amounts an interest of a protocol starts with, by these folds: zero for each the
/// protocol's fold carries, and none where no fold of the protocol is stated. Outside `impl
/// Terms`, as `terms_with_draws_unless` is.
fn fold_start_in(folds: &[FoldWritten], protocol: &Protocol) -> Vec<Q> {
    match fold_place(folds, protocol) {
        Opt::Some { value } => zeros(capped_amounts(&folds[value]) + folds[value].state.len()),
        Opt::None => Vec::new(),
    }
}

/// The amounts each price an interest of a protocol fills at starts with: zero for each its
/// protocol's fold carries per price, and none where no fold of the protocol is stated. Outside
/// `impl Terms`, as `terms_with_draws_unless` is.
fn fold_start_at_price_in(folds: &[FoldWritten], protocol: &Protocol) -> Vec<Q> {
    match fold_place(folds, protocol) {
        Opt::Some { value } => zeros(folds[value].per_price.len()),
        Opt::None => Vec::new(),
    }
}

/// A fill of an interest of a protocol through the protocol's fold among these. Outside `impl
/// Terms`, as `terms_with_draws_unless` is.
fn fold_fill_in(
    folds: &[FoldWritten],
    protocol: &Protocol,
    pay: &Q,
    revenue: &Q,
    grid: &Q,
    state: &[Q],
    at_price: &[Q],
) -> Opt<Folded> {
    match fold_place(folds, protocol) {
        Opt::Some { value } => fold_through(&folds[value], pay, revenue, grid, state, at_price),
        Opt::None => unfolded(pay, state, at_price),
    }
}

impl Terms {
    /// No terms: under them, no step's effect or cost is fixed.
    pub fn none() -> Terms {
        Terms {
            protocols: Vec::new(),
            schedules: Vec::new(),
            pay: Vec::new(),
            fill_pay: Vec::new(),
            draws: Vec::new(),
            folds: Vec::new(),
            least_fills: Vec::new(),
            balance_precisions: Vec::new(),
            orders: Vec::new(),
            precedences: Vec::new(),
            payouts: Vec::new(),
            term_values: Vec::new(),
        }
    }

    /// These terms with the orders steps open, where the statements are a set over these terms'
    /// protocols (`first_order_fault`).
    pub fn with_orders(self, orders: Vec<OrderWritten>) -> Option<Terms> {
        let fault = first_order_fault(&self.protocols, &orders);
        terms_with_orders_unless(fault, self, orders)
    }

    /// The order a step of a protocol opens on a listing with these terms, as the step's named
    /// numbers state it by the step's order statement: its quantity and limit, each said once,
    /// with its protocol's least fill on the listing. Not shown where no order statement is of the
    /// step, the step does not say one of the two, or no least fill is shown for the listing.
    pub fn order(
        &self,
        protocol: &Protocol,
        step: &Step,
        fields: &[NamedNumber],
        listing: &[Param],
    ) -> Opt<Ordered> {
        let least = least_fill_on(&self.least_fills, protocol, listing);
        order_in(&self.orders, protocol, step, fields, least)
    }

    /// The quantity filled so far that the venue states of an order of a protocol, by the named
    /// numbers of its statement of where the order stands, where the terms name the number.
    pub fn filled(&self, protocol: &Protocol, fields: &[NamedNumber]) -> Opt<Q> {
        filled_in(&self.orders, protocol, fields)
    }

    /// These terms with whose statement of a term stands between two agreements, where the
    /// precedences are a set (`first_precedence_fault`).
    pub fn with_precedences(self, precedences: Vec<PrecedenceWritten>) -> Option<Terms> {
        let fault = first_precedence_fault(&precedences);
        terms_with_precedences_unless(fault, self, precedences)
    }

    /// These terms with the values the terms of charges' conditions can hold, where the statements
    /// are a set and the charges partition every assignment of them (`first_term_values_fault`).
    pub fn with_term_values(self, term_values: Vec<TermValuesWritten>) -> Option<Terms> {
        let fault = first_term_values_fault(&self.fill_pay, &term_values);
        terms_with_term_values_unless(fault, self, term_values)
    }

    /// The values the terms state a term of charges' conditions can hold, where they state them:
    /// where a fill's parameters leave the term unsaid, its charge is one an assignment of these
    /// holds, and the most of those bounds it.
    pub fn term_values(&self, term: &Code) -> Opt<Vec<Code>> {
        match values_place(&self.term_values, term) {
            Opt::Some { value } => Opt::Some {
                value: self.term_values[value].values.clone(),
            },
            Opt::None => Opt::None,
        }
    }

    /// Each parameter naming one of the values the terms state for a term, in the order stated:
    /// the parameters a fill's terms can hold for it, where its values are stated. The worst over
    /// a term left unsaid ranges over them, and a value an entry establishes is one of them.
    pub fn term_value_params(&self, term: &Code) -> Opt<Vec<Param>> {
        match values_place(&self.term_values, term) {
            Opt::Some { value } => Opt::Some {
                value: params_naming(term, &self.term_values[value].values),
            },
            Opt::None => Opt::None,
        }
    }

    /// Whether the terms say that, for this term, the statement of an agreement of the registry
    /// `over` stands over that of an agreement of the registry `under`.
    pub fn stands_over(&self, term: &Quantity, over: &[u8], under: &[u8]) -> bool {
        stands_over_in(&self.precedences, term, over, under)
    }

    /// These terms with what units held are paid at settlement, where the payout terms are a set
    /// over these terms' protocols (`first_payout_fault`).
    pub fn with_payouts(self, payouts: Vec<PayoutWritten>) -> Option<Terms> {
        let fault = first_payout_fault(&self.protocols, &payouts);
        terms_with_payouts_unless(fault, self, payouts)
    }

    /// The provision under which the venue's power fixes what a unit held from a fill of this
    /// protocol on this side is paid, where the terms state it.
    pub fn fixed_under(&self, protocol: &Protocol, side: Side) -> Opt<FixedUnder> {
        fixed_under_in(&self.payouts, protocol, side)
    }

    /// What a unit held from a fill of this protocol on this side is paid where its listing's
    /// payout is fixed at this value, in the fix's own unit, on a listing with these terms, where
    /// the terms state it and every number of the listing it reads is said.
    pub fn paid(&self, protocol: &Protocol, side: Side, fixed: &Q, listing: &[Param]) -> Opt<Q> {
        paid_in(&self.payouts, protocol, side, fixed, listing)
    }

    /// What a draw of a fill of this protocol, on this side, opening a position or closing one, is
    /// on, where the terms state the draw: the asset of the pool's buying power, and the projection
    /// of the keeper's attestation of it.
    pub fn drawn_on(&self, protocol: &Protocol, side: Side, opens: bool) -> Opt<DrawnOn> {
        let mut found: Opt<DrawnOn> = Opt::None;
        let mut i: usize = 0;
        while i < self.draws.len() {
            found = drawn_on_if(&self.draws[i], protocol, side, opens, found);
            i += 1;
        }
        found
    }

    /// The most the terms charge a fill of a protocol, of this quantity at this price, on a
    /// listing with these terms, in any liquidity role: the greatest of what `fill_charge` gives
    /// in each role a charge on the protocol's fills names, where it gives each; where none names
    /// the protocol, what a fill of any role is charged. A fill's role is the venue's, not the
    /// desk's, so the most a fill can be charged is the most over every role.
    pub fn most_fill_charge(
        &self,
        protocol: &Protocol,
        qty: &Q,
        price: &Q,
        listing: &[Param],
    ) -> Opt<Q> {
        let mut most: Opt<Q> = Opt::Some { value: Q::zero() };
        let mut named = false;
        let mut i: usize = 0;
        while i < self.fill_pay.len() {
            let of_it = names(
                &self.fill_pay[i].protocol,
                protocol.id().registry(),
                protocol.id().code(),
            );
            named = either(named, of_it);
            most = charged_most(self, &self.fill_pay[i], protocol, qty, price, listing, most);
            i += 1;
        }
        let is_covered = covered(&self.schedules, protocol, true);
        most_or_unnamed(most, named, is_covered)
    }

    /// Whether every charge on the fills of a protocol rounds only up, so that an order's charges are
    /// bounded by its least fills (`rounds_only_up`). A protocol with no charge on its fills charges
    /// none, which is bounded too.
    pub fn charges_round_up(&self, protocol: &Protocol) -> bool {
        let mut all = true;
        let mut i: usize = 0;
        while i < self.fill_pay.len() {
            all = rounds_up_if(&self.fill_pay[i], protocol, all);
            i += 1;
        }
        all
    }

    /// These terms with what fills draw on buying power, where the draws are a set over these
    /// terms' protocols (`first_draw_fault`).
    pub fn with_draws(self, draws: Vec<DrawWritten>) -> Option<Terms> {
        let fault = first_draw_fault(&self.protocols, &draws);
        terms_with_draws_unless(fault, self, draws)
    }

    /// These terms with what interests carry from one fill to the next, where the folds are a set
    /// over these terms' protocols (`first_fold_fault`).
    pub fn with_folds(self, folds: Vec<FoldWritten>) -> Option<Terms> {
        let fault = first_fold_fault(&self.protocols, &folds);
        terms_with_folds_unless(fault, self, folds)
    }

    /// These terms with the least quantity each protocol's interests fill in, where the least fills
    /// are a set over these terms' protocols (`first_least_fill_fault`).
    pub fn with_least_fills(self, least_fills: Vec<LeastFillWritten>) -> Option<Terms> {
        let fault = first_least_fill_fault(&self.protocols, &least_fills);
        terms_with_least_fills_unless(fault, self, least_fills)
    }

    /// These terms with the precision an account's balance is held to under each protocol's
    /// agreement, where the precisions are a set over these terms' protocols
    /// (`first_balance_precision_fault`).
    pub fn with_balance_precisions(
        self,
        balance_precisions: Vec<BalancePrecisionWritten>,
    ) -> Option<Terms> {
        let fault = first_balance_precision_fault(&self.protocols, &balance_precisions);
        terms_with_balance_precisions_unless(fault, self, balance_precisions)
    }

    /// The least quantity an interest of a protocol fills in on a listing with these terms, where
    /// the terms state it: every fill of the interest is a whole number of it. A protocol that
    /// states its quantum as a listing's term shows none where the listing does not state it once,
    /// as a positive number.
    pub fn least_fill(&self, protocol: &Protocol, listing: &[Param]) -> Opt<PosQ> {
        least_fill_on(&self.least_fills, protocol, listing)
    }

    /// The precision an account's balance in an asset is held to under the agreement a protocol
    /// is of, where the terms state it: after every fill of an interest of the protocol, the
    /// balance is a whole number of it. It is the grid a protocol's fold aligns a fill's debit to.
    pub fn balance_precision(&self, protocol: &Protocol, asset: &Asset) -> Opt<PosQ> {
        precision_in(&self.balance_precisions, protocol, asset)
    }

    /// The amounts an interest of a protocol starts with: zero for each its protocol's fold
    /// carries, and none where no fold of the protocol is stated.
    pub fn fold_start(&self, protocol: &Protocol) -> Vec<Q> {
        fold_start_in(&self.folds, protocol)
    }

    /// The amounts each price an interest of a protocol fills at starts with: zero for each its
    /// protocol's fold carries per price, and none where no fold of the protocol is stated.
    pub fn fold_start_at_price(&self, protocol: &Protocol) -> Vec<Q> {
        fold_start_at_price_in(&self.folds, protocol)
    }

    /// The cap a protocol's fold holds an interest's charges to, at a cumulative trade charge (the
    /// interest's trade charges summed, before any rounding), where the terms state a fold of the
    /// protocol with a cap: every interest's charges together are at most it.
    pub fn fold_cap(&self, protocol: &Protocol, cumulative: &Q) -> Opt<Q> {
        fold_cap_in(&self.folds, protocol, cumulative)
    }

    /// A fill of an interest of a protocol through the protocol's fold, from its trade charge (what
    /// `fill_charge` gives), its revenue (what it moves the balance by before any charge, negative
    /// for a buyer), the grid the account's balance is held to, the interest's amounts carried into
    /// it, and those its price carries into it: what the fill is charged and the amounts carried
    /// on, the interest's and its price's. Where no fold of the protocol is stated, its charge is
    /// its trade charge and it carries nothing. Unshown where the amounts carried in are not the
    /// fold's.
    pub fn fold_fill(
        &self,
        protocol: &Protocol,
        pay: &Q,
        revenue: &Q,
        grid: &Q,
        state: &[Q],
        at_price: &[Q],
    ) -> Opt<Folded> {
        fold_fill_in(&self.folds, protocol, pay, revenue, grid, state, at_price)
    }

    /// What a fill of an order of this protocol, on this side of its listing's book, opening a
    /// position or closing one, of this quantity at this price, takes from the buying power of the
    /// pool it is funded from, where the terms state it; negative where it frees buying power.
    pub fn draw(&self, protocol: &Protocol, side: Side, opens: bool, qty: &Q, price: &Q) -> Opt<Q> {
        let mut drawn: Opt<Q> = Opt::None;
        let mut i: usize = 0;
        while i < self.draws.len() {
            drawn = drawn_if(&self.draws[i], protocol, side, opens, qty, price, drawn);
            i += 1;
        }
        drawn
    }

    /// What the terms in hand charge a fill of an interest of a protocol, in its liquidity role,
    /// of this quantity at this price, on a listing with these terms (the parameters in force for
    /// it: Kalshi's series fee formula and multiplier, the event's where it overrides them): the
    /// charge on fills of that protocol and role in force for the listing, where the numbers of the
    /// listing it reads are said; nothing, where no charge of the protocol and role is stated and a
    /// schedule covers the protocol, since its charges are then the whole of what the origin
    /// charges; and no charge the terms fix otherwise, a listing no stated charge is in force for
    /// included. Before an interest's fold: its trade charge.
    pub fn fill_charge(
        &self,
        protocol: &Protocol,
        role: &Role,
        qty: &Q,
        price: &Q,
        listing: &[Param],
    ) -> Opt<Q> {
        let mut found = Found::NoCharge;
        let mut i: usize = 0;
        while i < self.fill_pay.len() {
            found = found_with(
                found,
                &self.fill_pay[i],
                protocol,
                role,
                qty,
                price,
                listing,
            );
            i += 1;
        }
        let is_covered = covered(&self.schedules, protocol, true);
        charge_of_found(found, is_covered)
    }

    /// What a step of a protocol asks of its origin, where the terms state the step.
    pub fn effect(&self, protocol: &Protocol, step: &Step) -> Opt<StepEffect> {
        step_in(&self.protocols, protocol, step)
    }

    /// Whether a state of a protocol is terminal, where the terms state the protocol and the
    /// state, named in the protocol's own registry.
    pub fn terminal(&self, protocol: &Protocol, state: &State) -> Opt<bool> {
        state_in(&self.protocols, protocol, state)
    }

    /// Whether the terms in hand fix that a step costs nothing: a schedule covers its protocol,
    /// and every pay term on its cause charges zero on the step's named numbers, where there are
    /// any. A term that reads a number the step does not say, or says two values of, fixes no
    /// charge.
    pub fn charges_nothing(
        &self,
        protocol: &Protocol,
        step: &Step,
        fields: &[NamedNumber],
        credentialed: bool,
    ) -> bool {
        let mut all_zero = true;
        let mut i: usize = 0;
        while i < self.pay.len() {
            all_zero = and_term(all_zero, &self.pay[i], protocol, step, fields);
            i += 1;
        }
        both(covered(&self.schedules, protocol, credentialed), all_zero)
    }
}
