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
//! number of it, and the precision an account's balance in an asset is held to under the agreement
//! the protocol is of, the balance a whole number of it after every fill. Kalshi fills in
//! hundredths of a contract and holds a direct member's dollars to $0.0001. With the charges, they
//! bound what a take can debit: its fills are whole numbers of the least fill, and each fill's
//! debit is aligned to the balance's precision.
//!
//! Where these differ from `Schema.lean`: a step holds only what the laws here read, its states
//! and what it asks. Its sender's role, its fields' specifications, its validity and what it
//! spawns come with the laws that read them.

use alloc::vec::Vec;

use crate::amount::{Inputs, ScalarExpr};
use crate::description::{Citation, Code};
use crate::history::{NamedNumber, Side};
use crate::name::{Asset, Protocol, Role, State, Step};
use crate::num::{PosQ, Q};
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
/// opens a position or closes one; the asset the pool's buying power is in; how much buying power
/// the fill takes, an expression over its quantity (input 0) and price (input 1), negative where
/// it frees buying power; and the passages that state it. Buying power, not cash: a venue that
/// holds margin against a short takes the margin, as PMUS takes $1.00 a contract from a sale of
/// YES not held, and gives the proceeds back.
pub struct DrawWritten {
    pub protocol: Code,
    pub side: Side,
    pub opens: bool,
    pub asset: Code,
    pub amount: ScalarExpr<usize>,
    pub passages: Vec<Citation>,
}

/// What an interest of a protocol carries from one of its fills to the next, as written: the
/// amounts it carries, by name, each zero before the interest's first fill; and for each fill, in
/// the order the origin takes them, the charge it makes and each amount's next value. Each is an
/// expression over the fill's trade charge (input 0, what the charge on fills in force for it
/// gives), its revenue (input 1, what the fill moves the account's balance by before any charge,
/// negative for a buyer), the grid the account's balance is held to (input 2), and the amounts
/// carried into it (inputs 3, 4, …, in order); and the passages that state it. A venue that rounds
/// an order's charges together charges a fill by what came before it in its order.
pub struct FoldWritten {
    pub protocol: Code,
    pub asset: Code,
    pub state: Vec<Code>,
    pub charge: ScalarExpr<usize>,
    pub next: Vec<ScalarExpr<usize>>,
    pub passages: Vec<Citation>,
}

/// A fill through its protocol's fold: what it is charged, and the amounts its interest carries
/// on to its next fill.
pub struct Folded {
    pub charge: Q,
    pub state: Vec<Q>,
}

/// A schedule as it is written: the protocols whose steps' pay terms it makes the whole of what
/// the origin charges for them, under one agreement, and the passages that make it so.
pub struct ScheduleWritten {
    pub protocols: Vec<Code>,
    pub passages: Vec<Citation>,
}

/// The least quantity an interest of a protocol fills in, as written: every fill of an interest
/// of the protocol is a whole number of it; and the passages that state it. Kalshi fills an order
/// in hundredths of a contract.
pub struct LeastFillWritten {
    pub protocol: Code,
    pub quantum: PosQ,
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
    /// The balance precision at this place.
    BalancePrecision { at: usize, rule: Rule },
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
fn times_covered(schedules: &[ScheduleWritten], protocol: &Code) -> usize {
    let mut count: usize = 0;
    let mut i: usize = 0;
    while i < schedules.len() {
        count += times_in(&schedules[i], protocol);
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
    let once = times_covered(schedules, code) == 1;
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
        | ParamValue::Agreement { agreement: _ } => false,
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
            | ParamValue::Agreement { agreement: _ } => Said::Disagree,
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
/// of the protocol came before it, whether its next values are one for each amount it carries,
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
    let per_amount = term.next.len() == term.state.len();
    let width = 3 + term.state.len();
    let charge_within = reads_within(&term.charge, width);
    let next_within = all_within(&term.next, width);
    let within = both(charge_within, next_within);
    let cited = !term.passages.is_empty();
    match fold_rule(stated, twice, per_amount, within, cited) {
        Some(rule) => Some(Fault::Fold { at, rule }),
        None => None,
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

/// The least fill of this protocol, where this one is of it; or what was found so far.
fn least_fill_if(term: &LeastFillWritten, protocol: &Protocol, so_far: Opt<PosQ>) -> Opt<PosQ> {
    let of_it = names(
        &term.protocol,
        protocol.id().registry(),
        protocol.id().code(),
    );
    if of_it {
        Opt::Some {
            value: term.quantum.clone(),
        }
    } else {
        so_far
    }
}

/// The least fill of a protocol among these, where one is stated.
fn least_fill_in(least_fills: &[LeastFillWritten], protocol: &Protocol) -> Opt<PosQ> {
    let mut found: Opt<PosQ> = Opt::None;
    let mut i: usize = 0;
    while i < least_fills.len() {
        found = least_fill_if(&least_fills[i], protocol, found);
        i += 1;
    }
    found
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

/// The values a fold reads for one fill: its trade charge, its revenue, the account's grid, and
/// the amounts carried into it.
fn fold_values(pay: &Q, revenue: &Q, grid: &Q, state: &[Q]) -> Vec<Q> {
    let mut values = and_value(
        and_value(and_value(Vec::new(), pay.clone()), revenue.clone()),
        grid.clone(),
    );
    let mut i: usize = 0;
    while i < state.len() {
        values = and_value(values, state[i].clone());
        i += 1;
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

/// A fill through a fold, where the amounts carried into it are the fold's.
fn fold_through(fold: &FoldWritten, pay: &Q, revenue: &Q, grid: &Q, state: &[Q]) -> Opt<Folded> {
    let its_amounts = state.len() == fold.state.len();
    if its_amounts {
        let read = Read {
            values: fold_values(pay, revenue, grid, state),
        };
        Opt::Some {
            value: Folded {
                charge: fold.charge.eval(&read),
                state: next_values(&fold.next, &read),
            },
        }
    } else {
        Opt::None
    }
}

/// A fill of a protocol no fold is stated for: its charge is its trade charge, and it carries
/// nothing, where nothing is carried into it.
fn unfolded(pay: &Q, state: &[Q]) -> Opt<Folded> {
    if state.is_empty() {
        Opt::Some {
            value: Folded {
                charge: pay.clone(),
                state: Vec::new(),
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
fn covered(schedules: &[ScheduleWritten], protocol: &Protocol) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < schedules.len() {
        let this = covers(&schedules[i], protocol);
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
        }),
    }
}

/// The amounts an interest of a protocol starts with, by these folds: zero for each the
/// protocol's fold carries, and none where no fold of the protocol is stated. Outside `impl
/// Terms`, as `terms_with_draws_unless` is.
fn fold_start_in(folds: &[FoldWritten], protocol: &Protocol) -> Vec<Q> {
    match fold_place(folds, protocol) {
        Opt::Some { value } => zeros(folds[value].state.len()),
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
) -> Opt<Folded> {
    match fold_place(folds, protocol) {
        Opt::Some { value } => fold_through(&folds[value], pay, revenue, grid, state),
        Opt::None => unfolded(pay, state),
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
        }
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

    /// The least quantity an interest of a protocol fills in, where the terms state it: every
    /// fill of the interest is a whole number of it.
    pub fn least_fill(&self, protocol: &Protocol) -> Opt<PosQ> {
        least_fill_in(&self.least_fills, protocol)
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

    /// A fill of an interest of a protocol through the protocol's fold, from its trade charge (what
    /// `fill_charge` gives), its revenue (what it moves the balance by before any charge, negative
    /// for a buyer), the grid the account's balance is held to, and the amounts carried into it:
    /// what the fill is charged and the amounts carried on. Where no fold of the protocol is
    /// stated, its charge is its trade charge and it carries nothing. Unshown where the amounts
    /// carried in are not the fold's.
    pub fn fold_fill(
        &self,
        protocol: &Protocol,
        pay: &Q,
        revenue: &Q,
        grid: &Q,
        state: &[Q],
    ) -> Opt<Folded> {
        fold_fill_in(&self.folds, protocol, pay, revenue, grid, state)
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
        let is_covered = covered(&self.schedules, protocol);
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
    ) -> bool {
        let mut all_zero = true;
        let mut i: usize = 0;
        while i < self.pay.len() {
            all_zero = and_term(all_zero, &self.pay[i], protocol, step, fields);
            i += 1;
        }
        both(covered(&self.schedules, protocol), all_zero)
    }
}
