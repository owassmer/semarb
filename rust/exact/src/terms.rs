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
//! Where these differ from `Schema.lean`: a step holds only what the laws here read, its states
//! and what it asks. Its sender's role, its fields' specifications, its validity and what it
//! spawns come with the laws that read them.

use alloc::vec::Vec;

use crate::amount::{Inputs, ScalarExpr};
use crate::description::{Citation, Code};
use crate::history::{NamedNumber, Side};
use crate::name::{Protocol, Role, State, Step};
use crate::num::Q;
use crate::opt::Opt;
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

/// A charge on each fill of an interest of a protocol in one liquidity role, as it is written:
/// the protocol, the role (a taker's fill or a maker's), the asset it is paid in, its amount as an
/// expression over the fill's quantity (input 0) and its price (input 1), and the passages that
/// state it. A venue that charges by the fill charges each fill by its own numbers and role, which
/// no step of the desk's says: a taker's fill happens inside the step that crossed, at prices that
/// step does not state, and a maker's is the origin's own move.
pub struct FillPayWritten {
    pub protocol: Code,
    pub role: Code,
    pub asset: Code,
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

/// A schedule as it is written: the protocols whose steps' pay terms it makes the whole of what
/// the origin charges for them, under one agreement, and the passages that make it so.
pub struct ScheduleWritten {
    pub protocols: Vec<Code>,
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

/// Whether a charge on fills before this place is of this protocol and role.
fn fill_pay_before(
    fill_pay: &[FillPayWritten],
    before: usize,
    protocol: &Code,
    role: &Code,
) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = both(
            same_code(&fill_pay[j].protocol, protocol),
            same_code(&fill_pay[j].role, role),
        );
        found = either(found, same);
        j += 1;
    }
    found
}

/// The fault of the charge on fills at `at`, where it breaks a rule: its protocol is none the terms
/// state; a charge on the same protocol's fills in the same role came before it; its amount reads
/// past the fill's two numbers; or it cites no passage.
fn fill_pay_fault(
    protocols: &[ProtocolWritten],
    fill_pay: &[FillPayWritten],
    at: usize,
) -> Option<Fault> {
    let term = &fill_pay[at];
    let stated = protocol_before(protocols, protocols.len(), &term.protocol);
    let twice = fill_pay_before(fill_pay, at, &term.protocol, &term.role);
    let within = reads_within(&term.amount, 2);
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

/// What a charge on fills charges a fill of this quantity at this price.
fn fill_pay_amount(term: &FillPayWritten, qty: &Q, price: &Q) -> Q {
    let values = and_value(and_value(Vec::new(), qty.clone()), price.clone());
    term.amount.eval(&Read { values })
}

/// Values with one more after them. Written out, since `vec!` with elements reaches Aeneas through
/// `MaybeUninit`, a type the model has no definition of.
fn and_value(so_far: Vec<Q>, value: Q) -> Vec<Q> {
    let mut out = so_far;
    out.push(value);
    out
}

/// The charge on a fill of this term, where the term is of the fill's protocol and role, or the
/// charge found so far.
fn charged_if(
    term: &FillPayWritten,
    protocol: &Protocol,
    role: &Role,
    qty: &Q,
    price: &Q,
    so_far: Opt<Q>,
) -> Opt<Q> {
    if is_fill_pay_of(term, protocol, role) {
        Opt::Some {
            value: fill_pay_amount(term, qty, price),
        }
    } else {
        so_far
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
        }),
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
        }
    }

    /// These terms with what fills draw on buying power, where the draws are a set over these
    /// terms' protocols (`first_draw_fault`).
    pub fn with_draws(self, draws: Vec<DrawWritten>) -> Option<Terms> {
        let fault = first_draw_fault(&self.protocols, &draws);
        terms_with_draws_unless(fault, self, draws)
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
    /// of this quantity at this price: the charge on fills of that protocol and role, where one
    /// is stated; nothing, where none is and a schedule covers the protocol, since its charges
    /// are then the whole of what the origin charges; and no charge the terms fix otherwise.
    pub fn fill_charge(&self, protocol: &Protocol, role: &Role, qty: &Q, price: &Q) -> Opt<Q> {
        let mut charged: Opt<Q> = Opt::None;
        let mut i: usize = 0;
        while i < self.fill_pay.len() {
            charged = charged_if(&self.fill_pay[i], protocol, role, qty, price, charged);
            i += 1;
        }
        let is_covered = covered(&self.schedules, protocol);
        charge_or_nothing(charged, is_covered)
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
