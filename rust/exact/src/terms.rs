//! The terms an act is judged under: what each step of an origin's protocol asks of the origin,
//! and what the origin charges for it.
//!
//! A protocol is the lifecycle of one kind of interest at an origin (an order, an RFQ, a
//! subscription), named by the origin and the interest's kind; or an origin's request and reply,
//! one per origin, for the requests that open no interest, whose one state, answered, is
//! terminal. A protocol is not a document: one origin may state one protocol's steps across many.
//! Each step says what it asks of its origin (`StepEffect`): information alone, which binds the
//! desk to nothing there and moves no cash there, whatever the origin keeps to answer it; or a
//! change of state.
//!
//! A pay term is `Schema.lean`'s `Conduct.pay` on a step's cause: the asset, and the amount as an
//! expression over the step's named numbers, by their quantity names. A **schedule** says that the
//! pay terms of the protocols it covers are the whole of what the origin charges for their steps,
//! with the passages that make it so: the schedule's own text, and where that does not say it is
//! exhaustive, the clause of the origin's agreement, or the regulation, that makes it the
//! statement of fees. So the cost of a step is fixed by closure: under a schedule, a step of a
//! covered protocol is charged exactly its pay terms, and a step no pay term is on is charged
//! nothing; a step of a protocol no schedule covers has no cost the terms fix, whatever terms are
//! on it, since nothing says they are all. A schedule covers the protocols of one agreement and
//! every account under it, at the revision in hand: an origin that serves under two agreements
//! names a protocol for each. That is the premise the closure rests on, and these terms do not
//! establish it: every credential a row admits acts under the agreement whose protocol the row
//! names, so two credentials on one route under different terms are a row named wrongly. And the
//! terms are the revision in hand when the view is made, so until terms arrive as records, a
//! replay of an earlier tape is judged under today's terms and not under the terms usable at its
//! own cut. The fold admits an act under the law of information only where the
//! terms in hand fix that it costs nothing.
//!
//! The terms are written as plain data, which anyone may put together (`ProtocolWritten`,
//! `ScheduleWritten`, `PayWritten`), and `in_force` makes them the terms in force where they are a
//! set: no protocol twice; in each, no state twice and no step twice, each step's states its
//! protocol's, and each step's code in its protocol's registry, since a step's code is a name only
//! within its protocol; each protocol a schedule covers one the terms state, and none covered by
//! two; each pay term of a step there is, its expression reading only its inputs; and every
//! protocol, step, schedule and pay term citing at least one passage, since a term that rests on
//! no passage is no term. Whether a passage is the one that governs the agreement and revision in
//! hand is the archive's provenance, which the citation's digest names. The view takes the terms
//! at construction, as it takes the descriptions, until terms arrive as records.
//!
//! Where these differ from `Schema.lean`: a step holds only what the laws here read, its states
//! and what it asks. Its sender's role, its fields' specifications, its validity and what it
//! spawns come with the laws that read them.

use alloc::vec::Vec;

use crate::amount::{Inputs, ScalarExpr};
use crate::description::{Citation, Code};
use crate::history::NamedNumber;
use crate::name::{Protocol, Step};
use crate::num::Q;
use crate::opt::Opt;
use crate::text::{same_bytes, Text};

/// What a step asks of its origin.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StepEffect {
    /// Information alone: it binds the desk to nothing at the origin and moves no cash there,
    /// whatever the origin keeps to answer it (an HTTP request by a safe method, RFC 9110
    /// section 9.2.1; a subscription's commands, whose subscription lasts as long as its stream).
    Informs,
    /// A change of state at the origin: an order placed or cancelled, a transfer.
    Acts,
}

/// One state of a protocol, by its code within the protocol, and whether it is terminal.
pub struct StateWritten {
    pub code: Text,
    pub terminal: bool,
}

/// One step of a protocol: its code, in its protocol's registry; the state it leaves, which an
/// opening step has none of; the state it reaches; what it asks of its origin; and the passages
/// that state it.
pub struct StepWritten {
    pub step: Code,
    pub from: Opt<Text>,
    pub to: Text,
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

fn protocols_are_distinct(protocols: &[ProtocolWritten]) -> bool {
    let mut twice = false;
    let mut i: usize = 0;
    while i < protocols.len() {
        let again = protocol_before(protocols, i, &protocols[i].protocol);
        twice = either(twice, again);
        i += 1;
    }
    !twice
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

fn states_are_distinct(states: &[StateWritten]) -> bool {
    let mut twice = false;
    let mut i: usize = 0;
    while i < states.len() {
        let again = state_before(states, i, states[i].code.bytes());
        twice = either(twice, again);
        i += 1;
    }
    !twice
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

fn steps_are_distinct(steps: &[StepWritten]) -> bool {
    let mut twice = false;
    let mut i: usize = 0;
    while i < steps.len() {
        let again = step_before(steps, i, &steps[i].step);
        twice = either(twice, again);
        i += 1;
    }
    !twice
}

/// The state a step leaves, where it leaves one, is a state of its protocol.
fn leaves_a_state(states: &[StateWritten], from: &Opt<Text>) -> bool {
    match from {
        Opt::None => true,
        Opt::Some { value } => is_state(states, value.bytes()),
    }
}

/// A step's states are its protocol's, and its code is in its protocol's registry.
fn step_is_of(protocol: &Code, states: &[StateWritten], step: &StepWritten) -> bool {
    let left = leaves_a_state(states, &step.from);
    let reached = is_state(states, step.to.bytes());
    let named = same_bytes(step.step.registry.bytes(), protocol.code.bytes());
    let cited = !step.passages.is_empty();
    both(both(left, reached), both(named, cited))
}

fn protocol_is_sound(written: &ProtocolWritten) -> bool {
    let distinct = both(
        states_are_distinct(&written.states),
        steps_are_distinct(&written.steps),
    );
    let mut all = both(distinct, !written.passages.is_empty());
    let mut i: usize = 0;
    while i < written.steps.len() {
        let of_it = step_is_of(&written.protocol, &written.states, &written.steps[i]);
        all = both(all, of_it);
        i += 1;
    }
    all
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

fn pay_is_sound(protocols: &[ProtocolWritten], pay: &PayWritten) -> bool {
    let of_a_step = step_is_there(protocols, &pay.protocol, &pay.step);
    let within = reads_within(&pay.amount, pay.inputs.len());
    both(both(of_a_step, within), !pay.passages.is_empty())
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

/// A protocol a schedule covers is one the terms state, and no schedule but this one, once, covers
/// it.
fn covered_once(protocols: &[ProtocolWritten], schedules: &[ScheduleWritten], code: &Code) -> bool {
    let stated = protocol_before(protocols, protocols.len(), code);
    let once = times_covered(schedules, code) == 1;
    both(stated, once)
}

fn schedule_is_sound(
    protocols: &[ProtocolWritten],
    schedules: &[ScheduleWritten],
    schedule: &ScheduleWritten,
) -> bool {
    let mut all = !schedule.passages.is_empty();
    let mut i: usize = 0;
    while i < schedule.protocols.len() {
        let this = covered_once(protocols, schedules, &schedule.protocols[i]);
        all = both(all, this);
        i += 1;
    }
    all
}

/// These protocols, schedules and pay terms as the terms in force, where they are a set.
pub fn in_force(
    protocols: Vec<ProtocolWritten>,
    schedules: Vec<ScheduleWritten>,
    pay: Vec<PayWritten>,
) -> Option<Terms> {
    let mut sound = protocols_are_distinct(&protocols);
    let mut i: usize = 0;
    while i < protocols.len() {
        let this = protocol_is_sound(&protocols[i]);
        sound = both(sound, this);
        i += 1;
    }
    let mut k: usize = 0;
    while k < schedules.len() {
        let this = schedule_is_sound(&protocols, &schedules, &schedules[k]);
        sound = both(sound, this);
        k += 1;
    }
    let mut j: usize = 0;
    while j < pay.len() {
        let this = pay_is_sound(&protocols, &pay[j]);
        sound = both(sound, this);
        j += 1;
    }
    if sound {
        Some(Terms {
            protocols,
            schedules,
            pay,
        })
    } else {
        None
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

/// The numbers a pay term reads, each the step's named number of that quantity.
struct Read {
    values: Vec<Q>,
}

impl Inputs<usize> for Read {
    fn value(&self, input: &usize) -> Q {
        self.values[*input].clone()
    }
}

/// This named number, where it is of the quantity, or what was found so far.
fn field_if(field: &NamedNumber, quantity: &Code, so_far: Option<Q>) -> Option<Q> {
    if names(
        quantity,
        field.quantity.id().registry(),
        field.quantity.id().code(),
    ) {
        Some(field.value.clone())
    } else {
        so_far
    }
}

/// The step's named number of a quantity, where the step says one.
fn field_of(fields: &[NamedNumber], quantity: &Code) -> Option<Q> {
    let mut found: Option<Q> = None;
    let mut i: usize = 0;
    while i < fields.len() {
        found = field_if(&fields[i], quantity, found);
        i += 1;
    }
    found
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

impl Terms {
    /// No terms: under them, no step's effect or cost is fixed.
    pub fn none() -> Terms {
        Terms {
            protocols: Vec::new(),
            schedules: Vec::new(),
            pay: Vec::new(),
        }
    }

    /// What a step of a protocol asks of its origin, where the terms state the step.
    pub fn effect(&self, protocol: &Protocol, step: &Step) -> Opt<StepEffect> {
        step_in(&self.protocols, protocol, step)
    }

    /// Whether the terms in hand fix that a step costs nothing: a schedule covers its protocol,
    /// and every pay term on its cause charges zero on the step's named numbers, where there are
    /// any. A term that reads a number the step does not say fixes no charge.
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
