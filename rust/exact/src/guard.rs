//! Guards.
//!
//! A guard is a source's own condition on a message: which kind of message this is, or whether
//! a part of it is one a row's output reads. It is data in a row, and this module says what it
//! is at a node of a frame's tree. It is the evidence statement's section 3.2.
//!
//! A guard is built from:
//!
//! - `Always`;
//! - an **equality**: the path gives a token of the same kind as the guard's and equal to it,
//!   text by its bytes, a number by its value (the frame's numeral read under the exponents the
//!   row states for it), a flag, or null;
//! - `Present`: the path gives a node;
//! - `Absent`: the path gives nothing;
//! - `And` and `Or` of two guards.
//!
//! A guard has **three values**. Where a path it reads meets a part the codec refused, or a
//! segment of the wrong kind for the node it meets, or a number token that is no numeral, the
//! guard is neither true nor false of the message: it is **undecided**, because what would
//! decide it could not be read. `And` and `Or` are Kleene's: false and anything is false, true or
//! anything is true, and otherwise an undecided side leaves the whole undecided.
//!
//! The wrong system this excludes reads what it could not read as false. A row whose guard is
//! `type = "settled"` would then pass over a settlement whose `type` the codec refused, and the
//! frame would be dropped as one no row is for. Here it is undecided, which is a job.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::decimal::{read, Decimal, Exponents};
use crate::num::Q;
use crate::text::Text;
use crate::tree::{Node, Reading, Segment};

/// A source's condition on a message, as a row states it.
pub enum Guard {
    Always,
    /// The path gives a text token of these bytes.
    Text {
        path: Vec<Segment>,
        bytes: Text,
    },
    /// The path gives a number token of this value, read under these exponents.
    Number {
        path: Vec<Segment>,
        value: Q,
        exponents: Exponents,
    },
    /// The path gives this flag.
    Flag {
        path: Vec<Segment>,
        value: bool,
    },
    /// The path gives null.
    Null {
        path: Vec<Segment>,
    },
    /// The path gives a node.
    Present {
        path: Vec<Segment>,
    },
    /// The path gives nothing.
    Absent {
        path: Vec<Segment>,
    },
    And {
        left: Box<Guard>,
        right: Box<Guard>,
    },
    Or {
        left: Box<Guard>,
        right: Box<Guard>,
    },
}

/// What a guard is of a message.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    True,
    False,
    /// What would decide it could not be read.
    Undecided,
}

impl Verdict {
    fn of(holds: bool) -> Verdict {
        if holds {
            Verdict::True
        } else {
            Verdict::False
        }
    }

    /// Kleene's conjunction.
    pub fn and(self, other: Verdict) -> Verdict {
        match (self, other) {
            (Verdict::False, Verdict::True)
            | (Verdict::False, Verdict::False)
            | (Verdict::False, Verdict::Undecided)
            | (Verdict::True, Verdict::False)
            | (Verdict::Undecided, Verdict::False) => Verdict::False,
            (Verdict::True, Verdict::True) => Verdict::True,
            (Verdict::True, Verdict::Undecided)
            | (Verdict::Undecided, Verdict::True)
            | (Verdict::Undecided, Verdict::Undecided) => Verdict::Undecided,
        }
    }

    /// Kleene's disjunction.
    pub fn or(self, other: Verdict) -> Verdict {
        match (self, other) {
            (Verdict::True, Verdict::True)
            | (Verdict::True, Verdict::False)
            | (Verdict::True, Verdict::Undecided)
            | (Verdict::False, Verdict::True)
            | (Verdict::Undecided, Verdict::True) => Verdict::True,
            (Verdict::False, Verdict::False) => Verdict::False,
            (Verdict::False, Verdict::Undecided)
            | (Verdict::Undecided, Verdict::False)
            | (Verdict::Undecided, Verdict::Undecided) => Verdict::Undecided,
        }
    }
}

/// Whether a reading is a text token of these bytes.
fn is_text(reading: Reading<'_>, bytes: &[u8]) -> Verdict {
    match reading {
        Reading::Node { node } => match node {
            Node::Text { bytes: held } => Verdict::of(held.is(bytes)),
            Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null
            | Node::Object { members: _ }
            | Node::Array { items: _ }
            | Node::Refused { reason: _ } => Verdict::False,
        },
        Reading::Absent => Verdict::False,
        Reading::Refused | Reading::Misplaced => Verdict::Undecided,
    }
}

/// Whether a numeral's bytes are this value: undecided where they are no numeral.
fn numeral_is(bytes: &[u8], value: &Q, exponents: Exponents) -> Verdict {
    match read(bytes, exponents) {
        Decimal::Value { value: held } => Verdict::of(held == *value),
        Decimal::Malformed { at: _ } | Decimal::Beyond => Verdict::Undecided,
    }
}

/// Whether a reading is a number token of this value.
fn is_number(reading: Reading<'_>, value: &Q, exponents: Exponents) -> Verdict {
    match reading {
        Reading::Node { node } => match node {
            Node::Number { bytes } => numeral_is(bytes.bytes(), value, exponents),
            Node::Text { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null
            | Node::Object { members: _ }
            | Node::Array { items: _ }
            | Node::Refused { reason: _ } => Verdict::False,
        },
        Reading::Absent => Verdict::False,
        Reading::Refused | Reading::Misplaced => Verdict::Undecided,
    }
}

/// Whether a reading is this flag.
fn is_flag(reading: Reading<'_>, value: bool) -> Verdict {
    match reading {
        Reading::Node { node } => match node {
            Node::Flag { value: held } => Verdict::of(*held == value),
            Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Null
            | Node::Object { members: _ }
            | Node::Array { items: _ }
            | Node::Refused { reason: _ } => Verdict::False,
        },
        Reading::Absent => Verdict::False,
        Reading::Refused | Reading::Misplaced => Verdict::Undecided,
    }
}

/// Whether a reading is null.
fn is_null(reading: Reading<'_>) -> Verdict {
    match reading {
        Reading::Node { node } => match node {
            Node::Null => Verdict::True,
            Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Object { members: _ }
            | Node::Array { items: _ }
            | Node::Refused { reason: _ } => Verdict::False,
        },
        Reading::Absent => Verdict::False,
        Reading::Refused | Reading::Misplaced => Verdict::Undecided,
    }
}

/// Whether a reading is a node.
fn is_present(reading: Reading<'_>) -> Verdict {
    match reading {
        Reading::Node { node: _ } => Verdict::True,
        Reading::Absent => Verdict::False,
        Reading::Refused | Reading::Misplaced => Verdict::Undecided,
    }
}

/// Whether a reading is nothing.
fn is_absent(reading: Reading<'_>) -> Verdict {
    match reading {
        Reading::Node { node: _ } => Verdict::False,
        Reading::Absent => Verdict::True,
        Reading::Refused | Reading::Misplaced => Verdict::Undecided,
    }
}

impl Guard {
    /// What the guard is at a node of a frame's tree. Both sides of an `And` and of an `Or` are
    /// read, so the verdict does not turn on which was written first.
    pub fn at(&self, node: &Node) -> Verdict {
        match self {
            Guard::Always => Verdict::True,
            Guard::Text { path, bytes } => is_text(node.read(path), bytes.bytes()),
            Guard::Number {
                path,
                value,
                exponents,
            } => is_number(node.read(path), value, *exponents),
            Guard::Flag { path, value } => is_flag(node.read(path), *value),
            Guard::Null { path } => is_null(node.read(path)),
            Guard::Present { path } => is_present(node.read(path)),
            Guard::Absent { path } => is_absent(node.read(path)),
            Guard::And { left, right } => left.at(node).and(right.at(node)),
            Guard::Or { left, right } => left.at(node).or(right.at(node)),
        }
    }
}
