//! What a kind of message is: a channel's telling, and a row's shape.
//!
//! A source's messages on a channel are described in two parts (evidence statement, section 3).
//! The channel's **telling** says how the source itself tells its kinds of message apart: by the
//! token at a path, and a table from tokens to what follows. A row's **shape** says what a
//! message of one kind is, whole: every part of the frame is in the shape, as a part the desk
//! reads (a binding), a part that tells the kind, or a part the row says the desk does not hold.
//!
//! These types are a description as `fit` reads it. What they cannot say is as much the point as
//! what they can:
//!
//! - **A telling leads to one row.** It is a table and not a list of conditions, so no two rows
//!   are of one frame and there is no frame of which it cannot be told.
//! - **A shape is of the whole message.** An object's shape lists its members, and a frame
//!   holding a key the shape lacks is not the message described. The one exception is the
//!   source's own: where its protocol says it may add keys and that a client does not read a key
//!   it does not know, the shape says so with the passage that states it
//!   (`Additional::Unread`), and such a key is then no part of the message.
//! - **A member is there, or its source may leave it out, or write null for it**, as the row
//!   says its source does (`Presence`). A list whose absence means it has no elements is its own
//!   kind of member (`Part::ListOrNone`), said of nothing but a list and only with the passage
//!   that states it, since it reads a part that is not there as a statement.
//! - **A binding is of one kind**, and says what token is of it.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::decimal::Exponents;
use crate::history::{FixBasis, Side};
use crate::name::{Kind, Named};
use crate::num::{Mag, PosQ, Q};
use crate::schema::Passage;
use crate::text::Text;
use crate::tree::Segment;

/// A token as a table names it: text by its bytes, a number by its value, a flag, or null.
pub enum Token {
    Text { bytes: Text },
    Number { value: Q },
    Flag { value: bool },
    Null,
}

/// How a channel's kinds of message are told apart.
pub enum Telling {
    /// Every frame that reaches here is of this row's kind.
    Row { row: usize },
    /// By the token at a path from the frame's root.
    ByToken {
        path: Vec<Segment>,
        kinds: Vec<Told>,
    },
}

/// One entry of a telling's table: a token, and what follows for a frame that has it.
pub struct Told {
    pub token: Token,
    pub telling: Telling,
}

/// How a source writes a member of an object.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Presence {
    /// The key, once, with the part.
    Always,
    /// The key once with the part, or no such key.
    MayBeLeftOut,
    /// The key once, with the part or with null.
    MayBeNull,
    /// Any of those.
    MayBeLeftOutOrNull,
}

/// What an object may hold beside the members its shape lists.
pub enum Additional {
    /// Nothing: a key the shape lacks is not of the message described.
    Absent,
    /// Keys its source's protocol lets it add, which by that protocol a client does not read.
    /// `by` is the passage of the source that states it.
    Unread { by: Passage },
}

/// What a kind of message is, at one node of its frame.
pub enum Shape {
    /// An object of these members, and of what else its source's protocol provides for.
    Object {
        members: Vec<Part>,
        additional: Additional,
    },
    /// An array, each element of one shape. What is bound within is bound once for each.
    List { list: usize, element: Box<Shape> },
    /// An array of exactly these, in order.
    Tuple { parts: Vec<Shape> },
    /// A token, read as a binding.
    Binding { binding: usize, kind: Binding },
    /// The token the channel's telling read.
    Telling,
    /// A part the row says the desk does not hold.
    NotHeld,
}

/// One member of an object's shape.
pub enum Part {
    /// A key, how its source writes it, and its shape.
    Of {
        key: Text,
        presence: Presence,
        shape: Shape,
    },
    /// A key holding a list, which its source leaves out where the list has no elements. `by` is
    /// the passage of the source that states it.
    ListOrNone {
        key: Text,
        list: usize,
        element: Shape,
        by: Passage,
    },
}

impl Part {
    pub fn key(&self) -> &Text {
        match self {
            Part::Of {
                key,
                presence: _,
                shape: _,
            } => key,
            Part::ListOrNone {
                key,
                list: _,
                element: _,
                by: _,
            } => key,
        }
    }
}

/// How a source writes a number or a key: as a number token, as text, or as either.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Written {
    Number,
    Text,
    Either,
}

/// The direction of an offset from universal time.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Direction {
    Universal,
    Ahead,
    Behind,
}

/// What a choice's table gives for a token.
#[derive(Clone, PartialEq, Eq)]
pub enum Symbol {
    Side { side: Side },
    Flag { value: bool },
    Basis { basis: FixBasis },
    Direction { direction: Direction },
    Count { value: Mag },
    Name { name: Named },
}

/// One entry of a choice's table.
pub struct Choice {
    pub token: Token,
    pub symbol: Symbol,
}

/// A kind of binding: what token is of it, and what it gives.
pub enum Binding {
    /// A writer's code for a thing: the name of this kind, in this registry, that the token's
    /// bytes are.
    Key {
        kind: Kind,
        registry: Text,
        written: Written,
    },
    /// A decimal numeral: its value times the scale.
    Number {
        written: Written,
        exponents: Exponents,
        scale: PosQ,
    },
    /// A decimal numeral whose value is a natural number.
    Count {
        written: Written,
        exponents: Exponents,
    },
    /// A text token's bytes, which no law reads.
    Text,
    /// A token in a closed table: the symbol the table gives for it.
    Choice { table: Vec<Choice> },
    /// A flag.
    Flag,
    /// A text token of 32 bytes.
    Digest,
}
