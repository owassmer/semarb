//! Canonical effects of a comparison between two already bound operands. The domain is the
//! three exact ordering cells, not a list of market types or a list of English phrases.

use crate::clause::{Amount, Order};
use crate::source_text::PassageText;

/// The ordering of the first bound operand relative to the second.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cell {
    Less,
    Equal,
    Greater,
}

impl Cell {
    const ALL: [Self; 3] = [Self::Less, Self::Equal, Self::Greater];

    fn index(self) -> usize {
        match self {
            Self::Less => 0,
            Self::Equal => 1,
            Self::Greater => 2,
        }
    }

    pub fn phrase(self) -> &'static str {
        match self {
            Self::Less => "the first value is below the second",
            Self::Equal => "the first and second values are equal",
            Self::Greater => "the first value is above the second",
        }
    }
}

/// One complete effect on the three cells. Its entries are coupled; the reader does not turn
/// them into three independent Bernoulli judgments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Effect([bool; 3]);

impl Effect {
    pub fn holds_on(self, cell: Cell) -> bool {
        self.0[cell.index()]
    }

    /// Compile the effect into exact switches. Values are selected inside the exact kernel;
    /// here only the order of the switches and their continuations are constructed.
    pub fn select(self, first: Amount, second: Amount, holds: Amount, fails: Amount) -> Amount {
        let select = |cell| {
            if self.holds_on(cell) {
                holds.clone()
            } else {
                fails.clone()
            }
        };
        let equal_or_greater = Order::AtMost.select(
            first.clone(),
            second.clone(),
            select(Cell::Equal),
            select(Cell::Greater),
        );
        Order::Less.select(first, second, select(Cell::Less), equal_or_greater)
    }

    pub fn key(self) -> String {
        let bits = self
            .0
            .iter()
            .enumerate()
            .fold(0u8, |bits, (at, &holds)| bits | (u8::from(holds) << at));
        format!("effect_{bits}")
    }

    /// The full extension of the predicate, stated explicitly for each ordering cell.
    pub fn description(self) -> String {
        Cell::ALL
            .map(|cell| {
                let effect = if self.holds_on(cell) {
                    "the condition holds"
                } else {
                    "the condition is false"
                };
                format!("When {}, {effect}.", cell.phrase())
            })
            .join(" ")
    }
}

/// A consequence already established at a specific cell, with the source that gives it.
pub struct Established {
    pub cell: Cell,
    pub holds: bool,
    pub by: PassageText,
}

/// All compatible effects derived from the established cells. With one effect left, there is
/// nothing to ask. Conflicting evidence is returned as such, not as an unknown option.
pub enum Effects {
    Determined(Effect),
    Alternatives(Vec<Effect>),
}

#[derive(Debug)]
pub struct Conflict {
    pub cell: Cell,
    pub first: usize,
    pub second: usize,
}

pub fn effects(facts: &[Established]) -> Result<Effects, Conflict> {
    let mut fixed: [Option<(usize, bool)>; 3] = [None; 3];
    for (second, fact) in facts.iter().enumerate() {
        let at = &mut fixed[fact.cell.index()];
        match *at {
            Some((first, holds)) if holds != fact.holds => {
                return Err(Conflict {
                    cell: fact.cell,
                    first,
                    second,
                });
            }
            Some(_) => {}
            None => *at = Some((second, fact.holds)),
        }
    }
    let compatible = (0u8..(1 << Cell::ALL.len()))
        .map(|bits| Effect(Cell::ALL.map(|cell| bits & (1 << cell.index()) != 0)))
        .filter(|effect| {
            Cell::ALL.iter().all(|&cell| match fixed[cell.index()] {
                Some((_, holds)) => effect.holds_on(cell) == holds,
                None => true,
            })
        })
        .collect::<Vec<_>>();
    match compatible.as_slice() {
        [effect] => Ok(Effects::Determined(*effect)),
        _ => Ok(Effects::Alternatives(compatible)),
    }
}
