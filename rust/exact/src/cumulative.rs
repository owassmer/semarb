//! An order's cumulative quantity is the sum of its fills.
//!
//! A venue states where an interest stands (`VenueEntry::InterestState`) with the named numbers
//! it states of it, among them the quantity filled so far: FIX's CumQty, the catalog's quantity
//! `filled`. It states each fill of the interest apart (`VenueEntry::Fill`), filed under its trade
//! id, so the view holds each fill once. Once the stated state is terminal in the interest's
//! protocol, no fill follows it, and the quantity the venue states filled is the sum of the
//! interest's fills: a difference is a finding, stated with both numbers. While the state is not
//! terminal, fills may follow the statement, and the law shows nothing until each fill's instant
//! is said beside the statement's.

use crate::num::Q;
use crate::opt::Opt;

/// Positive MECE verdict comparing an interest's recorded fills against the venue's statement of
/// its cumulative filled quantity (zero pipeline-ignorance `Unshown` resting state).
#[derive(Clone, PartialEq, Eq)]
pub enum Cumulative {
    /// Terminal order whose venue-stated filled quantity equals the exact sum of its fills.
    Agrees { filled: Q, fills: usize },
    /// Terminal order whose venue-stated filled quantity disagrees with the sum of its fills.
    Differs { stated: Q, summed: Q, fills: usize },
    /// Genuine world state: order is still open (non-terminal), so additional fills may arrive.
    OrderOpen { summed: Q, fills: usize },
    /// Acquisition/protocol defect: terminal order omitted its venue-stated filled quantity.
    MissingStatedFilled { summed: Q, fills: usize },
}

/// A stated filled quantity against the sum of the fills.
fn compared(stated: &Q, total: Q, fills: usize) -> Cumulative {
    let agrees = stated.sub(&total).is_zero();
    if agrees {
        Cumulative::Agrees {
            filled: total,
            fills,
        }
    } else {
        Cumulative::Differs {
            stated: stated.clone(),
            summed: total,
            fills,
        }
    }
}

/// The law, for one statement of an interest's state: the filled quantity it states, where it
/// states one; whether its state is terminal in the interest's protocol; and the quantity of each
/// fill of the interest, each trade once.
pub fn cumulative(stated: &Opt<Q>, terminal: bool, fills: &[Q]) -> Cumulative {
    cumulative_from_total(stated, terminal, crate::conservation::sum_postings(fills), fills.len())
}

/// The identical comparison for a maintained set of distinct executions.
/// The caller supplies its cardinality and exact sum at the same receipt.
pub fn cumulative_from_total(
    stated: &Opt<Q>,
    terminal: bool,
    total: Q,
    count: usize,
) -> Cumulative {
    if !terminal {
        return Cumulative::OrderOpen {
            summed: total,
            fills: count,
        };
    }
    match stated {
        Opt::None => Cumulative::MissingStatedFilled {
            summed: total,
            fills: count,
        },
        Opt::Some { value } => compared(value, total, count),
    }
}

#[cfg(test)]
mod tests {
    use super::{cumulative, Cumulative};
    use crate::num::{PosMag, Sign, Q};
    use crate::opt::Opt;
    use alloc::vec;

    fn hundredths(n: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(100).expect("not zero"))
    }

    fn some(value: Q) -> Opt<Q> {
        Opt::Some { value }
    }

    /// Kalshi's order 01a23d7e, canceled with 10.37 of 11 filled: a terminal state whose filled
    /// quantity is its two fills' sum.
    #[test]
    fn a_terminal_order_s_filled_quantity_is_its_fills_sum() {
        let fills = vec![Q::from_u64(10), hundredths(37)];
        let got = cumulative(&some(hundredths(1037)), true, &fills);
        assert!(
            got == Cumulative::Agrees {
                filled: hundredths(1037),
                fills: 2
            },
            "10 and 0.37 fill the 10.37 stated"
        );
    }

    /// A fill the view does not hold: the venue states 10.37, the fills held sum to 10.
    #[test]
    fn a_missing_fill_is_a_difference_with_both_numbers() {
        let fills = vec![Q::from_u64(10)];
        let got = cumulative(&some(hundredths(1037)), true, &fills);
        assert!(
            got == Cumulative::Differs {
                stated: hundredths(1037),
                summed: Q::from_u64(10),
                fills: 1
            },
            "the difference states what the venue says and what the fills sum to"
        );
    }

    /// A resting order: genuine world state `OrderOpen` (fills may still arrive).
    #[test]
    fn a_state_not_terminal_reports_order_open() {
        let fills = vec![Q::from_u64(10)];
        let got = cumulative(&some(hundredths(1037)), false, &fills);
        assert!(
            got == Cumulative::OrderOpen {
                summed: Q::from_u64(10),
                fills: 1
            },
            "a resting order is an explicit OrderOpen world state"
        );
    }

    /// A terminal statement omitting filled quantity is an explicit missing-data defect.
    #[test]
    fn a_terminal_state_stating_no_filled_quantity_reports_missing_stated_filled() {
        let fills = vec![Q::from_u64(10)];
        let got = cumulative(&Opt::None, true, &fills);
        assert!(
            got == Cumulative::MissingStatedFilled {
                summed: Q::from_u64(10),
                fills: 1
            },
            "unsaid on terminal order is MissingStatedFilled, never zero or Unshown"
        );
    }

    /// An order canceled with nothing filled: zero stated, no fills.
    #[test]
    fn an_order_canceled_unfilled_agrees_with_no_fills() {
        let got = cumulative(&some(Q::zero()), true, &[]);
        assert!(
            got == Cumulative::Agrees {
                filled: Q::zero(),
                fills: 0
            },
            "nothing filled, no fills"
        );
    }
}
