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

/// What an interest's fills say of the venue's statement of its filled quantity.
#[derive(Clone, PartialEq, Eq)]
pub enum Cumulative {
    /// The quantity the venue states filled is the sum of the interest's fills.
    Agrees { filled: Q, fills: usize },
    /// It is not: the venue states `stated`, and the interest's fills sum to `summed`.
    Differs { stated: Q, summed: Q, fills: usize },
    /// The law shows nothing: the state is not terminal, or it states no filled quantity.
    Unshown,
}

/// The sum of quantities.
fn summed(quantities: &[Q]) -> Q {
    let mut total = Q::zero();
    let mut i: usize = 0;
    while i < quantities.len() {
        total = total.add(&quantities[i]);
        i += 1;
    }
    total
}

/// The verdict where the state is terminal, and nothing shown where it is not.
fn when_terminal(terminal: bool, verdict: Cumulative) -> Cumulative {
    if terminal {
        verdict
    } else {
        Cumulative::Unshown
    }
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
    let total = summed(fills);
    let count = fills.len();
    match stated {
        Opt::None => Cumulative::Unshown,
        Opt::Some { value } => when_terminal(terminal, compared(value, total, count)),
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

    /// A resting order: fills may follow the statement, so nothing is shown.
    #[test]
    fn a_state_not_terminal_shows_nothing() {
        let fills = vec![Q::from_u64(10)];
        let got = cumulative(&some(hundredths(1037)), false, &fills);
        assert!(
            got == Cumulative::Unshown,
            "a resting order's fills may follow"
        );
    }

    /// A statement that says no filled quantity: nothing to compare.
    #[test]
    fn a_state_stating_no_filled_quantity_shows_nothing() {
        let fills = vec![Q::from_u64(10)];
        let got = cumulative(&Opt::None, true, &fills);
        assert!(got == Cumulative::Unshown, "unsaid is not zero");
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
