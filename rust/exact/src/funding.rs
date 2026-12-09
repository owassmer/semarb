//! What an account can fund: the keeper's attested balance, less what every act whose outcome is
//! unproven may still debit, less what this act may debit, however it fills.
//!
//! The debit an order may cause is bounded by Lean's `KeeperPostingLaw`
//! (`lean/SemArb/World/Amount.lean`, section 6). A fill of `q` contracts at unit outlay `u` posts
//! `ceil_align(q * u + charge)`, the charge being the venue's fee on the fill as its terms round
//! it. Every partition of an order of `N` least fills into fills posts at most `N` times one least
//! fill's debit (`partition_debit_sum_le`), and a buy filled at a better price posts no more than
//! at its limit (`buy_fillAlignedDebit_mono_on_grid`). So `N` times one least fill's debit at the
//! limit is a bound however the order fills: the act's reserve.
//!
//! The law admits an act only where the attested balance covers every reserve and the act's own.
//! It assumes nothing it is not given: a balance not attested, or a reserve or the act's debit not
//! shown, and it shows nothing.

use crate::amount::Rounding;
use crate::num::{Part, PosQ, Sign, Q};
use crate::opt::Opt;

/// Whether an account can fund an act.
#[derive(Clone, PartialEq, Eq)]
pub enum Funded {
    /// The balance covers every reserve and the act's debit, with this left over.
    Admits { left: Q },
    /// It does not: the act's debit and the reserves exceed the balance by this much.
    Short { by: Q },
    /// The law shows nothing: the balance is not attested, or a reserve or the act's debit is not
    /// shown.
    Unshown,
}

fn both(left: bool, right: bool) -> bool {
    if left {
        right
    } else {
        false
    }
}

/// Whether a number stands on a whole number.
fn on_whole(part: Part) -> bool {
    match part {
        Part::Whole => true,
        Part::UnderHalf | Part::Half | Part::OverHalf => false,
    }
}

/// The count, where it is whole and not negative.
fn whole_count(whole: bool, negative: bool, count: Q) -> Opt<Q> {
    if both(whole, !negative) {
        Opt::Some { value: count }
    } else {
        Opt::None
    }
}

/// How many least fills make a quantity, where it is a whole number of them and not negative.
pub fn least_fills(qty: &Q, least_fill: &PosQ) -> Opt<Q> {
    let count = qty.over(Sign::Pos, least_fill);
    let whole = on_whole(count.floored().part);
    let negative = count.is_negative();
    whole_count(whole, negative, count)
}

/// What one fill posts: its quantity at its unit outlay, and the charge its terms put on it,
/// rounded up to the account's balance grid. `KeeperPostingLaw.fillAlignedDebit`.
pub fn fill_debit(qty: &Q, outlay: &Q, charge: &Q, grid: &PosQ) -> Q {
    Rounding::Up.apply(grid, &qty.mul(outlay).add(charge))
}

/// The most an order may post however it fills: the number of its least fills times what one
/// least fill posts at the order's limit. `KeeperPostingLaw.worstPartitionDebit`. Shown only where
/// the order's quantity is a whole number of least fills.
pub fn worst_debit(qty: &Q, least_fill: &PosQ, least_fill_debit: &Q) -> Opt<Q> {
    match least_fills(qty, least_fill) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: value.mul(least_fill_debit),
        },
    }
}

/// The reserves summed so far, and whether each was shown.
struct Summed {
    total: Q,
    shown: bool,
}

fn with_reserve(so_far: Summed, reserve: &Opt<Q>) -> Summed {
    match reserve {
        Opt::Some { value } => Summed {
            total: so_far.total.add(value),
            shown: so_far.shown,
        },
        Opt::None => Summed {
            total: so_far.total,
            shown: false,
        },
    }
}

fn summed(reserves: &[Opt<Q>]) -> Summed {
    let mut so_far = Summed {
        total: Q::zero(),
        shown: true,
    };
    let mut i: usize = 0;
    while i < reserves.len() {
        so_far = with_reserve(so_far, &reserves[i]);
        i += 1;
    }
    so_far
}

/// What is left of a balance once it covers an amount: admitted where nothing is short.
fn left_over(balance: &Q, covered: &Q) -> Funded {
    let left = balance.sub(covered);
    let short = left.is_negative();
    if short {
        Funded::Short { by: left.neg() }
    } else {
        Funded::Admits { left }
    }
}

/// The verdict where every reserve was shown, and nothing shown where one was not.
fn when_shown(shown: bool, verdict: Funded) -> Funded {
    if shown {
        verdict
    } else {
        Funded::Unshown
    }
}

/// The law: the keeper's attested balance, where it is attested; the reserve of every act whose
/// outcome is unproven or whose order may still fill, each where it is shown; and the most this
/// act may debit, where that is shown.
pub fn funded(attested: &Opt<Q>, reserves: &[Opt<Q>], debit: &Opt<Q>) -> Funded {
    let all = summed(reserves);
    match attested {
        Opt::None => Funded::Unshown,
        Opt::Some { value: balance } => match debit {
            Opt::None => Funded::Unshown,
            Opt::Some { value: own } => {
                when_shown(all.shown, left_over(balance, &all.total.add(own)))
            }
        },
    }
}

#[cfg(test)]
mod tests {
    use super::{fill_debit, funded, least_fills, worst_debit, Funded};
    use crate::amount::Rounding;
    use crate::num::{PosMag, PosQ, Sign, Q};
    use crate::opt::Opt;

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("not zero"))
    }

    fn quantum(denom: u64) -> PosQ {
        PosQ::unit_fraction(PosMag::from_u64(denom).expect("not zero"))
    }

    fn some(value: Q) -> Opt<Q> {
        Opt::Some { value }
    }

    /// One least fill's debit under Kalshi's quadratic fee: 0.07 * q * p * (1 - p), rounded up
    /// to a millionth of a dollar, then the fill rounded up to the ten-thousandth the balance
    /// keeps.
    fn kalshi_least_fill(price: &Q) -> Q {
        let least = ratio(1, 100);
        let raw = ratio(7, 100)
            .mul(&least)
            .mul(price)
            .mul(&Q::one().sub(price));
        let charge = Rounding::Up.apply(&quantum(1_000_000), &raw);
        fill_debit(&least, price, &charge, &quantum(10_000))
    }

    /// Lean's `kalshi_balance_aligned_posting_exact`: two contracts bought at $0.47 in 200 fills
    /// of 0.01 post at most exactly $0.98, and at $0.981 exactly $1.98. The Rust realization gives
    /// the Lean values.
    #[test]
    fn the_worst_partition_is_lean_s_value() {
        let least = quantum(100);
        let at_47 = worst_debit(&Q::from_u64(2), &least, &kalshi_least_fill(&ratio(47, 100)));
        assert!(at_47 == some(ratio(98, 100)), "$0.98, as Lean proves");
        let at_981 = worst_debit(
            &Q::from_u64(2),
            &least,
            &kalshi_least_fill(&ratio(981, 1000)),
        );
        assert!(at_981 == some(ratio(198, 100)), "$1.98, as Lean proves");
    }

    /// A quantity that is no whole number of least fills shows no bound.
    #[test]
    fn a_quantity_off_the_grid_of_least_fills_shows_no_bound() {
        let least = quantum(100);
        assert!(least_fills(&ratio(1037, 100), &least) == some(Q::from_u64(1037)));
        assert!(least_fills(&ratio(10_375, 1000), &least) == Opt::None);
        assert!(least_fills(&Q::from_u64(1).neg(), &least) == Opt::None);
    }

    /// The balance covers the reserves and the act's debit, with what is left.
    #[test]
    fn an_act_the_balance_covers_with_every_reserve_is_admitted() {
        let got = funded(
            &some(Q::from_u64(10)),
            &[some(Q::from_u64(3))],
            &some(Q::from_u64(4)),
        );
        assert!(
            got == Funded::Admits {
                left: Q::from_u64(3)
            },
            "10 - 3 - 4 = 3 left"
        );
    }

    /// An act the balance does not cover beside the reserves is short, by how much.
    #[test]
    fn an_act_the_reserves_leave_no_room_for_is_short() {
        let got = funded(
            &some(Q::from_u64(10)),
            &[some(Q::from_u64(3))],
            &some(Q::from_u64(8)),
        );
        assert!(
            got == Funded::Short { by: Q::from_u64(1) },
            "10 - 3 - 8 is 1 short"
        );
    }

    /// An unattested balance, an unshown reserve or an unshown debit admits nothing.
    #[test]
    fn what_is_not_shown_admits_nothing() {
        let ten = some(Q::from_u64(10));
        let one = some(Q::from_u64(1));
        assert!(
            funded(&Opt::None, &[], &one) == Funded::Unshown,
            "no balance attested"
        );
        assert!(
            funded(&ten, &[Opt::None], &one) == Funded::Unshown,
            "a reserve not shown"
        );
        assert!(
            funded(&ten, &[], &Opt::None) == Funded::Unshown,
            "the act's debit not shown"
        );
    }
}
