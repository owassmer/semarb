//! What an account can fund and what loss room an authorization bound leaves.
//!
//! The debit an order may cause is bounded by Lean's `KeeperPostingLaw`
//! (`lean/SemArb/World/Amount.lean`, section 6). A fill of `q` contracts at unit outlay `u` posts
//! `ceil_align(q * u + charge)`, the charge being the venue's fee on the fill as its terms round
//! it. Every partition of an order of `N` least fills into fills posts at most `N` times one least
//! fill's debit (`partition_debit_sum_le`), and a buy filled at a better price posts no more than
//! at its limit (`buy_fillAlignedDebit_mono_on_grid`). So `N` times one least fill's debit at the
//! limit is a bound however the order fills: the act's reserve.
//!
//! The law admits an act only where the attested balance covers every reserve and the act's own,
//! and where committed worst-case loss plus the candidate's worst-case loss stays within the
//! operator's authorized loss bound.

use crate::amount::Rounding;
use crate::fees::{worst_fill_fee, FeeSchedule};
use crate::num::{Part, PosQ, Sign, Q};
use crate::opt::Opt;
use crate::schema::Side;

/// Parameters of an order relevant to worst-case funding admission.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderSpec {
    pub side: Side,
    pub quantity: Q,
    pub limit: Q,
    pub least_fill: PosQ,
}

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

/// Whether a candidate's worst-case loss fits inside an authorized loss bound.
#[derive(Clone, PartialEq, Eq)]
pub enum LossRoom {
    /// The bound covers committed worst-case loss and the candidate's worst-case loss.
    Within { remaining: Q },
    /// The bound would be exceeded by `over`.
    Exceeded { over: Q },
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

/// What one least fill posts: its principal draw and its fee charge, rounded up to the account's
/// balance grid.
pub fn least_fill_debit(drawn: &Q, charge: &Q, grid: &PosQ) -> Q {
    Rounding::Up.apply(grid, &drawn.add(charge))
}

/// Unit principal outlay of a binary contract whose full collateral is `full_payout` (e.g. $1):
/// `limit` on a buy and `full_payout - limit` on a sell.
pub fn binary_unit_outlay(side: Side, limit: &Q, full_payout: &Q) -> Q {
    match side {
        Side::Buy => limit.clone(),
        Side::Sell => full_payout.sub(limit),
    }
}

/// Worst-case total debit of a binary-contract order across all partitions into `least_fill`
/// increments and all admissible fee roles, aligned up to the keeper's balance `grid`.
pub fn binary_order_debit(
    order: &OrderSpec,
    full_payout: &Q,
    schedules: &[FeeSchedule],
    grid: &PosQ,
) -> Opt<Q> {
    let least_q = order.least_fill.to_q();
    let unit_outlay = binary_unit_outlay(order.side, &order.limit, full_payout);
    let drawn = least_q.mul(&unit_outlay);
    let charge = worst_fill_fee(schedules, &least_q, &order.limit);
    let one_debit = least_fill_debit(&drawn, &charge, grid);
    worst_debit(&order.quantity, &order.least_fill, &one_debit)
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

/// The funding law: the keeper's attested balance, where it is attested; the reserve of every act
/// whose outcome is unproven or whose order may still fill, each where it is shown; and the most
/// this act may debit, where that is shown.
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

/// Checks whether `committed_worst_loss + candidate_worst_loss <= authorized_bound`.
pub fn check_loss_room(
    authorized_bound: &Q,
    committed_worst_loss: &Q,
    candidate_worst_loss: &Q,
) -> LossRoom {
    let total = committed_worst_loss.add(candidate_worst_loss);
    let remaining = authorized_bound.sub(&total);
    if remaining.is_negative() {
        LossRoom::Exceeded {
            over: remaining.neg(),
        }
    } else {
        LossRoom::Within { remaining }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        binary_order_debit, check_loss_room, fill_debit, funded, least_fills, worst_debit, Funded,
        LossRoom, OrderSpec,
    };
    use crate::amount::Rounding;
    use crate::fees::FeeSchedule;
    use crate::num::{PosMag, PosQ, Sign, Q};
    use crate::opt::Opt;
    use crate::schema::Side;

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("not zero"))
    }

    fn quantum(denom: u64) -> PosQ {
        PosQ::unit_fraction(PosMag::from_u64(denom).expect("not zero"))
    }

    fn some(value: Q) -> Opt<Q> {
        Opt::Some { value }
    }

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
    /// of 0.01 post at most exactly $0.98, and at $0.981 exactly $1.98.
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

    #[test]
    fn binary_order_debit_matches_buy_and_sell_symmetry() {
        let schedules = [
            FeeSchedule::Zero,
            FeeSchedule::Quadratic {
                rate: ratio(7, 100),
                quantum: quantum(1_000_000),
            },
        ];
        let grid = quantum(10_000);
        let buy = OrderSpec {
            side: Side::Buy,
            quantity: Q::from_u64(2),
            limit: ratio(47, 100),
            least_fill: quantum(100),
        };
        let sell = OrderSpec {
            side: Side::Sell,
            quantity: Q::from_u64(2),
            limit: ratio(53, 100),
            least_fill: quantum(100),
        };
        assert!(binary_order_debit(&buy, &Q::one(), &schedules, &grid) == some(ratio(98, 100)));
        assert!(binary_order_debit(&sell, &Q::one(), &schedules, &grid) == some(ratio(98, 100)));
    }

    #[test]
    fn a_quantity_off_the_grid_of_least_fills_shows_no_bound() {
        let least = quantum(100);
        assert!(least_fills(&ratio(1037, 100), &least) == some(Q::from_u64(1037)));
        assert!(least_fills(&ratio(10_375, 1000), &least) == Opt::None);
        assert!(least_fills(&Q::from_u64(1).neg(), &least) == Opt::None);
    }

    #[test]
    fn funded_and_loss_room_enforce_bounds_without_defaults() {
        assert!(
            funded(
                &some(Q::from_u64(10)),
                &[some(Q::from_u64(3))],
                &some(Q::from_u64(4)),
            ) == Funded::Admits {
                left: Q::from_u64(3)
            }
        );
        assert!(
            funded(
                &some(Q::from_u64(10)),
                &[some(Q::from_u64(3))],
                &some(Q::from_u64(8)),
            ) == Funded::Short { by: Q::from_u64(1) }
        );
        assert!(funded(&Opt::None, &[], &some(Q::from_u64(1))) == Funded::Unshown);
        assert!(
            check_loss_room(&Q::from_u64(50), &Q::from_u64(30), &Q::from_u64(20))
                == LossRoom::Within {
                    remaining: Q::zero()
                }
        );
        assert!(
            check_loss_room(&Q::from_u64(50), &Q::from_u64(30), &Q::from_u64(21))
                == LossRoom::Exceeded {
                    over: Q::from_u64(1)
                }
        );
    }
}
