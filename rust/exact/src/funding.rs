//! What an account can fund and what loss room an authorization bound leaves.
//!
//! The debit an order may cause is bounded by Lean's `KeeperPostingLaw`
//! (`lean/SemArb/World/Amount.lean`, section 6). A fill of `q` contracts at unit outlay `u` posts
//! `ceil_align(q * u + charge)`, the charge being the venue's fee on the fill as its terms round
//! it. Every partition of an order of `N` least fills into fills posts at most `N` times one least
//! fill's debit (`partition_debit_sum_le`).
//!
//! Under price improvement (`p' <= limit` for Buy, `p' >= limit` for Sell):
//! - Whenever `least_fill * price_tick` is a whole multiple of `fee_quantum` (`hgrid`), Lean's
//!   `buy_fillAlignedDebit_mono_on_grid` / `sell_fillAlignedDebit_anti_on_grid` proves the exact
//!   debit at `limit` bounds every price-improving fill.
//! - Whenever `hgrid` does NOT hold (e.g. PMUS `$0.001` tick with `$0.01` fee quantum), the
//!   universal grid-free Lipschitz bound `q * u(p') + ceil_Q(raw(p')) <= q * u(limit) + raw(limit) + Q`
//!   holds for all `0 <= rate <= 1`, covering every price-improving fill and every multi-fill
//!   partition without grid assumptions.
//!
//! The law enforces every Lean precondition positively: non-empty schedules, `Rounding::Up`,
//! `0 <= limit <= full_payout`, `full_payout > 0`, and non-negative reserves, debits, and losses.

use crate::amount::Rounding;
use crate::fees::{raw_quadratic_fee, FeeSchedule};
use crate::num::{Cmp, Part, PosQ, Sign, Q};
use crate::opt::Opt;
use crate::schema::Side;

/// Parameters of an order relevant to worst-case funding admission.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderSpec {
    pub side: Side,
    pub quantity: Q,
    pub limit: Q,
    pub least_fill: PosQ,
    pub price_tick: PosQ,
}

/// Whether an account can fund an act.
#[derive(Clone, PartialEq, Eq)]
pub enum Funded {
    /// The balance covers every reserve and the act's debit, with this left over.
    Admits { left: Q },
    /// It does not: the act's debit and the reserves exceed the balance by this much.
    Short { by: Q },
    /// The law shows nothing: the balance is not attested, or a reserve or the act's debit is
    /// unshown or invalid (negative).
    Unshown,
}

/// Whether a candidate's worst-case loss fits inside an authorized loss bound.
#[derive(Clone, PartialEq, Eq)]
pub enum LossRoom {
    /// The bound covers committed worst-case loss and the candidate's worst-case loss.
    Within { remaining: Q },
    /// The bound would be exceeded by `over`.
    Exceeded { over: Q },
    /// One of the inputs was negative; the bound cannot be established.
    Unshown,
}

fn both(left: bool, right: bool) -> bool {
    if left {
        right
    } else {
        false
    }
}

fn le_q(a: &Q, b: &Q) -> bool {
    match a.compare(b) {
        Cmp::Less | Cmp::Equal => true,
        Cmp::Greater => false,
    }
}

/// Whether a number stands on a whole number.
fn on_whole(part: Part) -> bool {
    match part {
        Part::Whole => true,
        Part::UnderHalf | Part::Half | Part::OverHalf => false,
    }
}

fn is_round_up(rounding: Rounding) -> bool {
    match rounding {
        Rounding::Up => true,
        Rounding::Down | Rounding::HalfUp | Rounding::HalfEven => false,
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
/// the order's quantity is a whole number of least fills and `least_fill_debit >= 0`.
pub fn worst_debit(qty: &Q, least_fill: &PosQ, least_fill_debit: &Q) -> Opt<Q> {
    if least_fill_debit.is_negative() {
        return Opt::None;
    }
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

/// Unit principal outlay of a binary contract whose full collateral is `full_payout > 0`:
/// `limit` on a buy and `full_payout - limit` on a sell. Returns `Opt::None` if `full_payout <= 0`
/// or `limit` lies outside `[0, full_payout]`.
pub fn binary_unit_outlay(side: Side, limit: &Q, full_payout: &Q) -> Opt<Q> {
    if !full_payout.is_positive() || limit.is_negative() || !le_q(limit, full_payout) {
        return Opt::None;
    }
    let outlay = match side {
        Side::Buy => limit.clone(),
        Side::Sell => full_payout.sub(limit),
    };
    Opt::Some { value: outlay }
}

/// Whether `least_fill * price_tick` is a whole multiple of `fee_quantum` (`hgrid` in Lean).
fn on_fee_grid(least_fill: &PosQ, price_tick: &PosQ, fee_quantum: &PosQ) -> bool {
    let step = least_fill.to_q().mul(&price_tick.to_q());
    let ratio = step.over(Sign::Pos, fee_quantum);
    on_whole(ratio.floored().part)
}

/// Grid-aware fee charge upper bound for a Lipschitz fee (`0 <= rate <= 1`):
/// uses exact `Rounding::Up` when `least_fill * price_tick` divides `quantum` (`hgrid` in Lean),
/// and the proved grid-free Lipschitz bound `raw + quantum` otherwise.
fn lipschitz_charge(raw: &Q, least_fill: &PosQ, price_tick: &PosQ, quantum: &PosQ) -> Q {
    if on_fee_grid(least_fill, price_tick, quantum) {
        Rounding::Up.apply(quantum, raw)
    } else {
        raw.add(&quantum.to_q())
    }
}

fn merge_debit(acc: Opt<Q>, next: Opt<Q>, first: bool) -> Opt<Q> {
    match next {
        Opt::None => Opt::None,
        Opt::Some { value } => {
            if first {
                Opt::Some { value }
            } else {
                match acc {
                    Opt::None => Opt::None,
                    Opt::Some { value: cur } => Opt::Some {
                        value: cur.max(&value),
                    },
                }
            }
        }
    }
}

/// Upper bound on one least fill's balance-aligned debit across all price-improving fills under
/// one `FeeSchedule`. Returns `Opt::None` whenever a Lean subadditivity or Lipschitz precondition
/// fails (non-`Rounding::Up`, negative rate, `rate > 1` on quadratic/sell-notional, invalid price).
fn schedule_atomic_debit(
    schedule: &FeeSchedule,
    order: &OrderSpec,
    unit_outlay: &Q,
    full_payout: &Q,
    grid: &PosQ,
) -> Opt<Q> {
    let least_q = order.least_fill.to_q();
    let drawn = least_q.mul(unit_outlay);
    match schedule {
        FeeSchedule::Zero => Opt::Some {
            value: Rounding::Up.apply(grid, &drawn),
        },
        FeeSchedule::PerContract {
            rate,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || !is_round_up(*rounding) {
                return Opt::None;
            }
            let charge = Rounding::Up.apply(quantum, &rate.mul(&least_q));
            Opt::Some {
                value: least_fill_debit(&drawn, &charge, grid),
            }
        }
        FeeSchedule::Notional {
            rate,
            rounding,
            quantum,
        } => {
            if rate.is_negative() || !is_round_up(*rounding) {
                return Opt::None;
            }
            let raw = rate.mul(&least_q).mul(&order.limit);
            let charge = match order.side {
                // Buy price improvement p' <= limit decreases both principal and notional fee.
                Side::Buy => Rounding::Up.apply(quantum, &raw),
                // Sell price improvement p' >= limit increases notional fee by rate*q*(p'-p);
                // Lipschitz requires rate <= 1.
                Side::Sell => {
                    if !le_q(rate, &Q::one()) {
                        return Opt::None;
                    }
                    lipschitz_charge(&raw, &order.least_fill, &order.price_tick, quantum)
                }
            };
            Opt::Some {
                value: least_fill_debit(&drawn, &charge, grid),
            }
        }
        FeeSchedule::Quadratic {
            rate,
            rounding,
            quantum,
        } => {
            if !is_round_up(*rounding) {
                return Opt::None;
            }
            match raw_quadratic_fee(rate, &least_q, &order.limit, full_payout) {
                Opt::None => Opt::None,
                Opt::Some { value: raw } => {
                    let charge =
                        lipschitz_charge(&raw, &order.least_fill, &order.price_tick, quantum);
                    Opt::Some {
                        value: least_fill_debit(&drawn, &charge, grid),
                    }
                }
            }
        }
    }
}

/// Worst-case total debit of a binary-contract order across all partitions into `least_fill`
/// increments, all price-improving fills, and all admissible fee roles, aligned up to the keeper's
/// balance `grid`. Returns `Opt::None` if `schedules` is empty or any precondition fails.
pub fn binary_order_debit(
    order: &OrderSpec,
    full_payout: &Q,
    schedules: &[FeeSchedule],
    grid: &PosQ,
) -> Opt<Q> {
    if schedules.is_empty() {
        return Opt::None;
    }
    let unit_outlay = match binary_unit_outlay(order.side, &order.limit, full_payout) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut worst_one = Opt::Some { value: Q::zero() };
    let mut i: usize = 0;
    while i < schedules.len() {
        let item = schedule_atomic_debit(&schedules[i], order, &unit_outlay, full_payout, grid);
        worst_one = merge_debit(worst_one, item, i == 0);
        i += 1;
    }
    match worst_one {
        Opt::None => Opt::None,
        Opt::Some { value } => worst_debit(&order.quantity, &order.least_fill, &value),
    }
}

/// The reserves summed so far, and whether each was shown and non-negative.
struct Summed {
    total: Q,
    shown: bool,
}

fn with_reserve(so_far: Summed, reserve: &Opt<Q>) -> Summed {
    match reserve {
        Opt::Some { value } => {
            if value.is_negative() {
                Summed {
                    total: so_far.total,
                    shown: false,
                }
            } else {
                Summed {
                    total: so_far.total.add(value),
                    shown: so_far.shown,
                }
            }
        }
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

/// The verdict where every reserve was shown and valid, and nothing shown where one was not.
fn when_shown(shown: bool, verdict: Funded) -> Funded {
    if shown {
        verdict
    } else {
        Funded::Unshown
    }
}

/// The funding law: the keeper's attested balance, where it is attested; the non-negative reserve
/// of every act whose outcome is unproven or whose order may still fill, each where it is shown;
/// and the non-negative most this act may debit, where that is shown.
pub fn funded(attested: &Opt<Q>, reserves: &[Opt<Q>], debit: &Opt<Q>) -> Funded {
    let all = summed(reserves);
    match attested {
        Opt::None => Funded::Unshown,
        Opt::Some { value: balance } => match debit {
            Opt::None => Funded::Unshown,
            Opt::Some { value: own } => {
                if own.is_negative() {
                    Funded::Unshown
                } else {
                    when_shown(all.shown, left_over(balance, &all.total.add(own)))
                }
            }
        },
    }
}

/// Checks whether `committed_worst_loss + candidate_worst_loss <= authorized_bound`.
/// Refuses (`LossRoom::Unshown`) if any input is negative.
pub fn check_loss_room(
    authorized_bound: &Q,
    committed_worst_loss: &Q,
    candidate_worst_loss: &Q,
) -> LossRoom {
    if authorized_bound.is_negative()
        || committed_worst_loss.is_negative()
        || candidate_worst_loss.is_negative()
    {
        return LossRoom::Unshown;
    }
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
    use crate::fees::{fill_fee, FeeSchedule};
    use crate::num::{Cmp, PosMag, PosQ, Sign, Q};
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
                rounding: Rounding::Up,
                quantum: quantum(1_000_000),
            },
        ];
        let grid = quantum(10_000);
        let buy = OrderSpec {
            side: Side::Buy,
            quantity: Q::from_u64(2),
            limit: ratio(47, 100),
            least_fill: quantum(100),
            price_tick: quantum(100),
        };
        let sell = OrderSpec {
            side: Side::Sell,
            quantity: Q::from_u64(2),
            limit: ratio(53, 100),
            least_fill: quantum(100),
            price_tick: quantum(100),
        };
        assert!(binary_order_debit(&buy, &Q::one(), &schedules, &grid) == some(ratio(98, 100)));
        assert!(binary_order_debit(&sell, &Q::one(), &schedules, &grid) == some(ratio(98, 100)));
    }

    /// Regression control for the PMUS price-improvement fee-ceiling jump:
    /// `rate = 0.0695`, `quantum = $0.01`, `tick = $0.001`, `least_fill = 1`:
    /// Buy at `limit = 0.826` filled at better price `p' = 0.825` posts `$0.85`, so the bound
    /// must be `>= $0.85` (and symmetrically for Sell at `limit = 0.174` filled at `p' = 0.175`).
    #[test]
    fn pmus_off_grid_price_improvement_never_under_reserves() {
        let pmus = FeeSchedule::Quadratic {
            rate: ratio(695, 10_000),
            rounding: Rounding::Up,
            quantum: quantum(100),
        };
        let grid = quantum(100);
        let buy = OrderSpec {
            side: Side::Buy,
            quantity: Q::one(),
            limit: ratio(826, 1000),
            least_fill: PosQ::one(),
            price_tick: quantum(1000),
        };
        let Opt::Some { value: bound_buy } =
            binary_order_debit(&buy, &Q::one(), core::slice::from_ref(&pmus), &grid)
        else {
            panic!("expected bound");
        };
        let Opt::Some { value: better_fee } =
            fill_fee(&pmus, &Q::one(), &ratio(825, 1000), &Q::one())
        else {
            panic!("expected fee");
        };
        let actual_better = fill_debit(&Q::one(), &ratio(825, 1000), &better_fee, &grid);
        assert!(actual_better == ratio(85, 100));
        assert!(bound_buy == ratio(85, 100));
        assert!(matches!(
            bound_buy.compare(&actual_better),
            Cmp::Greater | Cmp::Equal
        ));

        let sell = OrderSpec {
            side: Side::Sell,
            quantity: Q::one(),
            limit: ratio(174, 1000),
            least_fill: PosQ::one(),
            price_tick: quantum(1000),
        };
        let Opt::Some { value: bound_sell } =
            binary_order_debit(&sell, &Q::one(), core::slice::from_ref(&pmus), &grid)
        else {
            panic!("expected bound");
        };
        let Opt::Some {
            value: better_sell_fee,
        } = fill_fee(&pmus, &Q::one(), &ratio(175, 1000), &Q::one())
        else {
            panic!("expected fee");
        };
        let actual_sell = fill_debit(&Q::one(), &ratio(825, 1000), &better_sell_fee, &grid);
        assert!(bound_sell == ratio(85, 100));
        assert!(matches!(
            bound_sell.compare(&actual_sell),
            Cmp::Greater | Cmp::Equal
        ));
    }

    #[test]
    fn binary_order_debit_rejects_non_up_empty_and_out_of_range() {
        let grid = quantum(100);
        let base = OrderSpec {
            side: Side::Buy,
            quantity: Q::one(),
            limit: ratio(50, 100),
            least_fill: PosQ::one(),
            price_tick: quantum(100),
        };
        // Empty schedules -> Opt::None
        assert!(binary_order_debit(&base, &Q::one(), &[], &grid) == Opt::None);
        // HalfEven / Down rounding -> Opt::None
        let half_even = [FeeSchedule::Quadratic {
            rate: ratio(7, 100),
            rounding: Rounding::HalfEven,
            quantum: quantum(100),
        }];
        assert!(binary_order_debit(&base, &Q::one(), &half_even, &grid) == Opt::None);
        let down = [FeeSchedule::PerContract {
            rate: ratio(1, 100),
            rounding: Rounding::Down,
            quantum: quantum(100),
        }];
        assert!(binary_order_debit(&base, &Q::one(), &down, &grid) == Opt::None);
        // Out-of-range limit (< 0 or > full_payout) -> Opt::None
        let valid = [FeeSchedule::Zero];
        let neg_lim = OrderSpec {
            limit: ratio(1, 100).neg(),
            ..base.clone()
        };
        let over_lim = OrderSpec {
            limit: ratio(101, 100),
            ..base
        };
        assert!(binary_order_debit(&neg_lim, &Q::one(), &valid, &grid) == Opt::None);
        assert!(binary_order_debit(&over_lim, &Q::one(), &valid, &grid) == Opt::None);
    }

    #[test]
    fn a_quantity_off_the_grid_of_least_fills_shows_no_bound() {
        let least = quantum(100);
        assert!(least_fills(&ratio(1037, 100), &least) == some(Q::from_u64(1037)));
        assert!(least_fills(&ratio(10_375, 1000), &least) == Opt::None);
        assert!(least_fills(&Q::from_u64(1).neg(), &least) == Opt::None);
    }

    #[test]
    fn funded_and_loss_room_enforce_bounds_and_reject_negatives_and_unshown() {
        assert!(
            funded(
                &some(Q::from_u64(10)),
                &[some(Q::from_u64(3)), some(Q::from_u64(3))],
                &some(Q::from_u64(4)),
            ) == Funded::Admits { left: Q::zero() }
        );
        assert!(
            funded(
                &some(Q::from_u64(10)),
                &[some(Q::from_u64(3))],
                &some(Q::from_u64(8)),
            ) == Funded::Short { by: Q::from_u64(1) }
        );
        // Unshown balance, unshown reserve, unshown debit
        assert!(funded(&Opt::None, &[], &some(Q::from_u64(1))) == Funded::Unshown);
        assert!(
            funded(&some(Q::from_u64(10)), &[Opt::None], &some(Q::from_u64(1))) == Funded::Unshown
        );
        assert!(funded(&some(Q::from_u64(10)), &[], &Opt::None) == Funded::Unshown);
        // Negative reserve or negative own debit refused
        assert!(
            funded(
                &some(Q::from_u64(10)),
                &[some(Q::from_u64(1).neg())],
                &some(Q::from_u64(1)),
            ) == Funded::Unshown
        );
        assert!(
            funded(&some(Q::from_u64(10)), &[], &some(Q::from_u64(1).neg())) == Funded::Unshown
        );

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
        // Negative loss-room arguments refused
        assert!(
            check_loss_room(&Q::from_u64(50).neg(), &Q::zero(), &Q::zero()) == LossRoom::Unshown
        );
        assert!(
            check_loss_room(&Q::from_u64(50), &Q::from_u64(1).neg(), &Q::zero())
                == LossRoom::Unshown
        );
        assert!(
            check_loss_room(&Q::from_u64(50), &Q::zero(), &Q::from_u64(1).neg())
                == LossRoom::Unshown
        );
    }
}
