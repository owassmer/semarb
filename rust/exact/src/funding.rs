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
//!
//! An order's debit is read from the venue's terms (`order_debit`): what one least fill draws on
//! the pool's buying power at the order's limit, as the venue states the draw of a fill that opens a
//! position on its side (a fill that closes one frees buying power, so the opening draw is the most
//! a fill on its side can take), and the most the terms charge a fill of it in any liquidity role,
//! the venue's and not the desk's to fix. At the limit is the worst: a buy filled at a better price
//! posts no more (`buy_fillAlignedDebit_mono_on_grid`); a sell's draw is one less the price, and
//! with a charge that rises no faster than the price falls it posts no more either, the same
//! argument, not yet stated in Lean.

use crate::amount::Rounding;
use crate::history::Side;
use crate::name::Protocol;
use crate::num::{Part, PosQ, Sign, Q};
use crate::opt::Opt;
use crate::schema::Param;
use crate::terms::{Ordered, Terms};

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

/// What one least fill posts: what its venue states it draws on the pool's buying power, and the
/// charge its terms put on it, rounded up to the account's balance grid. Lean's `fillAlignedDebit`,
/// the draw standing for the fill's quantity at its unit outlay.
pub fn least_fill_debit(drawn: &Q, charge: &Q, grid: &PosQ) -> Q {
    Rounding::Up.apply(grid, &drawn.add(charge))
}

/// The debit of an order from its draw and charge at one least fill, where both are shown.
fn debit_from(drawn: Opt<Q>, charge: Opt<Q>, ordered: &Ordered, grid: &PosQ) -> Opt<Q> {
    match drawn {
        Opt::None => Opt::None,
        Opt::Some { value: drawn } => match charge {
            Opt::None => Opt::None,
            Opt::Some { value: charge } => worst_debit(
                &ordered.quantity,
                &ordered.least,
                &least_fill_debit(&drawn, &charge, grid),
            ),
        },
    }
}

/// The most an order of a protocol, on a side of its listing's book, can take from the buying power
/// of its pool however it fills: its least fills times what one least fill posts at its limit, the
/// draw of a fill that opens a position on its side with the most the terms charge a fill in any
/// role on its listing (whose terms in force are `listing`), rounded up to the account's balance
/// grid. Lean's `worstPartitionDebit`. Shown where the terms state the draw, fix the charge in every
/// role, every charge on the protocol's fills rounds only up (which the bound needs, as Lean's
/// `partition_debit_sum_le` does: a charge rounded to the nearest cent can sum above it), and the
/// order is a whole number of least fills. The desk's program and admission both call it, so they
/// cannot price one order two ways.
pub fn order_debit(
    stated: &Terms,
    protocol: &Protocol,
    side: Side,
    ordered: &Ordered,
    listing: &[Param],
    grid: &PosQ,
) -> Opt<Q> {
    let least = ordered.least.to_q();
    let bounded = stated.charges_round_up(protocol);
    let drawn = stated.draw(protocol, side, true, &least, &ordered.limit);
    let charge = stated.most_fill_charge(protocol, &least, &ordered.limit, listing);
    if bounded {
        debit_from(drawn, charge, ordered, grid)
    } else {
        Opt::None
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

    fn held(text: &str) -> crate::text::Text {
        crate::text::Text::from_bytes(text.as_bytes())
    }

    fn code(registry: &str, code: &str) -> crate::description::Code {
        crate::description::Code {
            registry: held(registry),
            code: held(code),
        }
    }

    fn passage() -> crate::description::Citation {
        crate::description::Citation {
            source: code("source", "a venue's API"),
            version: crate::schema::Digest::from_bytes(&[3u8; 32]).expect("32 bytes are a digest"),
            span: crate::schema::ByteSpan::of(
                crate::num::Mag::from_u64(0),
                crate::num::Mag::from_u64(10),
            )
            .expect("a span"),
        }
    }

    /// A venue's order protocol whose create opens an order for its named `count` at its `price`,
    /// filling in hundredths of a contract; a fill that opens a position draws the price a contract
    /// on a buy and one less the price on a sell, from the balance its keeper attests; a taker's fill
    /// is charged Kalshi's standard fee, rounded up to a millionth, and a maker's nothing.
    fn order_terms(roles: &[&str], mode: Rounding) -> crate::terms::Terms {
        use crate::amount::ScalarExpr;
        use crate::history::Side;
        use crate::terms::{
            in_force, DrawWritten, FillPayWritten, LeastFill, LeastFillWritten, OrderWritten,
            ProtocolWritten, ScheduleWritten, StateWritten, StepEffect, StepWritten,
        };
        let input = |name: usize| ScalarExpr::Input { name };
        let value = |v: Q| ScalarExpr::Const { value: v };
        let times = |a: ScalarExpr<usize>, b: ScalarExpr<usize>| ScalarExpr::Mul {
            a: Box::new(a),
            b: Box::new(b),
        };
        let one_less_price = || ScalarExpr::Add {
            a: Box::new(value(Q::one())),
            b: Box::new(ScalarExpr::Neg {
                a: Box::new(input(1)),
            }),
        };
        let protocol = ProtocolWritten {
            protocol: code("protocol", "a venue order"),
            states: vec![StateWritten {
                code: held("resting"),
                terminal: false,
            }],
            steps: vec![StepWritten {
                step: code("a venue order", "create"),
                from: Vec::new(),
                to: vec![held("resting")],
                effect: StepEffect::Acts,
                passages: vec![passage()],
            }],
            passages: vec![passage()],
        };
        let charge = |role: &str| FillPayWritten {
            protocol: code("protocol", "a venue order"),
            role: code("role", role),
            asset: code("asset", "USD"),
            when: Vec::new(),
            reads: Vec::new(),
            amount: if role == "taker" {
                ScalarExpr::Round {
                    mode,
                    quantum: quantum(1_000_000),
                    a: Box::new(times(
                        times(value(ratio(7, 100)), input(0)),
                        times(input(1), one_less_price()),
                    )),
                }
            } else {
                value(Q::zero())
            },
            passages: vec![passage()],
        };
        let draw = |side: Side, amount: ScalarExpr<usize>| DrawWritten {
            protocol: code("protocol", "a venue order"),
            side,
            opens: true,
            asset: code("asset", "USD"),
            projection: code("quantity", "balance"),
            amount,
            passages: vec![passage()],
        };
        in_force(
            vec![protocol],
            vec![ScheduleWritten {
                access: crate::terms::ChargeScope::All,
                protocols: vec![code("protocol", "a venue order")],
                passages: vec![passage()],
            }],
            Vec::new(),
            roles.iter().map(|role| charge(role)).collect(),
        )
        .and_then(|terms| {
            terms.with_draws(vec![
                draw(Side::Buy, times(input(0), input(1))),
                draw(Side::Sell, times(input(0), one_less_price())),
            ])
        })
        .and_then(|terms| {
            terms.with_least_fills(vec![LeastFillWritten {
                protocol: code("protocol", "a venue order"),
                least: LeastFill::Quantum {
                    quantum: quantum(100),
                },
                passages: vec![passage()],
            }])
        })
        .and_then(|terms| {
            terms.with_orders(vec![OrderWritten {
                protocol: code("protocol", "a venue order"),
                step: code("a venue order", "create"),
                quantity: code("quantity", "count"),
                limit: code("quantity", "price"),
                filled: code("quantity", "filled"),
                passages: vec![passage()],
            }])
        })
        .expect("the terms are a set")
    }

    /// The order a create of `count` at `price` asks, as the terms read it from its named numbers.
    fn ordered(terms: &crate::terms::Terms, count: Q, price: Q) -> Opt<crate::terms::Ordered> {
        use crate::history::NamedNumber;
        use crate::name::{Quantity, Scoped, Step};
        let named = |name: &str, value: Q| NamedNumber {
            quantity: Quantity::of(Scoped::of(b"quantity", name.as_bytes())),
            value,
        };
        terms.order(
            &the_protocol(),
            &Step::of(Scoped::of(b"a venue order", b"create")),
            &[named("count", count), named("price", price)],
            &[],
        )
    }

    fn the_protocol() -> crate::name::Protocol {
        crate::name::Protocol::of(crate::name::Scoped::of(b"protocol", b"a venue order"))
    }

    /// An order's debit is read from the venue's terms: Lean's two values again, two contracts at
    /// $0.47 posting at most $0.98 and at $0.981 at most $1.98, now through the order's own
    /// statement, its side's opening draw and the most a fill of it is charged in any role; and a
    /// sale of YES at $0.53 the same $0.98, since it draws one less the price. The taker's charge is
    /// the most: were the maker's nothing taken, two at $0.47 would post $0.94.
    #[test]
    fn an_order_s_debit_is_read_from_its_venue_s_terms() {
        use super::order_debit;
        use crate::history::Side;
        let terms = order_terms(&["taker", "maker"], Rounding::Up);
        let grid = quantum(10_000);
        let debit = |side: Side, price: Q| match ordered(&terms, Q::from_u64(2), price) {
            Opt::Some { value } => order_debit(&terms, &the_protocol(), side, &value, &[], &grid),
            Opt::None => panic!("the create states its order"),
        };
        assert!(
            debit(Side::Buy, ratio(47, 100)) == some(ratio(98, 100)),
            "$0.98"
        );
        assert!(
            debit(Side::Buy, ratio(981, 1000)) == some(ratio(198, 100)),
            "$1.98"
        );
        assert!(
            debit(Side::Sell, ratio(53, 100)) == some(ratio(98, 100)),
            "$0.98"
        );
        // Charged in no role a charge names, a fill of a covered protocol is charged nothing.
        let unnamed = order_terms(&[], Rounding::Up);
        let free = match ordered(&unnamed, Q::from_u64(2), ratio(47, 100)) {
            Opt::Some { value } => {
                order_debit(&unnamed, &the_protocol(), Side::Buy, &value, &[], &grid)
            }
            Opt::None => panic!("the create states its order"),
        };
        assert!(free == some(ratio(94, 100)), "$0.94 with no charge");
    }

    /// An order shows no debit where its step states no order, the step leaves its limit unsaid, or
    /// its quantity is no whole number of least fills.
    #[test]
    fn an_order_the_terms_do_not_state_whole_shows_no_debit() {
        use super::order_debit;
        use crate::history::{NamedNumber, Side};
        use crate::name::{Quantity, Scoped, Step};
        let terms = order_terms(&["taker", "maker"], Rounding::Up);
        let grid = quantum(10_000);
        // A charge rounded to the nearest is not bounded by least fills: no debit is shown.
        let nearest = order_terms(&["taker", "maker"], Rounding::HalfEven);
        let half_even = match ordered(&nearest, Q::from_u64(2), ratio(47, 100)) {
            Opt::Some { value } => {
                order_debit(&nearest, &the_protocol(), Side::Buy, &value, &[], &grid)
            }
            Opt::None => panic!("the create states its order"),
        };
        assert!(
            half_even == Opt::None,
            "a half-even charge bounds nothing by least fills"
        );
        let count_only = [NamedNumber {
            quantity: Quantity::of(Scoped::of(b"quantity", b"count")),
            value: Q::from_u64(2),
        }];
        let create = Step::of(Scoped::of(b"a venue order", b"create"));
        assert!(terms.order(&the_protocol(), &create, &count_only, &[]) == Opt::None);
        let amend = Step::of(Scoped::of(b"a venue order", b"amend"));
        assert!(terms.order(&the_protocol(), &amend, &count_only, &[]) == Opt::None);
        let off_the_grid = match ordered(&terms, ratio(10_375, 1000), ratio(47, 100)) {
            Opt::Some { value } => {
                order_debit(&terms, &the_protocol(), Side::Buy, &value, &[], &grid)
            }
            Opt::None => panic!("the create states its order"),
        };
        assert!(off_the_grid == Opt::None);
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
