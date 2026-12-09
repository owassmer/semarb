//! The scan's core: the plan a group admits under each structure a venue states, sized within its
//! room, on whole least fills, with the controls that must find nothing.

use exact::num::{PosQ, Q};
use proposer::{
    propose, q_from_u64, q_ratio_u64, solve_tier1_bracket, stated_worlds, verify_tier1_bracket,
    BookLevel, Budget, InstrumentBook, Stated,
};

fn qu(numer: u64, denom: u64) -> Q {
    q_ratio_u64(numer, denom).expect("a ratio")
}

fn neg(numer: u64, denom: u64) -> Q {
    qu(numer, denom).neg()
}

/// A listing with bids only, each level `(price in cents, contracts)`, at one cent's fee a contract.
fn bids(levels: &[(u64, u64)]) -> InstrumentBook {
    InstrumentBook::new(
        Vec::new(),
        levels
            .iter()
            .map(|&(cents, qty)| {
                BookLevel::new(qu(cents, 100), q_from_u64(qty), qu(1, 100)).expect("a level")
            })
            .collect(),
    )
}

/// A listing with asks only, each level `(price in cents, contracts)`, at one cent's fee a contract.
fn asks(levels: &[(u64, u64)]) -> InstrumentBook {
    InstrumentBook::new(
        levels
            .iter()
            .map(|&(cents, qty)| {
                BookLevel::new(qu(cents, 100), q_from_u64(qty), qu(1, 100)).expect("a level")
            })
            .collect(),
        Vec::new(),
    )
}

fn ones(n: usize) -> Vec<Q> {
    vec![Q::one(); n]
}

fn whole_fills(n: usize) -> Vec<PosQ> {
    vec![PosQ::one(); n]
}

/// An event whose markets cannot both settle YES, bid 0.40, 0.38 and 0.32 for ten each: selling YES
/// on every one (buying every NO) receives 1.07 a set after fees and pays out at most 1, so the plan
/// sells ten of each, a floor of 0.70, and loses at most 30 - 10.70 where review or void settles each
/// apart.
#[test]
fn an_event_whose_bids_sum_past_one_is_sold_whole() {
    let books = vec![bids(&[(40, 10)]), bids(&[(38, 10)]), bids(&[(32, 10)])];
    let plan = propose(
        &books,
        Stated::AtMostOne,
        &ones(3),
        &whole_fills(3),
        &q_from_u64(100),
    )
    .expect("the program runs")
    .expect("a plan");
    assert!(plan.weights == vec![neg(10, 1), neg(10, 1), neg(10, 1)]);
    assert!(plan.execution_cost == neg(107, 10));
    assert!(plan.floor == qu(7, 10));
    assert!(plan.worst_any == neg(193, 10));
    assert!(plan.bracket.dual.budget_multiplier.is_zero());
}

/// With five dollars of room, a set (one of each) can lose 1.93, so the program sells 500/193 of
/// each and the grid takes two: a floor of 0.14, and at most 3.86 lost anywhere.
#[test]
fn the_room_sizes_the_plan() {
    let books = vec![bids(&[(40, 10)]), bids(&[(38, 10)]), bids(&[(32, 10)])];
    let plan = propose(
        &books,
        Stated::AtMostOne,
        &ones(3),
        &whole_fills(3),
        &q_from_u64(5),
    )
    .expect("the program runs")
    .expect("a plan");
    assert!(plan.bracket.primal.weights == vec![neg(500, 193), neg(500, 193), neg(500, 193)]);
    assert!(plan.bracket.primal.lower_bound == qu(35, 193));
    assert!(plan.bracket.dual.upper_bound == qu(35, 193));
    assert!(plan.bracket.dual.budget_multiplier.is_positive());
    assert!(plan.weights == vec![neg(2, 1), neg(2, 1), neg(2, 1)]);
    assert!(plan.floor == qu(14, 100));
    assert!(plan.worst_any == neg(386, 100));
}

/// Room for less than one whole set is no plan.
#[test]
fn a_room_too_small_for_a_whole_set_is_no_plan() {
    let books = vec![bids(&[(40, 10)]), bids(&[(38, 10)]), bids(&[(32, 10)])];
    let plan = propose(
        &books,
        Stated::AtMostOne,
        &ones(3),
        &whole_fills(3),
        &q_from_u64(1),
    )
    .expect("the program runs");
    assert!(plan.is_none());
}

/// The control: bids that sum below one after fees leave nothing.
#[test]
fn bids_summing_below_one_are_no_plan() {
    let books = vec![bids(&[(30, 10)]), bids(&[(30, 10)]), bids(&[(30, 10)])];
    let plan = propose(
        &books,
        Stated::AtMostOne,
        &ones(3),
        &whole_fills(3),
        &q_from_u64(100),
    )
    .expect("the program runs");
    assert!(plan.is_none());
}

/// Buying every YES of an event pays one only where exactly one settles YES. Where the venue states
/// only that at most one does, the world where none does pays nothing, so asks summing to 0.78 are
/// no plan; where it states exactly one, they are a floor of 0.22 a set.
#[test]
fn buying_every_yes_is_a_plan_only_where_exactly_one_settles_yes() {
    let books = vec![asks(&[(20, 10)]), asks(&[(25, 10)]), asks(&[(30, 10)])];
    let at_most_one = propose(
        &books,
        Stated::AtMostOne,
        &ones(3),
        &whole_fills(3),
        &q_from_u64(100),
    )
    .expect("the program runs");
    assert!(at_most_one.is_none());
    let exactly_one = propose(
        &books,
        Stated::ExactlyOne,
        &ones(3),
        &whole_fills(3),
        &q_from_u64(100),
    )
    .expect("the program runs")
    .expect("a plan");
    assert!(exactly_one.weights == vec![q_from_u64(10), q_from_u64(10), q_from_u64(10)]);
    assert!(exactly_one.floor == qu(22, 10));
    assert!(exactly_one.worst_any == neg(78, 10));
}

/// A ladder: "at most 25" settles YES wherever "at most 15" does. Its ask at 0.03 under the
/// narrower one's bid at 0.10 (no fee here) buys the wider and sells the narrower, five each: a
/// floor of 0.35 in every world the ladder allows.
#[test]
fn a_ladder_priced_out_of_order_is_bought_wide_and_sold_narrow() {
    let wide = InstrumentBook::new(
        vec![BookLevel::new(qu(3, 100), q_from_u64(5), Q::zero()).expect("a level")],
        Vec::new(),
    );
    let narrow = InstrumentBook::new(
        Vec::new(),
        vec![BookLevel::new(qu(10, 100), q_from_u64(5), Q::zero()).expect("a level")],
    );
    let plan = propose(
        &[wide, narrow],
        Stated::Nested,
        &ones(2),
        &whole_fills(2),
        &q_from_u64(100),
    )
    .expect("the program runs")
    .expect("a plan");
    assert!(plan.weights == vec![q_from_u64(5), neg(5, 1)]);
    assert!(plan.floor == qu(35, 100));
    assert!(plan.worst_any == neg(465, 100));
}

/// The worlds each statement allows, for three listings paying one.
#[test]
fn each_statement_allows_its_worlds() {
    let one = Q::one;
    let zero = Q::zero;
    assert!(
        stated_worlds(Stated::AtMostOne, &ones(3))
            == vec![
                vec![zero(), zero(), zero()],
                vec![one(), zero(), zero()],
                vec![zero(), one(), zero()],
                vec![zero(), zero(), one()],
            ]
    );
    assert!(
        stated_worlds(Stated::ExactlyOne, &ones(3))
            == vec![
                vec![one(), zero(), zero()],
                vec![zero(), one(), zero()],
                vec![zero(), zero(), one()],
            ]
    );
    assert!(
        stated_worlds(Stated::Nested, &ones(3))
            == vec![
                vec![zero(), zero(), zero()],
                vec![one(), zero(), zero()],
                vec![one(), one(), zero()],
                vec![one(), one(), one()],
            ]
    );
}

/// The verifier refuses a bracket whose fills can lose more than the budget it is checked against,
/// and a budget multiplier where no budget was given.
#[test]
fn a_bracket_past_its_budget_is_refused() {
    let books = vec![bids(&[(40, 10)]), bids(&[(38, 10)]), bids(&[(32, 10)])];
    let worlds = stated_worlds(Stated::AtMostOne, &ones(3));
    let budget = Budget {
        loss: q_from_u64(5),
        payout_caps: ones(3),
    };
    let bracket = solve_tier1_bracket(&books, &worlds, &[], Some(&budget)).expect("a bracket");
    assert!(verify_tier1_bracket(&books, &worlds, &[], Some(&budget), &bracket).is_ok());
    let smaller = Budget {
        loss: q_from_u64(1),
        payout_caps: ones(3),
    };
    assert!(verify_tier1_bracket(&books, &worlds, &[], Some(&smaller), &bracket).is_err());
    assert!(verify_tier1_bracket(&books, &worlds, &[], None, &bracket).is_err());
}
