//! Real recorded partial execution + balance, counterfactual common horizon.
//! Neither the event probability nor the pairing is a historical funding claim.
use super::{amount, object, JsonParser};
use exact::num::Q;
use proposer::growth::identification::Horizon;
use proposer::q_ratio_u64;
use proposer::qmath::{q_gt, q_lt};

fn q(a: u64, b: u64) -> Q {
    q_ratio_u64(a, b).unwrap()
}

fn partial() -> Horizon {
    let balance = JsonParser::new(include_str!(
        "../../../../tests/fixtures/exchange_truth/kalshi_balance.json"
    ))
    .parse_val();
    let order = JsonParser::new(include_str!(
        "../../../../tests/fixtures/exchange_truth/kalshi_order_canceled_partial.json"
    ))
    .parse_val();
    let order = object(&object(&order)["order"]);
    let w = amount(&object(&balance)["balance_dollars"]);
    let qty = amount(&order["fill_count_fp"]);
    let price = amount(&order["yes_price_dollars"]);
    let debit =
        amount(&order["maker_fill_cost_dollars"]).add(&amount(&order["taker_fill_cost_dollars"]));
    assert!(qty.mul(&price) == debit && q_lt(&qty, &amount(&order["initial_count_fp"])));
    let net = w
        .sub(&debit)
        .sub(&amount(&order["maker_fees_dollars"]))
        .sub(&amount(&order["taker_fees_dollars"]));
    assert!(net == q(172987, 10000));
    Horizon {
        opening: w.clone(),
        hold: w,
        success: net.add(&qty),
        failure: net,
        elapsed: Q::from_u64(600),
        terms: 16,
    }
}

#[test]
fn growth_pruning_cannot_erase_a_hedge_or_borrow_a_law() {
    use proposer::growth::completion::Completion;
    let h = partial();
    let win = h.success.sub(&h.opening);
    let loss = h.failure.sub(&h.opening);
    // Same real debit and quantity. Controlled opposite tickets hedge
    // in opposite states; neither singleton can pass the robust test.
    let insurance = loss.neg().add(&q(1, 100));
    let net = vec![vec![win.clone(), loss.clone()], vec![win.neg(), insurance]];
    let laws = vec![vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]];
    let c = Completion::new(&h.opening, &h.elapsed, &net, &laws).unwrap();
    for i in 0..2 {
        let cut = c.bound(&[i], &[]).unwrap();
        assert!(cut.upper.is_negative());
        c.verify(&[i], &[], &cut).unwrap();
        // With only the first ticket fixed, a *fractional* amount of
        // insurance is strictly better than either integral choice.
        let relaxed = c.bound(&[i], &[1 - i]).unwrap();
        assert!(!relaxed.upper.is_negative());
        assert_eq!(relaxed.upper.is_positive(), i == 0);
    }
    assert!(c.bound(&[0, 1], &[]).unwrap().upper.is_zero());
    let mut positive = net.clone();
    positive[1][0] = positive[1][0].add(&q(1, 100));
    let b = Completion::new(&h.opening, &h.elapsed, &positive, &laws).unwrap();
    for (required, optional) in [(&[][..], &[0, 1][..]), (&[0], &[1]), (&[0, 1], &[])] {
        let mut w = b.bound(required, optional).unwrap();
        assert!(w.upper.is_positive());
        b.verify(required, optional, &w).unwrap();
        w.upper = Q::zero();
        assert!(b.verify(required, optional, &w).is_err());
    }
    let mut forged = b.bound(&[], &[0, 1]).unwrap();
    forged.weights.fill(Q::zero());
    assert!(b.verify(&[], &[0, 1], &forged).is_err());
    assert!(b.bound(&[0], &[0]).is_err());
    assert!(b.bound(&[2], &[]).is_err());
    assert!(Completion::new(&h.opening, &Q::zero(), &net, &laws).is_err());
    assert!(Completion::new(&h.opening, &h.elapsed, &net, &[vec![Q::one()]]).is_err());
}

#[test]
fn recorded_partial_and_one_quantum_have_very_different_break_even_masses() {
    let mut h = partial();
    for (success, lo) in [
        (h.success.clone(), 577727253973),
        (h.opening.add(&q(1, 10000)), 999983758716),
    ] {
        h.success = success;
        let f = h.frontier().unwrap();
        let p = f.required.as_ref().unwrap();
        let n = f.necessary.as_ref().unwrap();
        // Independently rounded real log thresholds, not success observations.
        assert!(
            q_gt(n, &q(lo, 1_000_000_000_000))
                && !q_lt(p, n)
                && q_lt(p, &q(lo + 1, 1_000_000_000_000))
        );
        let tie = f.at(p).unwrap();
        assert!(!tie.strict && tie.rate_lower == tie.hurdle);
        assert!(!f.at(&Q::zero()).unwrap().strict && f.at(&Q::one()).unwrap().strict);
        assert!(f.at(&p.add(&q(1, 1_000_000_000_000))).unwrap().strict);
        assert!(f.at(&Q::one().neg()).is_err() && f.at(&q(101, 100)).is_err());
    }
}

#[test]
fn no_execution_equal_levels_and_time_scaling() {
    let mut h = partial();
    let x = h.frontier().unwrap().at(&q(3, 4)).unwrap();
    h.elapsed = h.elapsed.add(&h.elapsed);
    let y = h.frontier().unwrap().at(&q(3, 4)).unwrap();
    assert!(x.strict && y.strict && x.rate_lower == y.rate_lower.add(&y.rate_lower));
    h.failure = h.success.clone();
    let f = h.frontier().unwrap();
    assert!(f.required.is_none() && f.at(&Q::zero()).unwrap().strict);
    h.hold = h.success.clone();
    let f = h.frontier().unwrap();
    assert!(f.required == Some(Q::one()) && !f.at(&Q::one()).unwrap().strict);
    h.hold = h.opening.clone();
    h.failure = h.opening.clone();
    let f = h.frontier().unwrap();
    assert!(f.required == Some(Q::zero()) && !f.at(&Q::zero()).unwrap().strict);
    h.hold = h.opening.add(&Q::one());
    let f = h.frontier().unwrap();
    assert!(f.required.as_ref().unwrap().is_positive() && f.at(&Q::one()).unwrap().strict);
    h.success = h.opening.sub(&Q::one());
    assert!(h.frontier().is_err());
    for i in 0..5 {
        let mut z = partial();
        *[
            &mut z.opening,
            &mut z.hold,
            &mut z.success,
            &mut z.failure,
            &mut z.elapsed,
        ][i] = Q::zero();
        assert!(z.frontier().is_err());
    }
}
