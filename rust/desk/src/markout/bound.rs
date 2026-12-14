//! Time-uniform empirical evidence on a whole-basket event.
//! For previsible nonoverlapping whole-basket trials, Y_i is the frozen
//! horizon event and p_i its conditional probability given the decision.
//! For each fixed stake t>0, product (1+t Y_i)/(1+t p_i) is a nonnegative
//! martingale. Ville plus a union bound over stakes implies simultaneously
//! for all settled prefixes, with error at most the allocated alpha:
//!   sum log(1+t p_i) >= successes log(1+t) + log(alpha * weight).
//! Concavity gives two upper tangents at p=0 and p=1. Invert both for
//! sum p_i, taking outward log enclosures. No iid assumption, no reuse of
//! unresolved outcomes, no dependence on private balances. This bounds
//! the past average conditional probability of the trials counted, and the
//! caller uses it whole: how well those trials stand for the next act is
//! decided by which trials are counted, never by subtracting a typed share.
use exact::logarithm::log_interval;
use exact::num::{PosMag, PosQ, Sign, Q};
use exact::opt::Opt;

fn log_lower(x: &Q) -> Result<Q, String> {
    match log_interval(x, 8) {
        Opt::Some { value } => Ok(value.lower),
        Opt::None => Err("invalid success evidence logarithm".into()),
    }
}

pub fn bound(n: u64, hits: u64, alpha: &Q) -> Result<Q, String> {
    if hits > n {
        return Err("invalid trial count or risk".into());
    }
    bound_q(n, &Q::from_u64(hits), alpha)
}

/// [`bound`] where each trial's event is a share `Y_i` in `[0, 1]` rather than a hit, and
/// `hits` is their sum. `log(1 + t Y) >= Y log(1 + t)` on `[0, 1]` (the chord of a concave
/// function), so `hits · log(1 + t)` still bounds `Σ log(1 + t Y_i)` from below and both
/// tangent inversions hold as stated. A determination shared by many orders is one trial whose
/// event is the share of them in the cell.
pub fn bound_q(n: u64, hits: &Q, alpha: &Q) -> Result<Q, String> {
    let trials = Q::from_u64(n);
    if hits.is_negative()
        || hits.compare(&trials) == exact::num::Cmp::Greater
        || !alpha.is_positive()
        || !Q::one().sub(alpha).is_positive()
    {
        return Err("invalid trial count or risk".into());
    }
    if hits.is_zero() {
        return Ok(Q::zero());
    }
    let misses = trials.sub(hits);
    let count = PosQ::whole(PosMag::from_u64(n).ok_or("empty release population")?);
    let mut best = Q::zero();
    // Stakes 2^(-j), weights 1/((j+1)(j+2)) telescope to one. Truncation
    // only discards tests. No optimization over uncharged alternatives.
    for j in 0..=32u32 {
        let scale = 1u64 << j;
        let index = u64::from(j) + 1;
        let budget = PosQ::whole(PosMag::from_u64(index * (index + 1)).ok_or("stake")?);
        let penalty = log_lower(&alpha.over(Sign::Pos, &budget))?;
        let stake = PosQ::unit_fraction(PosMag::from_u64(scale).ok_or("scale")?);
        let Opt::Some { value: log } = log_interval(&Q::one().add(&stake.to_q()), 8) else {
            return Err("stake log".into());
        };
        let from_zero = penalty
            .add(&log.lower.mul(hits))
            .mul(&Q::from_u64(scale));
        let from_one = penalty
            .sub(&log.upper.mul(&misses))
            .mul(&Q::from_u64(scale + 1))
            .add(&Q::from_u64(n));
        best = best.max(&from_zero).max(&from_one);
        if scale > n / scale {
            break;
        }
    }
    Ok(best.over(Sign::Pos, &count))
}

fn divide(x: &Q, d: &Q) -> Result<Q, String> {
    proposer::qmath::q_div(x, d).map_err(|e| e.to_string())
}

/// A strictly positive rational r with r^k <= budget. Bracket the
/// mantissa, not the whole unit interval: there is no minimum risk ticket.
/// An accepted point proves k log(r) <= log(budget) by outward intervals;
/// unresolved roundoff can only make the bound smaller. No huge k-th powers.
fn root(budget: &Q, k: u64) -> Result<Q, String> {
    if k == 0 || !budget.is_positive() || !Q::one().sub(budget).is_positive() {
        return Err("invalid root budget".into());
    }
    if k == 1 {
        return Ok(budget.clone());
    }
    let target = log_lower(budget)?;
    let count = Q::from_u64(k);
    let certified = |q: &Q| -> Result<bool, String> {
        let Opt::Some { value } = log_interval(q, 8) else {
            return Err("invalid candidate root".into());
        };
        Ok(!count.mul(&value.upper).sub(&target).is_positive())
    };
    let two = Q::from_u64(2);
    let mut hi = Q::one();
    let mut lo = divide(&hi, &two)?;
    while !certified(&lo)? {
        hi = lo;
        lo = divide(&hi, &two)?;
    }
    for _ in 0..32 {
        let mid = divide(&lo.add(&hi), &two)?;
        if certified(&mid)? {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Ok(lo.max(budget))
}

/// Invert the stake 3/r for 0 < hits < n. For a = hits/n the target is
/// r/3 * (x^a - 1), x = 3+r. Certify the increment directly so even one
/// hit on a long horizon survives rounding.
fn partial(n: u64, hits: u64, r: &Q) -> Result<Q, String> {
    let x = Q::from_u64(3).add(r);
    let a = divide(&Q::from_u64(hits), &Q::from_u64(n))?;
    let Opt::Some { value: log } = log_interval(&x, 12) else {
        return Err("invalid partial-hit logarithm".into());
    };
    // exp(u) - 1 = u + u²/2 * (1 + u/3 + u²/(3*4) + ...).
    // Round only the positive tail down. Since u < log 4 < 2, each
    // term shrinks by at least a third until it falls below one tick.
    let u = a.mul(&log.lower);
    let grid = PosMag::from_u64(1 << 62).ok_or("partial-hit grid")?;
    let mut tail = Q::one();
    let mut term = Q::one();
    let mut k = 3;
    while !term.is_zero() {
        term = proposer::qmath::q_floor_on_grid(&divide(&term.mul(&u), &Q::from_u64(k))?, &grid);
        tail = tail.add(&term);
        k += 1;
    }
    let forward = u.add(&divide(&u.mul(&u).mul(&tail), &Q::from_u64(2))?);
    // Near all hits the tangent from x can be sharper. Its exponent
    // is negative, so charge the upper endpoint of the log enclosure.
    let penalty = Q::one().sub(&a).mul(&log.upper);
    let reverse = x.mul(&Q::one().sub(&penalty)).sub(&Q::one());
    divide(&r.mul(&forward.max(&reverse)), &Q::from_u64(3))
}

/// An additional *precommitted* family, never substituted for old forecasts.
/// Half the budget retains the finite bets. At all-success prefixes the
/// product of Y_i/p_i (zero on p_i=0) is a nonnegative supermartingale.
/// Ville + AM-GM gives mean p >= (alpha/4)^(1/n), simultaneously in n.
/// For every h>=1 also predeclare the stake 3/r_h with r_h^h <=
/// alpha/(4 h(h+1)). Outside the charged event, the denominator
/// product is at least r_h^h (1+3/r_h)^h. AM-GM therefore gives
/// mean p >= r_h/3 * ((3+r_h)^(h/n) - 1). Use rational minorants
/// at both endpoints. A missed deadline stays in the denominator even
/// after a long run of successes. No iid premise or suffix selection.
pub fn sparse(n: u64, hits: u64, alpha: &Q) -> Result<Q, String> {
    let half = divide(alpha, &Q::from_u64(2))?;
    let ordinary = bound(n, hits, &half)?;
    if !Q::one().sub(alpha).is_positive() {
        return Err("invalid sparse risk allocation".into());
    }
    if hits == 0 {
        return Ok(ordinary);
    }
    let quarter = divide(&half, &Q::from_u64(2))?;
    let other = if hits == n {
        root(&quarter, n)?
    } else {
        let h = Q::from_u64(hits);
        let charge = divide(&quarter, &h.mul(&h.add(&Q::one())))?;
        partial(n, hits, &root(&charge, hits)?)?
    };
    Ok(ordinary.max(&other))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_bets_distinguish_no_success_from_low_power() -> Result<(), String> {
        let alpha = intake::forecast::number("1/64")?;
        assert!(sparse(0, 0, &alpha)?.is_zero());
        assert!(sparse(12, 0, &alpha)?.is_zero());
        assert!(sparse(1, 2, &alpha).is_err());
        assert!(sparse(1, 1, &Q::one()).is_err());
        assert!(bound(4, 4, &alpha)?.is_zero());
        let floor = sparse(4, 4, &alpha)?;
        assert!(floor.sub(&intake::forecast::number("24999/100000")?).is_positive());
        assert!(!floor.mul(&floor).mul(&floor).mul(&floor).sub(&divide(&alpha, &Q::from_u64(4))?).is_positive());
        let rare = sparse(4, 1, &alpha)?;
        assert!(rare.is_positive() && floor.sub(&rare).is_positive());
        let tiny = intake::forecast::number("1/1000000000000000000000000000000")?;
        let q = root(&tiny, 2)?;
        assert!(q.is_positive() && !q.mul(&q).sub(&tiny).is_positive());
        Ok(())
    }

    #[test]
    fn partial_hit_inversion_respects_the_stake() -> Result<(), String> {
        use proposer::qmath::q_pow_u64;
        let three = Q::from_u64(3);
        for risk in [
            "1/64",
            "1/10240",
            "1/20480",
            "1/1000000000000000000000000000000",
        ] {
            let alpha = intake::forecast::number(risk)?;
            let half = divide(&alpha, &Q::from_u64(2))?;
            for (n, hits) in [(4, 1), (5, 2), (12, 6), (9, 8), (32, 31)] {
                let charge = divide(&alpha, &Q::from_u64(4 * hits * (hits + 1)))?;
                let r = root(&charge, hits)?;
                assert!(!q_pow_u64(&r, hits).sub(&charge).is_positive());
                let lower = partial(n, hits, &r)?;
                let old = divide(&r.mul(&Q::from_u64(hits)), &Q::from_u64(3 * n))?;
                assert!(lower.sub(&old).is_positive());
                let factor = Q::one().add(&divide(&three.mul(&lower), &r)?);
                let target = q_pow_u64(&three.add(&r), hits);
                assert!(!q_pow_u64(&factor, n).sub(&target).is_positive());
                // The secant overestimates the same power for every partial prefix.
                let secant = Q::one().add(&divide(
                    &Q::from_u64(hits).mul(&Q::from_u64(2).add(&r)),
                    &Q::from_u64(n),
                )?);
                assert!(q_pow_u64(&secant, n).sub(&target).is_positive());
                assert!(sparse(n, hits, &alpha)? == bound(n, hits, &half)?.max(&lower));
            }
        }
        Ok(())
    }

    #[test]
    fn a_rare_hit_survives_rounding_and_dense_trials_keep_the_stronger_bet() -> Result<(), String> {
        let alpha = intake::forecast::number("1/64")?;
        let rare = sparse(u64::MAX, 1, &alpha)?;
        let r = divide(&alpha, &Q::from_u64(8))?;
        let previous = divide(&r, &Q::from_u64(u64::MAX).mul(&Q::from_u64(3)))?;
        assert!(rare.sub(&previous).is_positive());

        let ordinary = bound(256, 128, &divide(&alpha, &Q::from_u64(2))?)?;
        let charge = divide(&alpha, &Q::from_u64(4 * 128 * 129))?;
        assert!(ordinary.sub(&partial(256, 128, &root(&charge, 128)?)?).is_positive());
        assert!(sparse(256, 128, &alpha)? == ordinary);
        Ok(())
    }

    #[test]
    fn shares_of_a_trial_bound_like_hits_and_never_above_them() -> Result<(), String> {
        let risk = intake::forecast::number("1/20")?;
        // Whole shares are hits.
        assert!(bound_q(100, &Q::from_u64(80), &risk)? == bound(100, 80, &risk)?);
        // A share between two hit counts bounds between their bounds.
        let between = bound_q(100, &intake::forecast::number("161/2")?, &risk)?;
        assert!(!bound(100, 80, &risk)?.sub(&between).is_positive());
        assert!(!between.sub(&bound(100, 81, &risk)?).is_positive());
        assert!(bound_q(10, &intake::forecast::number("21/2")?, &risk).is_err());
        assert!(bound_q(10, &intake::forecast::number("-1/2")?, &risk).is_err());
        Ok(())
    }

    #[test]
    fn a_long_run_of_hits_earns_a_bound_near_but_below_one() -> Result<(), String> {
        let risk = intake::forecast::number("1/20")?;
        assert!(bound(0, 0, &risk)?.is_zero());
        let all = bound(100, 100, &risk)?;
        assert!(all.sub(&intake::forecast::number("9/10")?).is_positive());
        assert!(Q::one().sub(&all).is_positive());
        // A miss in the same count lowers it, and it never credits more
        // hits than trials or a risk outside the open unit interval.
        assert!(all.sub(&bound(100, 99, &risk)?).is_positive());
        assert!(bound(1, 2, &risk).is_err());
        assert!(bound(1, 1, &Q::one()).is_err());
        Ok(())
    }
}
