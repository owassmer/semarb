//! Time-uniform empirical evidence, never a license for the next action.
//! For previsible nonoverlapping whole-basket trials, Y_i is the frozen
//! horizon event and p_i its conditional probability given the decision.
//! For each fixed stake t>0, product (1+t Y_i)/(1+t p_i) is a nonnegative
//! martingale. Ville plus a union bound over stakes implies simultaneously
//! for all settled prefixes, with error at most the allocated alpha:
//!   sum log(1+t p_i) >= successes log(1+t) + log(alpha * weight).
//! Concavity gives two upper tangents at p=0 and p=1. Invert both for
//! sum p_i, taking outward log enclosures. No iid assumption, no reuse of
//! unresolved outcomes, no dependence on private balances. This bounds
//! the *past average conditional probability* only. A lower bound for a
//! new intervention requires a separate externally justified transfer law.
use crate::execution::ReleaseTrial;
use exact::logarithm::log_interval;
use exact::num::{PosMag, PosQ, Sign, Q};
use exact::opt::Opt;

fn log_lower(x: &Q) -> Result<Q, String> {
    match log_interval(x, 8) {
        Opt::Some { value } => Ok(value.lower),
        Opt::None => Err("invalid success evidence logarithm".into()),
    }
}

pub(crate) fn bound(n: u64, hits: u64, alpha: &Q) -> Result<Q, String> {
    if hits>n || !alpha.is_positive() || !Q::one().sub(alpha).is_positive(){return Err("invalid trial count or risk".into());}
    if hits == 0 {
        return Ok(Q::zero());
    }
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
            .add(&log.lower.mul(&Q::from_u64(hits)))
            .mul(&Q::from_u64(scale));
        let from_one = penalty
            .sub(&log.upper.mul(&Q::from_u64(n - hits)))
            .mul(&Q::from_u64(scale + 1))
            .add(&Q::from_u64(n));
        best = best.max(&from_zero).max(&from_one);
        if scale > n / scale {
            break;
        }
    }
    Ok(best.over(Sign::Pos, &count))
}

/// Supply the complete decision-ordered prefix from ONE authenticated tape.
/// The caller allocates alpha to this arm, treatment and horizon before the
/// trials, charging all cohorts tested. observed_at is the exclusive prefix
/// at horizon determination; u64::MAX denotes a still outstanding horizon.
/// False includes unsent and unsuccessful trials; never filter by execution.
pub fn lower(
    trials: &[ReleaseTrial],
    arm: [u8; 32],
    treatment: [u8; 32],
    horizon_ns: u64,
    alpha: &Q,
) -> Result<Q, String> {
    if horizon_ns == 0 || !alpha.is_positive() || !Q::one().sub(alpha).is_positive() {
        return Err("invalid success horizon or risk allocation".into());
    }
    let mut last = None;
    let mut available = 0;
    let mut n = 0;
    let mut hits = 0;
    for r in trials {
        if last.is_some_and(|s| s >= r.decision_seq)
            || r.observed_at <= r.decision_seq
            || (r.success && r.observed_at == u64::MAX)
        {
            return Err("invalid release chronology".into());
        }
        last = Some(r.decision_seq);
        if r.arm != arm || r.treatment != treatment || r.horizon_ns != horizon_ns {
            continue;
        }
        if r.decision_seq < available {
            continue;
        }
        available = r.observed_at;
        if available != u64::MAX {
            n += 1;
            hits += u64::from(r.success);
        }
    }
    bound(n, hits, alpha)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn trial(seq: u64, end: u64, success: bool) -> ReleaseTrial {
        ReleaseTrial {
            decision_seq: seq,
            observed_at: end,
            success,
            arm: [1; 32],
            treatment: [2; 32],
            horizon_ns: 3,
        }
    }

    fn estimate(rows: &[ReleaseTrial]) -> Result<Q, String> {
        let risk = PosQ::unit_fraction(PosMag::from_u64(20).unwrap()).to_q();
        lower(rows, [1; 32], [2; 32], 3, &risk)
    }

    #[test]
    fn whole_arm_horizon_not_order_count() {
        assert!(estimate(&[]).unwrap().is_zero());
        let mut rows = (0..100)
            .map(|i| trial(i * 2, i * 2 + 2, true))
            .collect::<Vec<_>>();
        let all = estimate(&rows).unwrap();
        assert!(all.sub(&Q::from_u64_ratio(Sign::Pos, 9, PosMag::from_u64(10).unwrap())).is_positive());
        assert!(Q::one().sub(&all).is_positive());
        rows.insert(1, trial(1, 3, false));
        rows.push(trial(200, u64::MAX, false));
        rows.push(trial(201, 202, true));
        assert!(estimate(&rows).unwrap() == all);
        rows[0].observed_at = u64::MAX;
        assert!(estimate(&rows).is_err());
        rows[0].success = false;
        assert!(estimate(&rows).unwrap().is_zero());
        rows.swap(1, 2);
        assert!(estimate(&rows).is_err());
    }

    #[test]
    fn no_borrowing_from_other_treatments() {
        let mut rows = (0..90).map(|i| trial(i, i + 1, true)).collect::<Vec<_>>();
        for (i, r) in rows.iter_mut().enumerate() {
            match i % 3 {
                0 => r.arm[0] = 0,
                1 => r.treatment[0] = 0,
                _ => r.horizon_ns += 1,
            }
        }
        assert!(estimate(&rows).unwrap().is_zero());
        assert!(lower(&rows, [1; 32], [2; 32], 3, &Q::one()).is_err());
        assert!(estimate(&[trial(4, 5, true), trial(4, 5, true)]).is_err());
    }
}
