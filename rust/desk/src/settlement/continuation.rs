//! Conditional empirical laws of a whole intervention. The sampling unit is
//! (tape, decision), not a fill, a leg or a view refresh. No transfer claim:
//! the identification interval on these observed trajectories is NOT a
//! confidence interval, a causal do-law, hard support or trading authority.
//! Only the public execution projection enters. Recovery is a target only.
use crate::execution::{Depth, Execution, Observation, ReceiptTime};
use exact::num::{PosMag, Sign, Q};
use intake::forecast::number;
use std::collections::BTreeMap;
use view::Key;

pub type Policy = [u8; 32];

/// Action coordinates known before outcomes. In particular the depth at a
/// later leg's submission is *not* a feature of the initial decision.
#[derive(Clone, PartialEq, Eq)]
pub struct Action {
    pub origin: String,
    pub listing: Key,
    pub buy: bool,
    pub quantity: Q,
    pub limit: Q,
}

/// A receipt race, not the order of events at the matching engine. Requests
/// or confirmations sharing the fill receipt do not precede it.
pub struct Mark<'a> {
    pub leg: usize,
    pub execution: &'a Execution,
    /// Prefix availability measured from the basket's first intent WAL,
    /// absent for different or unidentified monotonic clock domains.
    pub elapsed_ns: Option<u64>,
    pub at_submission: &'a [Depth],
    pub cancel_requests_before: usize,
    pub cancel_confirmations_before: usize,
    pub sibling_depth: &'a [Depth],
}

/// One observation can force the event, exclude it, or admit both values.
/// The two endpoints refer to the SAME population. They are counts, not
/// independent beta priors. Sum positions are u128 (orders × nanoseconds).
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Count {
    pub necessary: u64,
    pub possible: u64,
}
impl Count {
    fn add(&mut self, fact: (bool, bool)) {
        self.necessary += u64::from(fact.0);
        self.possible += u64::from(fact.1);
    }
}

#[derive(Default, Clone, Debug, PartialEq, Eq)]
pub struct Estimate {
    pub as_of: u64,
    pub horizon_ns: u64,
    /// These decisions never began a recorded submission. Not order trials.
    pub without_submission: u64,
    /// Every decision having at least one submitted leg, including partial
    /// baskets. A missing sibling is not an observed terminal no-fill.
    pub started: u64,
    pub partially_submitted: u64,
    pub retracted: u64,
    pub timed_releases: u64,
    pub mark: Count,
    pub released: Count,
    pub marked_release: Count,
    pub marked_survival: Count,
    /// Bounds on sum min(time to complete basket release, horizon). Divide
    /// by started for the empirical restricted mean. No tail extrapolation.
    pub restricted_ns: [u128; 2],
}

fn frequency(a: u64, b: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        a,
        PosMag::from_u64(b).expect("positive population"),
    )
}
impl Estimate {
    /// Conditional on positive mark mass. If mark.necessary is zero even
    /// existence of this subpopulation is not established. The denominator
    /// changes with the completion. For the low endpoint force every possible
    /// marked survivor and only necessary marked releases; reverse for high.
    pub fn recovery_given_mark(&self) -> Option<(Q, Q)> {
        if self.mark.possible == 0 {
            return None;
        }
        let (yes, no) = (self.marked_release, self.marked_survival);
        let lo = if no.possible == 0 {
            Q::one()
        } else {
            frequency(yes.necessary, yes.necessary + no.possible)
        };
        let hi = if yes.possible == 0 {
            Q::zero()
        } else {
            frequency(yes.possible, yes.possible + no.necessary)
        };
        Some((lo, hi))
    }
}

struct Episode {
    policy: Policy,
    actions: Vec<Action>,
    rows: Vec<Observation>,
    complete_fills: bool,
}
fn elapsed(start: ReceiptTime, end: ReceiptTime) -> Option<u64> {
    if start.run.is_none() || start.run != end.run || end.seq < start.seq {
        return None;
    }
    end.prefix_monotonic_ns
        .checked_sub(start.prefix_monotonic_ns)
}

impl Episode {
    fn mark(&self, start: ReceiptTime, matches: &impl Fn(Mark<'_>) -> bool) -> (bool, bool) {
        let seen = self.rows.iter().any(|r| {
            r.fills.iter().any(|fill| {
                let earlier = |t: &&ReceiptTime| t.seq < fill.receipt.seq;
                matches(Mark {
                    leg: r.leg,
                    execution: fill,
                    elapsed_ns: elapsed(start, fill.receipt),
                    at_submission: &r.depth_at_submission,
                    cancel_requests_before: r.cancellation_requests.iter().filter(earlier).count(),
                    cancel_confirmations_before: r.cancellations.iter().filter(earlier).count(),
                    sibling_depth: &fill.sibling_depth,
                })
            })
        });
        (seen, seen || !self.complete_fills)
    }

    fn measure(&self, matches: &impl Fn(Mark<'_>) -> bool, result: &mut Estimate) {
        let Some(start) = self
            .rows
            .iter()
            .filter_map(|r| r.submitted)
            .min_by_key(|t| t.seq)
        else {
            result.without_submission += 1;
            return;
        };
        result.started += 1;
        result.partially_submitted += u64::from(self.rows.iter().any(|r| r.submitted.is_none()));
        result.retracted += u64::from(self.rows.iter().any(|r| r.usable_retracted.is_some()));
        // Interval of the maximum time over all legs. A cross-run observation
        // cannot supply a duration. A retracted release supplies no endpoint.
        let mut lower = 0;
        let mut timed = true;
        for r in &self.rows {
            let release = r.first_usable.filter(|_| r.usable_retracted.is_none());
            if let Some(t) = release.and_then(|t| elapsed(start, t)) {
                lower = lower.max(t);
            } else {
                timed = false;
                if let Some(t) = r.submitted.and_then(|t| elapsed(start, t)) {
                    lower = lower.max(t);
                }
                // A censored same-run prefix cannot release earlier than its
                // watermark, but the next record can share that watermark.
                if release.is_none() {
                    if let Some(t) = r.observed_at.and_then(|t| elapsed(start, t)) {
                        lower = lower.max(t);
                    }
                }
            }
        }
        let h = result.horizon_ns;
        let (lo, hi) = (timed && lower <= h, lower <= h);
        result.timed_releases += u64::from(timed);
        result.restricted_ns[0] += u128::from(lower.min(h));
        result.restricted_ns[1] += u128::from(if timed { lower.min(h) } else { h });
        let mark = self.mark(start, matches);
        result.mark.add(mark);
        result.released.add((lo, hi));
        result.marked_release.add((lo && mark.0, hi && mark.1));
        result.marked_survival.add((!hi && mark.0, !lo && mark.1));
    }
}

/// A single tape and its exclusive label cut. Refreshing replaces a complete
/// empirical measure transactionally, never increments it by the entire
/// replay again. A later correction may widen bounds. Freeze forecasts at
/// issue: this object deliberately cannot query backwards through a refresh.
#[derive(Default)]
pub struct Continuations {
    tape: Option<[u8; 32]>,
    through: u64,
    episodes: BTreeMap<u64, Episode>,
}
impl Continuations {
    pub fn update(
        &mut self,
        tape: [u8; 32],
        policy: Policy,
        rows: &[Observation],
    ) -> Result<(), String> {
        self.update_by(tape, rows, |_| Ok(policy))
    }
    /// Resolve policy only from the pre-outcome decision identity. All rows
    /// of one decision must have been included, including legs not yet sent.
    pub fn update_by(
        &mut self,
        tape: [u8; 32],
        rows: &[Observation],
        policy: impl Fn(u64) -> Result<Policy, String>,
    ) -> Result<(), String> {
        if self.tape.is_some_and(|old| old != tape) {
            return Err("foreign continuation tape".into());
        }
        let Some(head) = rows.first() else {
            if !self.episodes.is_empty() {
                return Err("missing continuation population".into());
            }
            return Ok(());
        };
        let through = head.observed_through;
        if through < self.through {
            return Err("backwards observation cut".into());
        }
        let mut groups = BTreeMap::<u64, Vec<&Observation>>::new();
        for r in rows {
            if r.observed_through != through
                || r.observed_at != head.observed_at
                || r.decision_seq >= through
                || r.observed_at
                    .is_some_and(|t| t.seq.checked_add(1) != Some(through))
            {
                return Err("mixed continuation evidence".into());
            }
            groups.entry(r.decision_seq).or_default().push(r);
        }
        let mut next = BTreeMap::new();
        let mut clocks = BTreeMap::new();
        for (id, mut group) in groups {
            group.sort_by_key(|r| r.leg);
            let mut episode = Episode {
                policy: policy(id)?,
                rows: Vec::new(),
                actions: Vec::new(),
                complete_fills: true,
            };
            for (leg, &r) in group.iter().enumerate() {
                if r.leg != leg || r.leg_count != group.len() {
                    return Err("incomplete or repeated basket leg".into());
                }
                let action = Action {
                    origin: r.origin.clone(),
                    listing: r.listing.clone(),
                    buy: r.buy,
                    quantity: number(&r.quantity)?,
                    limit: number(&r.limit)?,
                };
                if !action.quantity.is_positive()
                    || r.origin.is_empty()
                    || r.listing.0.is_empty()
                    || r.listing.1.is_empty()
                {
                    return Err("invalid public action".into());
                }
                episode.complete_fills &= validate(r, &action, &mut clocks)?;
                episode.actions.push(action);
                episode.rows.push(r.clone());
            }
            if let Some(prior) = self.episodes.get(&id) {
                if prior.policy != episode.policy
                    || prior.actions != episode.actions
                    || (through == self.through && prior.rows != episode.rows)
                    || prior
                        .rows
                        .iter()
                        .zip(&episode.rows)
                        .any(|(a, b)| a.submitted.is_some() && a.submitted != b.submitted)
                {
                    return Err("changed decision, policy, or repeated evidence".into());
                }
            } else if through == self.through {
                return Err("new decision at old cut".into());
            }
            next.insert(id, episode);
        }
        let mut runs = BTreeMap::new();
        for t in clocks.values() {
            if t.prefix_monotonic_ns < t.monotonic_ns
                || t.run.is_some_and(|run| {
                    runs.insert(run, t.prefix_monotonic_ns)
                        .is_some_and(|v| v > t.prefix_monotonic_ns)
                })
            {
                return Err("invalid receipt watermark".into());
            }
        }
        if self.episodes.keys().any(|id| !next.contains_key(id)) {
            return Err("missing prior basket".into());
        }
        self.episodes = next;
        self.tape = Some(tape);
        self.through = through;
        Ok(())
    }
    /// One observation per whole basket. The cohort reads only the immutable
    /// selected actions. `mark` describes a witnessed fill and its sibling
    /// liquidity/race, never a condition for dropping censored trials.
    pub fn estimate(
        &self,
        policy: Policy,
        at_cut: u64,
        horizon_ns: u64,
        cohort: impl Fn(&[Action]) -> bool,
        mark: impl Fn(Mark<'_>) -> bool,
    ) -> Result<Estimate, String> {
        if at_cut < self.through {
            return Err("future continuation labels".into());
        }
        let mut estimate = Estimate {
            as_of: self.through,
            horizon_ns,
            ..Estimate::default()
        };
        for episode in self
            .episodes
            .values()
            .filter(|e| e.policy == policy && cohort(&e.actions))
        {
            episode.measure(&mark, &mut estimate);
        }
        Ok(estimate)
    }
}

fn validate(
    r: &Observation,
    action: &Action,
    clocks: &mut BTreeMap<u64, ReceiptTime>,
) -> Result<bool, String> {
    if r.depth_at_submission.iter().any(|d| {
        d.leg >= r.leg_count
            || r.submitted
                .is_none_or(|s| d.book_seq.is_some_and(|k| k > s.seq))
    }) {
        return Err("future or unbound submission depth".into());
    }
    for t in r
        .submitted
        .iter()
        .chain(&r.first_usable)
        .chain(&r.usable_retracted)
        .chain(&r.terminal)
        .chain(&r.cancellation_requests)
        .chain(&r.cancellations)
        .chain(r.dispatch.iter().map(|(t, _)| t))
        .chain(r.fills.iter().map(|f| &f.receipt))
    {
        if t.seq >= r.observed_through
            || r.submitted
                .is_none_or(|s| s.seq <= r.decision_seq || s.seq > t.seq)
            || clocks.insert(t.seq, *t).is_some_and(|old| old != *t)
        {
            return Err("unbound intervention receipt".into());
        }
    }
    if let Some(t) = r.observed_at {
        if clocks.insert(t.seq, t).is_some_and(|old| old != t) {
            return Err("observation stamp mismatch".into());
        }
    }
    if r.usable_retracted
        .is_some_and(|t| r.first_usable.is_none_or(|u| u.seq > t.seq))
        || r.fill_receipt_order.len() != r.fills.len()
    {
        return Err("release or fill lineage mismatch".into());
    }
    let mut total = Q::zero();
    for f in &r.fills {
        let q = number(&f.quantity)?;
        number(&f.price)?;
        if !q.is_positive()
            || f.sibling_depth
                .iter()
                .any(|d| d.leg >= r.leg_count || d.book_seq.is_some_and(|s| s > f.receipt.seq))
        {
            return Err("invalid execution or future depth".into());
        }
        total = total.add(&q);
    }
    if total.sub(&action.quantity).is_positive() {
        return Err("overfilled intervention".into());
    }
    if let Some(quantity) = &r.terminal_quantity {
        if r.terminal.is_none() || total != number(quantity)? {
            return Err("unreconciled terminal count".into());
        }
        return Ok(true);
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::execution::FillReceipt;
    const TAPE: [u8; 32] = [91; 32];
    const POLICY: [u8; 32] = [13; 32];

    fn time(seq: u64) -> ReceiptTime {
        ReceiptTime {
            seq,
            run: Some(7),
            wall_ns: 1_796_297_340_000_000_000 + seq,
            monotonic_ns: seq,
            prefix_monotonic_ns: seq,
        }
    }

    /// Actual partial-cancel order and amount, replayed with controlled
    /// delivery, sibling and retraction times. These timing interventions
    /// are not observations of an actual release or a new desk policy.
    fn partial() -> Observation {
        let raw: serde_json::Value = serde_json::from_str(include_str!(
            "../../../../tests/fixtures/exchange_truth/kalshi_order_canceled_partial.json"
        ))
        .unwrap();
        let field = |k: &str| raw["order"][k].as_str().unwrap().to_owned();
        let volume = field("fill_count_fp");
        let price = field("yes_price_dollars");
        assert_eq!(field("status"), "canceled");
        assert_eq!(field("outcome_side"), "yes");
        Observation {
            decision_seq: 1,
            origin: "kalshi".into(),
            listing: (b"kalshi market".to_vec(), field("ticker").into_bytes()),
            buy: true,
            quantity: field("initial_count_fp"),
            limit: price.clone(),
            depth_at_submission: vec![],
            fill_receipt_order: vec![FillReceipt::WhileCancelPending],
            leg: 0,
            leg_count: 1,
            submitted: Some(time(2)),
            dispatch: vec![],
            fills: vec![Execution {
                receipt: time(4),
                price,
                quantity: volume.clone(),
                sibling_depth: vec![],
            }],
            cancellation_requests: vec![time(3)],
            cancellations: vec![time(5)],
            terminal: Some(time(5)),
            terminal_quantity: Some(volume),
            observed_through: 11,
            observed_at: Some(time(10)),
            first_usable: None,
            usable_retracted: None,
        }
    }
    fn profile(c: &Continuations, h: u64) -> Estimate {
        c.estimate(
            POLICY,
            11,
            h,
            |_| true,
            |m| {
                m.cancel_requests_before > 0
                    && m.cancel_confirmations_before == 0
                    && m.elapsed_ns == Some(2)
            },
        )
        .unwrap()
    }
    #[test]
    fn prefix_race_censoring_and_retraction_are_not_terminal_guesses() {
        let mut rows = [partial()];
        let mut model = Continuations::default();
        // Raw stamps can reverse within a run. The receipt prefix cannot.
        rows[0].observed_at.as_mut().unwrap().monotonic_ns = 1;
        model.update(TAPE, POLICY, &rows).unwrap();
        let early = profile(&model, 7);
        assert_eq!(
            early.mark,
            Count {
                necessary: 1,
                possible: 1
            }
        );
        assert_eq!(early.released.possible, 0);
        assert_eq!(early.restricted_ns, [7, 7]);
        assert_eq!(
            profile(&model, 8).released,
            Count {
                necessary: 0,
                possible: 1
            }
        );
        assert_eq!(profile(&model, 12).restricted_ns, [8, 12]);
        assert!(model.estimate(POLICY, 10, 12, |_| true, |_| true).is_err());
        assert!(model.update([3; 32], POLICY, &rows).is_err());
        rows[0].first_usable = Some(time(9));
        assert!(model.update(TAPE, POLICY, &rows).is_err());
        assert_eq!(profile(&model, 7), early);
        rows[0].observed_through = 12;
        rows[0].observed_at = Some(time(11));
        model.update(TAPE, POLICY, &rows).unwrap();
        let answer = model.estimate(POLICY, 12, 7, |_| true, |_| true).unwrap();
        assert_eq!(answer.timed_releases, 1);
        assert!(answer.recovery_given_mark() == Some((Q::one(), Q::one())));
        rows[0].usable_retracted = Some(time(12));
        rows[0].observed_through = 13;
        rows[0].observed_at = Some(time(12));
        model.update(TAPE, POLICY, &rows).unwrap();
        let next = model.estimate(POLICY, 13, 20, |_| true, |_| true).unwrap();
        assert_eq!(
            (next.timed_releases, next.retracted, next.restricted_ns),
            (0, 1, [10, 20])
        );
        assert!(next.recovery_given_mark() == Some((Q::zero(), Q::one())));
    }
    #[test]
    fn shared_releases_and_absent_submissions_do_not_multiply_trials() {
        let mut a = partial();
        a.leg_count = 2;
        a.first_usable = Some(time(7));
        let mut b = a.clone();
        b.leg = 1;
        b.first_usable = Some(time(8));
        let mut model = Continuations::default();
        assert!(model.update(TAPE, POLICY, &[a.clone()]).is_err());
        assert!(model.update(TAPE, POLICY, &[a.clone(), a.clone()]).is_err());
        model.update(TAPE, POLICY, &[a.clone(), b.clone()]).unwrap();
        model.update(TAPE, POLICY, &[b.clone(), a.clone()]).unwrap();
        assert_eq!(profile(&model, 5).released.possible, 0);
        let count = profile(&model, 6);
        assert_eq!(
            (
                count.started,
                count.released.necessary,
                count.mark.necessary
            ),
            (1, 1, 1)
        );
        assert_eq!(
            model
                .estimate([5; 32], 11, 10, |_| true, |_| true)
                .unwrap()
                .started,
            0
        );
        b.submitted = None;
        b.terminal = None;
        b.terminal_quantity = None;
        b.fills.clear();
        b.fill_receipt_order.clear();
        b.cancellation_requests.clear();
        b.cancellations.clear();
        b.first_usable = None;
        let mut other = Continuations::default();
        other.update(TAPE, POLICY, &[a, b.clone()]).unwrap();
        let partial = other
            .estimate(POLICY, 11, 9, |_| true, |m| m.leg == 1)
            .unwrap();
        assert_eq!(partial.partially_submitted, 1);
        assert_eq!(
            partial.mark,
            Count {
                necessary: 0,
                possible: 1
            }
        );
        assert_eq!(partial.timed_releases, 0);
        b.leg_count = 1;
        b.leg = 0;
        let mut empty = Continuations::default();
        empty.update(TAPE, POLICY, &[b]).unwrap();
        let q = profile(&empty, 10);
        assert_eq!((q.without_submission, q.started), (1, 0));
        assert!(q.recovery_given_mark().is_none());
    }
    #[test]
    fn no_clock_borrowing_and_no_invented_zero() {
        let mut a = partial();
        let mut m = Continuations::default();
        a.first_usable = Some(ReceiptTime {
            run: Some(8),
            ..time(9)
        });
        a.observed_at = Some(ReceiptTime {
            run: Some(8),
            ..time(10)
        });
        m.update(TAPE, POLICY, &[a.clone()]).unwrap();
        let q = profile(&m, 12);
        assert_eq!(q.timed_releases, 0);
        assert_eq!(q.released.necessary, 0);
        a.terminal_quantity = Some("0".into());
        assert!(Continuations::default()
            .update(TAPE, POLICY, &[a.clone()])
            .is_err());
        a.terminal_quantity = None;
        a.fills.clear();
        a.fill_receipt_order.clear();
        let mut unknown = Continuations::default();
        unknown.update(TAPE, POLICY, &[a.clone()]).unwrap();
        assert_eq!(
            profile(&unknown, 12).mark,
            Count {
                necessary: 0,
                possible: 1
            }
        );
        a.terminal_quantity = Some("0".into());
        let mut zero = Continuations::default();
        zero.update(TAPE, POLICY, &[a]).unwrap();
        assert_eq!(profile(&zero, 12).mark.possible, 0);
    }
}
