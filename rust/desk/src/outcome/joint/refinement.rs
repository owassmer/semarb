//! The first funded comparison remains usable while its global bound is
//! tightened. A better result can wake pricing, never issue an order.
use super::{fast, Arc, AtomicBool, Cmp, Comparison, Decision, FundingState, Goal, Instant, Ordering, Tier};
use std::sync::Mutex;

#[derive(Default)]
pub(super) struct Work {
    ready: AtomicBool,
    lane: Mutex<Lane>,
}

#[derive(Default)]
struct Lane {
    running: bool,
    next: Option<(Arc<Comparison>, Instant)>,
}

impl Comparison {
    fn open(&self) -> bool {
        self.goal == Goal::Publish && self.refined.get().is_none()
            && !self.superseded.load(Ordering::Acquire)
            && self.decision.portfolio_upper.as_ref().zip(self.decision.same_law_lower.as_ref())
                .is_some_and(|(upper, lower)| upper.sub(lower).compare(&self.precision) == Cmp::Greater)
    }

    fn improves(&self, next: &Decision) -> bool {
        if self.decision.tier == Some(Tier::CertifiedSurplus) && next.tier != self.decision.tier {
            return false;
        }
        let Some((new, old)) = next.same_law_lower.as_ref().zip(self.decision.same_law_lower.as_ref())
            else { return false };
        new.compare(old) == Cmp::Greater || (new == old &&
            next.portfolio_upper.as_ref().zip(self.decision.portfolio_upper.as_ref())
                .is_some_and(|(a, b)| a.compare(b) == Cmp::Less))
    }
}

pub struct Refinement {
    work: Arc<Work>,
    answer: Arc<Comparison>,
    end: Instant,
}

impl FundingState {
    /// Freeze only the certified mathematical inputs. Retaining a pricing
    /// closure would also retain every unselected menu and market snapshot.
    pub fn refinement(&self, end: Instant) -> Result<Option<Refinement>, String> {
        let current = self.comparison.lock().map_err(|_| "comparison state poisoned")?.clone();
        Ok(current.filter(|p| p.open() && Instant::now() < end)
            .map(|answer| Refinement { work: self.improvement.clone(), answer, end }))
    }

    /// The next read rechecks the certificate against current evidence.
    pub fn take_improvement(&self) -> bool {
        self.improvement.ready.swap(false, Ordering::AcqRel)
    }
}

impl Refinement {
    /// Called after the detached valuation owner has handed off its answer.
    /// At most one refinement runs and only the newest is queued.
    pub fn run(self) -> Result<(), String> {
        let Self { work, answer, end } = self;
        if !answer.open() || Instant::now() >= end {
            return Ok(());
        }
        let lane = || work.lane.lock().map_err(|_| "refinement state poisoned");
        {
            let mut state = lane()?;
            if state.running {
                state.next = Some((answer, end));
                return Ok(());
            }
            state.running = true;
        }
        let mut job = (answer, end);
        loop {
            let (proof, deadline) = job;
            let mut failure = None;
            if proof.open() && Instant::now() < deadline {
                let result = proposer::factored::with_interrupt(Some(proof.superseded.clone()), || {
                    fast::refine(&proof, deadline)
                });
                match result {
                    Ok(Some(better)) if !proof.superseded.load(Ordering::Acquire) => {
                        let improved = proof.improves(&better);
                        let _ = proof.refined.set(improved.then_some(better));
                        if improved {
                            work.ready.store(true, Ordering::Release);
                        }
                    }
                    Err(reason) => failure = Some(reason),
                    Ok(_) => {}
                }
            }
            let mut state = lane()?;
            if let Some(reason) = failure {
                state.running = false;
                state.next = None;
                return Err(reason);
            }
            let Some(next) = state.next.take() else {
                state.running = false;
                return Ok(());
            };
            job = next;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::{
        joint::{LawBook, PricingCut, SearchBudget},
        menu::Scoped,
        sleeve::SleeveLedger,
        tests::decision::{edge, one_take},
    };
    use std::{collections::BTreeMap, time::Duration};

    #[test]
    fn published_orders_remain_available_and_refinement_replays_on_the_same_funding() {
        let (menu, funds, leg) = one_take(10);
        let evidence = edge(&leg);
        let laws = LawBook::new(&evidence.laws, &[]);
        let state = FundingState::default();
        let price = |scoped: &Scoped, history: &FundingState, replay: bool| {
            let budget = SearchBudget {
                duration: (!replay).then_some(Duration::from_secs(60)),
                replay_refined: replay,
                ..Default::default()
            };
            PricingCut::for_family(scoped, &funds, &laws, &[]).maintain(history)
                .price_until(&laws, &BTreeMap::new(), Goal::Publish, &SleeveLedger::new(), None, budget)
                .unwrap()
        };
        let first = price(&menu, &state, false);
        assert!(first.decision.tier == Some(Tier::CredalGrowth));
        assert!(state.refinement(Instant::now()).unwrap().is_none());
        // Give the recorded market a conservative open upper bound even
        // when the initial solve already closed the one-ticket gap.
        let loosen = |history: &FundingState| {
            let mut guard = history.comparison.lock().unwrap();
            let answer = Arc::get_mut(guard.as_mut().unwrap()).unwrap();
            let upper = answer.decision.portfolio_upper.as_mut().unwrap();
            *upper = upper.add(&exact::num::Q::one());
        };
        loosen(&state);
        let end = Instant::now() + Duration::from_secs(60);
        let pending = state.refinement(end).unwrap().unwrap();
        let still = price(&menu, &state, false);
        assert!(!still.refined && Arc::ptr_eq(&first.decision.units, &still.decision.units));
        pending.run().unwrap();
        assert!(state.take_improvement() && !state.take_improvement());
        let warm = price(&menu, &state, false);
        let replay = price(&menu, &FundingState::default(), true);
        assert!(warm.refined && replay.refined);
        assert!(warm.decision.units == replay.decision.units);
        assert!(warm.decision.prices == replay.decision.prices);
        assert!(warm.decision.same_law_lower == replay.decision.same_law_lower);
        assert!(warm.decision.portfolio_upper == replay.decision.portfolio_upper);
        assert!(state.refinement(end).unwrap().is_none());

        let other = FundingState::default();
        price(&menu, &other, false);
        loosen(&other);
        let stale = other.refinement(end).unwrap().unwrap();
        let (smaller, _, _) = one_take(5);
        let changed = price(&smaller, &other, false);
        assert!(!changed.refined);
        assert!(stale.answer.superseded.load(Ordering::Acquire));
        stale.run().unwrap();
        assert!(!other.take_improvement());
        let fresh = price(&smaller, &FundingState::default(), false);
        assert!(fresh.decision.units == changed.decision.units);
        assert!(fresh.decision.same_law_lower == changed.decision.same_law_lower);
    }
}
