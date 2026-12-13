//! Observe each registered clock at the first committed tape prefix that
//! reaches it. A later book is not evidence about an earlier decision.
use super::{Route, Signal};
use crate::execution::ReceiptTime;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
struct Due {
    signals: BTreeSet<Signal>,
    // The union of command windows sharing this left endpoint.
    until: Option<u64>,
}

struct Sample {
    receipt: ReceiptTime,
    // An absent key is a measured mismatch. Missing source authority
    // cannot remove an adverse history from consideration.
    evidence: BTreeMap<Signal, Result<u64, String>>,
}
pub(super) type Witnesses = Vec<(ReceiptTime, Vec<u64>)>;

#[derive(Default)]
pub(super) struct Calendar {
    // Absolute monotonic time and immutable policy decision.
    pending: BTreeMap<(u64, u64), Due>,
    sampled: BTreeMap<(u64, u64), Sample>,
}

impl Calendar {
    pub(super) fn schedule(&mut self, id: u64, start: u64, routes: &[Route]) -> Result<(), String> {
        let key = |offset| {
            start
                .checked_add(offset)
                .map(|t| (t, id))
                .ok_or("continuation clock overflow")
        };
        let mut additions: BTreeMap<_, Due> = BTreeMap::new();
        for route in routes {
            for (clock, signals) in &route.signals {
                if *clock >= route.at {
                    return Err("successor depends on a future observation".into());
                }
                additions
                    .entry(key(clock.0)?)
                    .or_default()
                    .signals
                    .extend(signals.iter().cloned());
            }
            if !route.commands.is_empty() {
                let due = key(route.at.0)?;
                let end = key(route.before)?;
                if due >= end {
                    return Err("no physical time to activate the registered command".into());
                }
                let window = additions.entry(due).or_default();
                window.until = window.until.max(Some(end.0));
                // Keep a witness that a subsequent regressing receipt
                // cannot reopen this window.
                additions.entry(end).or_default();
            }
        }
        self.pending.extend(additions);
        Ok(())
    }

    pub(super) fn interrupt(&mut self) {
        self.pending.clear();
    }

    pub(super) fn pending_blocks(&self, through: u64) -> bool {
        self.pending
            .first_key_value()
            .is_some_and(|(&(t, _), _)| t <= through)
    }

    pub(super) fn observe(
        &mut self,
        receipt: ReceiptTime,
        mut source: impl FnMut(u64, &Signal) -> Result<Option<u64>, String>,
    ) -> bool {
        let mut wake = false;
        while self.pending_blocks(receipt.prefix_monotonic_ns) {
            let (key, due) = self.pending.pop_first().expect("due receipt");
            wake |= due
                .until
                .is_some_and(|end| receipt.prefix_monotonic_ns < end);
            let mut evidence = BTreeMap::new();
            for signal in due.signals {
                if let Some(measured) = source(key.1, &signal).transpose() {
                    let seq = measured.and_then(|seq| {
                        (key.1 < seq && seq <= receipt.seq)
                            .then_some(seq)
                            .ok_or_else(|| {
                                "reply outside the registered evidence prefix".to_string()
                            })
                    });
                    evidence.insert(signal, seq);
                }
            }
            self.sampled.insert(key, Sample { receipt, evidence });
        }
        wake
    }

    fn sample(&self, id: u64, t: u64, cut: u64) -> Option<&Sample> {
        self.sampled.get(&(t, id)).filter(|s| s.receipt.seq < cut)
    }

    pub(super) fn open(&self, id: u64, start: u64, route: &Route, cut: u64) -> bool {
        self.sample(id, start + route.at.0, cut).is_some()
            && self.sample(id, start + route.before, cut).is_none()
    }

    /// A sequence number in the registered law can break a clock tie
    /// only when the received evidence also establishes that order.
    pub(super) fn witnesses(
        &self,
        id: u64,
        start: u64,
        route: &Route,
        cut: u64,
    ) -> Result<Option<Witnesses>, String> {
        let mut receipts = Vec::new();
        let mut previous = None;
        let mut missing = None;
        for (clock, signals) in &route.signals {
            let Some(sample) = self.sample(id, start + clock.0, cut) else {
                return Ok(None);
            };
            let mut sources = Vec::new();
            for signal in signals {
                match sample.evidence.get(signal) {
                    None => return Ok(None),
                    Some(Ok(seq)) => sources.push(*seq),
                    Some(Err(reason)) => missing = Some(reason),
                }
            }
            if missing.is_some() {
                continue;
            }
            if let Some((t, prior)) = previous {
                if t == clock.0 && sources.iter().any(|&at| at <= prior) {
                    return Err("unproved same-clock report sequence".into());
                }
            }
            previous = Some((
                clock.0,
                *sources.iter().max().ok_or("empty response clock")?,
            ));
            receipts.push((sample.receipt, sources));
        }
        match missing {
            Some(reason) => Err(reason.clone()),
            None => Ok(Some(receipts)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{depth, qs, scoped_key, Side, Transition};
    use super::*;
    use crate::economic::shadow::tests::{append, public_payload, recorded_market};
    use serde_json::json;

    #[test]
    fn policy_samples_the_first_prefix_even_on_unrelated_traffic() -> Result<(), String> {
        let run = |interrupt: bool| {
            let (mut fold, input, _) = recorded_market();
            let order = &input.orders[0];
            let view = fold.view();
            let start = view.last_stamp().unwrap().monotonic_ns;
            let market = view
                .execution_book(&order.origin, &order.listing, &view.current_utc().unwrap())
                .unwrap();
            let (price, size) = market.touch(Side::Sell).unwrap();
            let cut = market.authority.cut;
            let policy = cut - 2;
            let before = cut - 1;
            let measure = |view: &view::View, wal| {
                depth(
                    view,
                    &order.origin,
                    &order.listing,
                    wal,
                    false,
                    &qs(&price),
                    &qs(&size),
                )
            };
            assert_eq!(measure(view, before)?, Some(cut));
            assert!(measure(view, cut).is_err());
            let signal = Signal {
                subject: json!([order.origin, scoped_key(order.listing.id())]).to_string(),
                event: Transition::Depth {
                    buy: false,
                    price: qs(&price),
                    quantity: qs(&size),
                },
                fill: None,
            };
            let route = Route {
                state: 1,
                at: (2, None),
                before: 4,
                signals: vec![((1, None), vec![signal.clone()])],
                prior: vec![],
                commands: vec![(order.id.clone(), Transition::CancelRequested)],
                change: None,
            };
            let mut calendar = Calendar::default();
            assert!(calendar
                .schedule(policy, u64::MAX - 2, std::slice::from_ref(&route))
                .is_err());
            assert!(!calendar.pending_blocks(u64::MAX));
            calendar.schedule(policy, start, std::slice::from_ref(&route))?;
            assert!(!calendar.pending_blocks(start));
            assert!(calendar.pending_blocks(start + 1));
            let mut samples = Vec::new();
            for k in 1..=4 {
                let seq = append(
                    &mut fold,
                    "coinbase",
                    "rest/product",
                    "",
                    public_payload("coinbase/rest_product_spot.json"),
                );
                let view = fold.view();
                let stamp = view.last_stamp().unwrap();
                assert_eq!(stamp.monotonic_ns, start + k);
                let now = ReceiptTime {
                    seq,
                    run: Some(0),
                    wall_ns: stamp.wall_ns,
                    monotonic_ns: stamp.monotonic_ns,
                    prefix_monotonic_ns: stamp.monotonic_ns,
                };
                if k == 2 && interrupt {
                    calendar.interrupt();
                }
                let wake = calendar.observe(now, |id, target| {
                    assert!(target == &signal);
                    assert_eq!((id, k), (policy, 1));
                    measure(view, before)
                });
                assert_eq!(wake, k == 2 && !interrupt);
                let seen = calendar.witnesses(policy, start, &route, seq + 1)?.unwrap();
                if k == 1 {
                    assert!(calendar.witnesses(policy, start, &route, seq)?.is_none());
                    assert_eq!(seen, vec![(now, vec![cut])]);
                }
                assert_eq!(
                    calendar.open(policy, start, &route, seq + 1),
                    (2..4).contains(&k) && !interrupt
                );
                samples.push(seen);
            }
            assert!(samples.windows(2).all(|s| s[0] == s[1]));
            assert!(!calendar.pending_blocks(u64::MAX));
            Ok::<_, String>(samples)
        };
        let opening = run(false)?;
        assert_eq!(run(false)?, opening);
        assert_eq!(run(true)?, opening);
        Ok(())
    }
}
