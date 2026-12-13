//! Optimize a chain of recoveries on whole lots. Every limit on one
//! book is an alternative use of its cumulative depth. At a fixed pivot
//! size, the cheapest preceding chain and largest following chain are
//! independently attainable because the physical resources are disjoint.
use super::*;
use crate::qmath::{q_cmp, q_lt};

pub(super) struct Leg {
    pub levels: Vec<Offer>,
    pub strict: bool,
}

pub(super) struct Allocation {
    pub orders: Vec<usize>,
    pub sizing: Sizing,
}

impl Leg {
    fn through(&self, cap: Option<&Q>, limit: &Conversion) -> Option<Movement> {
        let m = match cap {
            None => limit.at(&limit.lots.last),
            Some(amount) if self.strict => limit.below(amount),
            Some(amount) => limit.through(amount),
        };
        match m {
            Opt::Some { value } => Some(value),
            Opt::None => None,
        }
    }

    fn require(&self, target: &Q, limit: &Conversion, strict: bool) -> Option<Movement> {
        let m = if strict {
            limit.above(target)
        } else {
            limit.require(target)
        };
        match m {
            Opt::Some { value } => Some(value),
            Opt::None => None,
        }
    }

    fn maximum(&self, cap: Option<&Q>) -> Option<(usize, Movement)> {
        let mut best: Option<(usize, Movement)> = None;
        for offer in &self.levels {
            if let Some(m) = self.through(cap, &offer.exchange) {
                if best
                    .as_ref()
                    .is_none_or(|(_, b)| q_gt(&m.delivered, &b.delivered))
                {
                    best = Some((offer.id, m));
                }
            }
        }
        best
    }

    fn minimum(&self, target: &Q, strict: bool) -> Option<(usize, Movement)> {
        let mut best: Option<(usize, Movement)> = None;
        for offer in &self.levels {
            if let Some(m) = self.require(target, &offer.exchange, strict) {
                if best.as_ref().is_none_or(|(_, b)| q_lt(&m.paid, &b.paid)) {
                    best = Some((offer.id, m));
                }
            }
        }
        best
    }
}

struct Pivot<'a> {
    index: usize,
    before: &'a [Leg],
    after: &'a [Leg],
    levels: Vec<(&'a Offer, Q, Q)>,
    choices: Q,
}

fn pivot<'a>(legs: &'a [Leg], available: Option<&Q>) -> Option<Pivot<'a>> {
    let mut cap = available.cloned();
    let mut opening = Vec::with_capacity(legs.len());
    for leg in legs {
        let credit = leg.maximum(cap.as_ref())?.1.delivered;
        opening.push(cap);
        cap = Some(credit);
    }
    let mut required = Q::zero();
    let mut strict = false;
    let mut best: Option<Pivot<'_>> = None;
    for (i, leg) in legs.iter().enumerate().rev() {
        let mut ranges = Vec::new();
        let mut choices = Q::zero();
        for offer in &leg.levels {
            let Some(lo) = leg.require(&required, &offer.exchange, strict) else {
                continue;
            };
            let Some(hi) = leg.through(opening[i].as_ref(), &offer.exchange) else {
                continue;
            };
            if !q_gt(&lo.lots, &hi.lots) {
                choices = choices.add(&hi.lots.sub(&lo.lots).add(&Q::one()));
                ranges.push((offer, lo.lots, hi.lots));
            }
        }
        if ranges.is_empty() {
            return None;
        }
        if best.as_ref().is_none_or(|p| q_lt(&choices, &p.choices)) {
            best = Some(Pivot {
                index: i,
                before: &legs[..i],
                after: &legs[i + 1..],
                levels: ranges,
                choices,
            });
        }
        required = leg.minimum(&required, strict)?.1.paid;
        strict = leg.strict;
    }
    best
}

impl Pivot<'_> {
    fn at(&self, offer: &Offer, lots: &Q, strict: bool) -> Result<Allocation> {
        let Opt::Some { value: mid } = offer.exchange.at(lots) else {
            return Err(invalid("illegal pivot lot"));
        };
        let mut orders = vec![offer.id];
        let mut steps = vec![mid];
        let mut open = strict;
        for leg in self.before.iter().rev() {
            let payment = &steps.last().ok_or_else(|| invalid("missing pivot"))?.paid;
            let (id, m) = leg
                .minimum(payment, open)
                .ok_or_else(|| invalid("infeasible preceding order"))?;
            steps.push(m);
            orders.push(id);
            open = leg.strict;
        }
        steps.reverse();
        orders.reverse();
        for leg in self.after {
            let cash = &steps
                .last()
                .ok_or_else(|| invalid("missing pivot"))?
                .delivered;
            let (id, m) = leg
                .maximum(Some(cash))
                .ok_or_else(|| invalid("infeasible subsequent order"))?;
            steps.push(m);
            orders.push(id);
        }
        let gain = steps
            .last()
            .ok_or_else(|| invalid("missing final delivery"))?
            .delivered
            .sub(&steps[0].paid);
        Ok(Allocation {
            orders,
            sizing: Sizing { steps, gain },
        })
    }
}

/// Funding is monotone on the two sides of the pivot. On [lo, hi]
/// the output at hi minus the cost at lo is an upper bound. Removing
/// all lot, capacity and minimum constraints gives a second bound.
pub(super) fn size(
    legs: &[Leg],
    available: Option<&Q>,
    displacement: &Q,
    first_hit: bool,
) -> Result<Option<Allocation>> {
    let Some(p) = pivot(legs, available) else {
        return Ok(None);
    };
    let mut prefix = Q::one();
    let mut suffix = Q::one();
    for (i, leg) in legs.iter().enumerate() {
        let head = &leg.levels[0].exchange;
        let rate = q_div(&head.receive.to_q(), &head.spend.to_q())?;
        match i.cmp(&p.index) {
            std::cmp::Ordering::Less => prefix = prefix.mul(&rate),
            std::cmp::Ordering::Greater => suffix = suffix.mul(&rate),
            std::cmp::Ordering::Equal => {}
        }
    }
    let mut floor = displacement.clone();
    let mut best = None;
    let half = q_div(&Q::one(), &Q::from_u64(2))?;
    for (offer, first, last) in &p.levels {
        let unit = offer
            .exchange
            .receive
            .to_q()
            .mul(&suffix)
            .sub(&q_div(&offer.exchange.spend.to_q(), &prefix)?);
        if !unit.is_positive() {
            break;
        }
        let mut pending = vec![(first.clone(), last.clone())];
        while let Some((lo, hi)) = pending.pop() {
            if !q_gt(&unit.mul(&hi), &floor) {
                continue;
            }
            let end = p.at(offer, &hi, legs[p.index].strict)?;
            let credit = end.sizing.steps[legs.len() - 1].delivered.clone();
            if q_gt(&end.sizing.gain, &floor) {
                if first_hit {
                    return Ok(Some(end));
                }
                floor = end.sizing.gain.clone();
                best = Some(end);
            }
            if lo == hi || !q_gt(&unit.mul(&hi), &floor) {
                continue;
            }
            let start = p.at(offer, &lo, legs[p.index].strict)?;
            let ceiling = credit.sub(&start.sizing.steps[0].paid);
            if q_gt(&start.sizing.gain, &floor) {
                if first_hit {
                    return Ok(Some(start));
                }
                floor = start.sizing.gain.clone();
                best = Some(start);
            }
            if !q_gt(&ceiling, &floor) {
                continue;
            }
            let mid = Rounding::Down.apply(&PosQ::one(), &lo.add(&hi).mul(&half));
            if q_lt(&lo, &mid) {
                pending.push((lo.add(&Q::one()), mid.clone()));
            }
            let next = mid.add(&Q::one());
            if q_cmp(&next, &hi).is_lt() {
                pending.push((next, hi.sub(&Q::one())));
            }
        }
    }
    Ok(best)
}
