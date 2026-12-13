//! Invert the priced intervention, changing one native limit at a time.
//! Each quote is a conditional requirement. A new issuance must establish
//! depth, eligibility, charges, completion and recovery at that limit.
use super::*;
use crate::economic::{physical_threshold, NativeBinding};
use proposer::growth::outer::frontier::At;
use proposer::qmath::q_div;

struct Axis<'a> {
    envelope: &'a Envelope,
    leg: &'a Instruction,
    ordinal: usize,
    order: &'a crate::economic::NativeOrder,
    terms: &'a ResolvedVenueTerms,
    pool: usize,
    gross: &'a Q,
    side: Side,
    grid: crate::economic::PriceLattice,
}

struct Point {
    limit: Q,
    debit: Q,
    result: Result<(Q, Q), &'static str>,
}
impl Point {
    fn passes(&self) -> bool {
        matches!(&self.result, Ok((absolute, paired))
            if absolute.is_positive() && paired.is_positive())
    }
    fn receipt(&self) -> Value {
        let mut row = json!({"limit":qs(&self.limit),"maximum_debit":qs(&self.debit)});
        match &self.result {
            Ok((a, p)) => {
                row["positive_lower"] = json!(qs(a));
                row["relative_lower"] = json!(qs(p));
            }
            Err(why) => row["refused"] = json!(why),
        }
        row
    }
}

impl Axis<'_> {
    fn debit(&self, quantity: &Q, limit: &Q) -> Result<Q, String> {
        if quantity.is_zero() {
            return Ok(Q::zero());
        }
        let mode = LimitMode::parse(&self.leg.condition)?;
        if quantity == &self.leg.quantity {
            order_debit(self.terms, self.side, quantity, limit, mode)
        } else {
            crate::economic::claim_partition(self.terms, self.side, quantity, limit, mode)
        }
    }

    /// What this leg loses in a grade's unfilled row at a limit and the
    /// reservation that limit takes: the same order rule the envelope used.
    fn unfilled_loss(&self, grade: usize, limit: &Q, reserve: &Q) -> Result<Q, String> {
        let unit = self
            .envelope
            .units
            .get(grade)
            .and_then(|legs| legs.get(self.ordinal))
            .ok_or("foreign unfilled row")?;
        let credit =
            incomplete_credit(self.leg, self.order, unit, self.envelope.several, (limit, reserve))?;
        Ok(reserve.sub(&credit))
    }

    /// Keep the same law across grades and arms. Every recovered partial
    /// has its OWN price-dependent debit; returning a pro-rata fraction
    /// of the full debit would erase minimum charges and fee rounding.
    /// The unfilled row moves by the change in what the order rule leaves.
    fn reprice(&self, limit: &Q, cap: &Q, gross: &Q, mass: &Q) -> Result<At, String> {
        let width = self.envelope.quantities.len();
        let mut adjustments = Vec::new();
        for quantities in &self.envelope.quantities {
            let q = match quantities {
                Some(v) => v.get(self.ordinal).ok_or("foreign price coordinate")?,
                None => &self.leg.quantity,
            };
            let old = self.debit(q, &self.leg.limit)?.min(&self.leg.maximum_debit);
            let new = self.debit(q, limit)?.min(cap);
            adjustments.push(old.sub(&new));
        }

        let mut model = self.envelope.model.clone();
        let original = &self.envelope.model.states;
        let k = self.pool;
        let opening = &original[0].pools[k].opening_cash;
        let mut next = model
            .actions
            .iter()
            .flat_map(|a| &a.outcomes)
            .flat_map(|o| &o.pool_paths)
            .flat_map(|p| &p.postings)
            .map(|p| p.occurrence.id)
            .fold(0, u64::max);
        for (index, outcome) in model.actions[1].outcomes.iter_mut().enumerate() {
            let old = &original[outcome.next_state].pools[k].opening_cash;
            let adjustment = if index % width == 0 {
                let grade = index / width;
                self.unfilled_loss(grade, &self.leg.limit, &self.leg.maximum_debit)?
                    .sub(&self.unfilled_loss(grade, limit, cap)?)
            } else {
                adjustments[index % width].clone()
            };
            let cash = old.add(&adjustment);
            let credit = checked(remaining_commitment(&cash, &opening.sub(gross)))?;
            let path = &mut outcome.pool_paths[k];
            path.postings.clear();
            for amount in [gross.neg(), credit] {
                if amount.is_zero() {
                    continue;
                }
                next = next.checked_add(1).ok_or("inverse occurrence overflow")?;
                path.postings.push(posting(
                    next,
                    vec![amount.clone()],
                    ScalarExpr::Input { name: 0 },
                    amount,
                ));
            }
            path.maintenance = vec![Q::zero(); path.postings.len() + 1];
            model.states[outcome.next_state].pools[k].opening_cash = cash;
        }
        let query = Query {
            model: &model,
            ..self.envelope.query()
        };
        query.reprice(mass).map_err(|e| e.to_string())
    }

    fn point(&self, index: &Q, at: &At) -> Result<Point, String> {
        let limit = index.mul(&self.terms.price_tick.to_q());
        let debit = self.debit(&self.leg.quantity, &limit)?;
        let gross = checked(remaining_commitment(self.gross, &self.leg.maximum_debit))?.add(&debit);
        let state = &self.envelope.model.states[0];
        let spare = state.pools[self.pool].opening_cash.sub(&gross);
        let result = if spare.is_negative() {
            Err("insufficient cash in assigned pool")
        } else if spare.is_zero() && {
            // Every grade retains the unresolved debit, including grades
            // of mass zero. The first outcome is that path by construction.
            let unresolved = &self.envelope.model.actions[1].outcomes[0];
            let closing = &self.envelope.model.states[unresolved.next_state];
            closing
                .pools
                .iter()
                .enumerate()
                .all(|(k, p)| k == self.pool || p.opening_cash.is_zero())
        } {
            Err("unresolved outcome exhausts wealth")
        } else if limit == self.leg.limit {
            if debit != self.leg.maximum_debit {
                return Err("current and inverse partition charges disagree".into());
            }
            Ok((at.positive_lower.clone(), at.relative_lower.clone()))
        } else {
            let next = self.reprice(&limit, &debit, &gross, &at.mass)?;
            Ok((next.positive_lower, next.relative_lower))
        };
        Ok(Point {
            limit,
            debit,
            result,
        })
    }

    /// On the native tick lattice, worsening the limit cannot lower the
    /// checked debit. Each role respects the partition Lipschitz condition.
    /// Min over restricted laws preserves the ordering. Report adjacent
    /// prices, including an explicit missing side at a grid endpoint.
    fn boundary(&self, at: &At) -> Result<Value, String> {
        let (good, bad) = self.grid.boundary(self.side, |index| {
            let point = self.point(index, at)?;
            Ok((point.passes(), point))
        })?;
        Ok(
            json!({"leg":self.ordinal, "pool":self.leg.pool_id, "buy":self.leg.buy,
            "current_limit":qs(&self.leg.limit),"tick":qs(&self.terms.price_tick.to_q()),
            "last_strict":good.as_ref().map(Point::receipt),
            "first_non_strict_or_unfunded":bad.as_ref().map(Point::receipt)}),
        )
    }
}

impl Envelope {
    pub(crate) fn price_limits(
        &self,
        input: &EconomicInput,
        program: &Program,
        economics: &Economics,
        at: &At,
    ) -> Result<Value, String> {
        if at.mass.is_zero() && self.law.restrictions.is_empty() {
            // In every grade we can put all mass on the unresolved branch.
            // No purchase price with nonnegative reserve can beat cash.
            return Ok(json!({"completion_lower":"0","seconds":qs(&at.elapsed),
                "witness":"every grade can remain unresolved; zero debit can at best tie cash"}));
        }
        let mut rows = Vec::new();
        for (ordinal, leg) in program.instructions.iter().enumerate() {
            let order = input
                .orders
                .iter()
                .find(|o| o.id == leg.native_id && o.pool_id == leg.pool_id)
                .ok_or("unbound inverse price")?;
            let pool = self.model.states[0]
                .pools
                .iter()
                .position(|p| p.pool_id == leg.pool_id)
                .ok_or("unbound inverse pool")?;
            let t = &order.terms;
            if let NativeBinding::Delivery(delivery) = &order.binding {
                rows.push(json!({"leg":ordinal,"physical":physical_threshold(
                    t, &delivery.exchange, order.side, &leg.quantity, &leg.limit, &self.opportunity, LimitMode::parse(&leg.condition)?,
                )?}));
                continue;
            }
            let cash = &self.model.states[0].pools[pool].opening_cash;
            let grid = crate::economic::price_lattice(t, &leg.quantity, &leg.limit, cash)?;
            let axis = Axis {
                envelope: self,
                leg,
                ordinal,
                order,
                terms: t,
                pool,
                gross: &economics.prefix.reserve[pool],
                side: order.side,
                grid,
            };
            rows.push(axis.boundary(at)?);
        }
        Ok(
            json!({"completion_lower":qs(&at.mass),"seconds":qs(&at.elapsed),"orders":rows,
            "scope":"conditional native price lattice through collateral or a principal-only rejection witness, one limit at a time with fixed quantity, settlement and execution law. Each changed price requires fresh book and transfer evidence."}),
        )
    }
}

impl Economics {
    pub(crate) fn recovery(&self, at: &At, competing: &Q) -> Result<Value, String> {
        let gain = at.positive_lower.mul(&at.elapsed);
        let paired = at.relative_lower.mul(&at.elapsed);
        let mut result = json!({"evidence_through_seconds":qs(&at.elapsed),"peak_cash_draw":qs(&self.prefix.cash_draw),
            "log_growth_lower":qs(&gain),"log_growth_vs_hold_lower":qs(&paired),
            "competing_rate":qs(competing),
            "scope":"fixed terminal credits, costs and completion evidence. A new clock requires evidence for that clock."});
        if !paired.is_positive() || !gain.is_positive() {
            result["status"] = json!("changing elapsed time alone cannot establish improvement");
        } else if competing.is_positive() {
            let threshold = q_div(&gain, competing).map_err(|e| e.to_string())?;
            result["seconds_strictly_below"] = json!(qs(&threshold));
        } else {
            result["status"] =
                json!("strict improvement for any finite positive time under fixed endpoints");
        }
        Ok(result)
    }
}
