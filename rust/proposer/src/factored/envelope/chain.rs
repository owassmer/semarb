//! A structured initial basis for the outer approximation. Try a chain of nested
//! marginal events ordered by mass. Neither co-occurrence nor extremality is
//! assumed: verify the law, price all omitted worlds and check the global gap.
use super::*;
use exact::num::Cmp;

#[derive(Clone)]
struct Change {
    scope: usize,
    leg: usize,
    row: usize,
    probability: Q,
}

pub(super) struct Chain {
    points: Vec<FactoredPoint>,
    law: Vec<Q>,
    changes: Vec<Change>,
    start: FactoredPoint,
}

impl Chain {
    pub(super) fn propose(d: &FactoredDomain) -> Result<Option<Self>> {
        check_deadline()?;
        let mut start = poorest(d, &vec![Q::one(); d.columns]);
        let mut changes = Vec::new();
        for (s, scope) in d.scopes.iter().enumerate() {
            check_deadline()?;
            let w = start.worlds[s];
            let mut candidates = vec![None; scope.legs.len()];
            for term in &scope.terms {
                if term.world != w {
                    continue;
                }
                let [i] = term.legs.as_slice() else {
                    continue;
                };
                let loss = start.fills[s][*i];
                if term.coefficient.abs() != Q::one() || term.coefficient.is_negative() != loss {
                    continue;
                }
                let probability = if loss {
                    Q::one().add(&d.bounds[term.row])
                } else {
                    d.bounds[term.row].clone()
                };
                if probability.is_negative() || q_lt(&Q::one(), &probability) {
                    continue;
                }
                let slot: &mut Option<Change> = &mut candidates[*i];
                if slot
                    .as_ref()
                    .is_none_or(|c| q_lt(&c.probability, &probability))
                {
                    *slot = Some(Change {
                        scope: s,
                        leg: *i,
                        row: term.row,
                        probability,
                    });
                }
            }
            changes.extend(candidates.into_iter().flatten());
        }
        changes.sort_by(|a, b| crate::qmath::q_cmp(&b.probability, &a.probability));
        let mut points = Vec::new();
        let mut law = Vec::new();
        let initial = start.clone();
        let mut left = Q::one();
        for c in &changes {
            check_deadline()?;
            if left != c.probability {
                law.push(left.sub(&c.probability));
                points.push(start.clone());
                left = c.probability.clone();
            }
            start.fills[c.scope][c.leg] = !start.fills[c.scope][c.leg];
        }
        if left.is_positive() {
            points.push(start);
            law.push(left);
        }
        Ok(Some(Self {
            points,
            law,
            changes,
            start: initial,
        }))
    }

    // Difference in the lower log along two adjacent sets in the chain.
    // For submodular log of nonnegative increments these differences are
    // supporting prices. Reprice them against *all* admissible outcomes.
    fn witness(&self, d: &FactoredDomain, x: &[Q], terms: u64) -> Result<Option<WorstCase>> {
        let (lo, hi) = wealth_range(d, x);
        if !lo.is_positive() {
            return Ok(None);
        }
        let Ok(upper) =
            verdict_to_result(check_factored_upper(d, x, &self.points, &self.law, terms))
        else {
            return Ok(None);
        };
        let mut y = vec![Q::zero(); d.bounds.len()];
        let mut wealth = evaluate(d, x, &self.start)?.0;
        let mut last_log = lower_log(&wealth, terms)?;
        let mut knots = vec![lo.clone(), if lo == hi { lo.add(&lo) } else { hi }];
        // Tied events jump together. Split the value change at one common
        // secant slope; a per-bit slope would price unobserved intermediate
        // knots above the chord used by the verifier.
        for group in self.changes.chunk_by(|a, b| a.probability == b.probability) {
            check_deadline()?;
            let delta = |c: &Change| {
                let l = &d.scopes[c.scope].legs[c.leg];
                l.cash[self.start.worlds[c.scope]].abs().mul(&x[l.column])
            };
            let width = group.iter().map(delta).fold(Q::zero(), |a, b| a.add(&b));
            if width.is_zero() {
                continue;
            }
            knots.push(wealth.clone());
            wealth = wealth.add(&width);
            let log = lower_log(&wealth, terms)?;
            let slope = q_div(&log.sub(&last_log).max(&Q::zero()), &width)?;
            for c in group {
                y[c.row] = y[c.row].add(&slope.mul(&delta(c)));
            }
            last_log = log;
        }
        knots.push(wealth);
        knots.sort_by(crate::qmath::q_cmp);
        knots.dedup();
        let mut least: Option<Q> = None;
        for (a, b) in verdict_to_result(secants(&knots, terms))? {
            let (v, _) = price(d, x, &y, &a, &b)?;
            least = Some(match least {
                Some(prev) => prev.min(&v),
                None => v,
            });
        }
        let dual = FactoredDual {
            normalization: least.ok_or(ProposerError::EmptyWorldSet)?,
            rows: y,
            breakpoints: knots,
            log_terms: terms,
        };
        let lower = verdict_to_result(exact::factored::check_factored_lower(d, x, &dual))?;
        Ok(Some(WorstCase {
            lower,
            dual,
            support: self.points.clone(),
            law: self.law.clone(),
            upper,
        }))
    }

    /// Maximize the common law's tangent over the actual coupled resource rows.
    /// Its optimum is an upper bound for the entire portfolio, even if this
    /// particular law is not the least favorable one for the next proposal.
    fn supporting_plane(
        &self,
        p: &FactoredProblem,
        x: &[Q],
        upper: &[Q],
    ) -> Result<(Vec<Q>, Vec<Q>, Q)> {
        let d = &p.domain;
        let mut gradient = vec![Q::zero(); d.columns];
        for (world, mass) in self.points.iter().zip(&self.law) {
            check_deadline()?;
            let weight = q_div(mass, &evaluate(d, x, world)?.0)?;
            for (g, v) in gradient.iter_mut().zip(cash(d, world)) {
                *g = g.add(&weight.mul(&v));
            }
        }
        let (proposal, prices, value) = maximize(p, &gradient, upper)?;
        let gap = value.sub(&q_dot(&gradient, x)?);
        Ok((proposal, prices, gap))
    }

    pub(super) fn price_basis(
        &self,
        p: &FactoredProblem,
        hold: &[Q],
        upper: &[Q],
        tolerance: &Q,
        terms: u64,
    ) -> Result<Option<(WorstCase, Allocation)>> {
        let Some(incumbent) = self.witness(&p.domain, hold, terms)? else {
            return Ok(None);
        };
        if q_lt(tolerance, &incumbent.upper.sub(&incumbent.lower.lower)) {
            return Ok(None);
        }
        let (x, _, _) = self.supporting_plane(p, hold, upper)?;
        let Some(worst) = self.witness(&p.domain, &x, terms)? else {
            return Ok(None);
        };
        let (_, prices, excess) = self.supporting_plane(p, &x, upper)?;
        let bound = worst.upper.add(&excess).sub(&incumbent.lower.lower);
        let gain = if x == hold {
            Q::zero()
        } else {
            verdict_to_result(same_law_lower(&p.domain, &x, hold, &worst.dual))?
        };
        if bound.compare(&gain) == Cmp::Less || q_lt(tolerance, &bound.sub(&gain)) {
            return Ok(None);
        }
        let primal = hold_point(p, &x)?;
        verdict_to_result(check_sparse_primal(&p.portfolio_a, &p.portfolio_b, &primal))?;
        Ok(Some((
            incumbent,
            Allocation {
                units: x,
                worst,
                gain,
                upper: bound,
                prices,
                rounds: 1,
                generated: self.points.len(),
            },
        )))
    }
}
fn lower_log(x: &Q, terms: u64) -> Result<Q> {
    match log_interval(x, terms) {
        Opt::Some { value } => Ok(value.lower),
        Opt::None => Err(invalid("nonpositive support wealth")),
    }
}
