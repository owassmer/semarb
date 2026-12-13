//! Sharp completion inversion on an entire convex settlement hypothesis.
//! For a vertex mixture p and paid masses 0 ≤ xᵢ ≤ pᵢ, the greatest
//! completion compatible with losing is
//!
//!     max Σxᵢ  subject to  Σgᵢ xᵢ ≤ D.
//!
//! The unresolved deficit D includes any competing growth. For fixed p,
//! pay the lowest gains first. Across mixtures the attainable (cost,mass)
//! pairs are the convex hull of the corresponding vertex sets: split each
//! grade at its common conditional paid fraction. Thus the upper hull of
//! vertex prefixes is sufficient. The verifier instead checks a feasible
//! mixture and the supporting inequality at every vertex, without sorting.
use super::{q_cmp, q_div, ProposerError, Result, Surface, Q};
use exact::growth_certificate::probability_law;

#[derive(Clone, PartialEq, Eq)]
pub struct PaidPrefix {
    pub vertex: usize,
    /// Zero pays only grades with no credit. Positive indices include
    /// the first `steps` positive credit levels in the priced surface.
    pub steps: usize,
}

#[derive(Clone, PartialEq, Eq)]
pub struct CompletionCut {
    pub mass: Q,
    pub left: PaidPrefix,
    pub right: PaidPrefix,
    pub left_weight: Q,
    pub slope: Q,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Boundary {
    /// Optimistic cash logs give an attainable loss through this mass.
    pub lower: CompletionCut,
    /// Above this mass the outward-rounded log contrast is strictly positive.
    pub upper: CompletionCut,
}

struct Point {
    prefix: PaidPrefix,
    cost: Q,
    mass: Q,
}

struct Problem<'a> {
    vertices: &'a [Vec<Q>],
    levels: Vec<usize>,
    gains: Vec<Q>,
    deficit: Q,
}

fn invalid(reason: &str) -> ProposerError {
    ProposerError::InvalidInput(reason.into())
}

impl CompletionCut {
    /// Independent of bankroll scale. A nonpositive mean surplus at a
    /// feasible coupling rules out positive compound growth at every
    /// opening by Jensen. The arithmetic boundary is exact.
    pub fn mean(credits: &[Q], vertices: &[Vec<Q>], all_in_cost: &Q) -> Result<Self> {
        if all_in_cost.is_negative()
            || credits.is_empty()
            || credits.iter().any(Q::is_negative)
            || vertices.is_empty()
            || vertices
                .iter()
                .any(|v| v.len() != credits.len() || !probability_law(v))
        {
            return Err(invalid("invalid cash domain"));
        }
        let mut gains = credits.to_vec();
        gains.push(Q::zero());
        gains.sort_by(q_cmp);
        gains.dedup();
        let levels = credits
            .iter()
            .map(|x| {
                gains
                    .binary_search_by(|g| q_cmp(g, x))
                    .map_err(|_| invalid("missing grade"))
            })
            .collect::<Result<_>>()?;
        let problem = Problem {
            levels,
            vertices,
            gains,
            deficit: all_in_cost.clone(),
        };
        let cut = problem.solve()?;
        problem.verify(&cut)?;
        Ok(cut)
    }
}

impl Surface {
    fn problems<'a>(
        &self,
        credits: &[Q],
        vertices: &'a [Vec<Q>],
        hurdle_nats: &Q,
    ) -> Result<[Problem<'a>; 2]> {
        if hurdle_nats.is_negative()
            || vertices.is_empty()
            || vertices
                .iter()
                .any(|v| v.len() != credits.len() || !probability_law(v))
        {
            return Err(invalid("invalid settlement support or growth hurdle"));
        }
        let levels = credits
            .iter()
            .map(|cash| {
                if cash.is_zero() {
                    return Ok(0);
                }
                self.steps
                    .binary_search_by(|s| q_cmp(&s.credit, cash))
                    .map(|level| level + 1)
                    .map_err(|_| invalid("credit outside the priced surface"))
            })
            .collect::<Result<Vec<_>>>()?;
        let problem = |optimistic| {
            let mut total = Q::zero();
            let mut gains = vec![Q::zero()];
            for s in &self.steps {
                let part = if optimistic {
                    &s.increment.upper
                } else {
                    &s.increment.lower
                };
                total = total.add(part);
                gains.push(total.clone());
            }
            let deficit = if optimistic {
                &self.deficit.lower
            } else {
                &self.deficit.upper
            };
            Problem {
                vertices,
                levels: levels.clone(),
                gains,
                deficit: deficit.add(hurdle_nats),
            }
        };
        Ok([problem(true), problem(false)])
    }

    pub fn completion(
        &self,
        credits: &[Q],
        vertices: &[Vec<Q>],
        hurdle_nats: &Q,
    ) -> Result<Boundary> {
        let [best, worst] = self.problems(credits, vertices, hurdle_nats)?;
        let bracket = Boundary {
            lower: best.solve()?,
            upper: worst.solve()?,
        };
        bracket.check(&best, &worst)?;
        Ok(bracket)
    }

    pub fn verify_completion(
        &self,
        credits: &[Q],
        vertices: &[Vec<Q>],
        hurdle_nats: &Q,
        bracket: &Boundary,
    ) -> Result<()> {
        let [best, worst] = self.problems(credits, vertices, hurdle_nats)?;
        bracket.check(&best, &worst)
    }
}

impl Boundary {
    fn check(&self, best: &Problem<'_>, worst: &Problem<'_>) -> Result<()> {
        if self.lower.mass.sub(&self.upper.mass).is_positive() {
            return Err(invalid("inverted completion interval"));
        }
        best.verify(&self.lower)?;
        worst.verify(&self.upper)
    }
}

impl Problem<'_> {
    fn points(&self) -> Vec<Point> {
        let mut points = Vec::new();
        for (vertex, law) in self.vertices.iter().enumerate() {
            let mut totals = vec![Q::zero(); self.gains.len()];
            for (p, &level) in law.iter().zip(&self.levels) {
                totals[level] = totals[level].add(p);
            }
            let mut cost = Q::zero();
            let mut mass = Q::zero();
            for (steps, p) in totals.iter().enumerate() {
                if steps != 0 && p.is_zero() {
                    continue;
                }
                mass = mass.add(p);
                cost = cost.add(&p.mul(&self.gains[steps]));
                points.push(Point {
                    prefix: PaidPrefix { vertex, steps },
                    cost: cost.clone(),
                    mass: mass.clone(),
                });
            }
        }
        points
    }

    fn solve(&self) -> Result<CompletionCut> {
        let mut points = self.points();
        points.sort_by(|a, b| q_cmp(&a.cost, &b.cost).then_with(|| q_cmp(&b.mass, &a.mass)));
        let mut hull: Vec<Point> = Vec::new();
        for p in points {
            if hull
                .last()
                .is_some_and(|last| !p.mass.sub(&last.mass).is_positive())
            {
                continue;
            }
            while let [.., a, b] = hull.as_slice() {
                let prior = b.mass.sub(&a.mass).mul(&p.cost.sub(&b.cost));
                let next = p.mass.sub(&b.mass).mul(&b.cost.sub(&a.cost));
                if prior.sub(&next).is_positive() {
                    break;
                }
                hull.pop();
            }
            hull.push(p);
        }
        let split = hull.partition_point(|p| !p.cost.sub(&self.deficit).is_positive());
        let left = hull[..split]
            .last()
            .ok_or_else(|| invalid("no zero-cost completion"))?;
        let Some(right) = hull.get(split) else {
            return Ok(CompletionCut {
                mass: left.mass.clone(),
                left: left.prefix.clone(),
                right: left.prefix.clone(),
                left_weight: Q::one(),
                slope: Q::zero(),
            });
        };
        let width = right.cost.sub(&left.cost);
        let slope = q_div(&right.mass.sub(&left.mass), &width)?;
        Ok(CompletionCut {
            mass: left.mass.add(&slope.mul(&self.deficit.sub(&left.cost))),
            left: left.prefix.clone(),
            right: right.prefix.clone(),
            left_weight: q_div(&right.cost.sub(&self.deficit), &width)?,
            slope,
        })
    }

    fn verify(&self, cut: &CompletionCut) -> Result<()> {
        let other = Q::one().sub(&cut.left_weight);
        if cut.slope.is_negative() || other.is_negative() || cut.left_weight.is_negative() {
            return Err(invalid("invalid completion multiplier or mixing weight"));
        }
        let mut paid = Q::zero();
        let mut cost = Q::zero();
        for (prefix, weight) in [(&cut.left, &cut.left_weight), (&cut.right, &other)] {
            if prefix.steps >= self.gains.len() {
                return Err(invalid("unknown paid credit level"));
            }
            let law = self
                .vertices
                .get(prefix.vertex)
                .ok_or_else(|| invalid("unknown settlement vertex"))?;
            for (p, &level) in law.iter().zip(&self.levels) {
                if level <= prefix.steps {
                    let mass = p.mul(weight);
                    paid = paid.add(&mass);
                    cost = cost.add(&mass.mul(&self.gains[level]));
                }
            }
        }
        if paid != cut.mass || cost.sub(&self.deficit).is_positive() {
            return Err(invalid(
                "adverse completion does not attain its claimed boundary",
            ));
        }
        // Σx ≤ yD + Σp (1-yg)⁺ for y ≥ 0. The right side is affine
        // in p, so testing every vertex covers all mixture weights.
        let intercept = cut.mass.sub(&cut.slope.mul(&self.deficit));
        let residual = self
            .gains
            .iter()
            .map(|gain| Q::one().sub(&cut.slope.mul(gain)).max(&Q::zero()))
            .collect::<Vec<_>>();
        for law in self.vertices {
            let bound = law
                .iter()
                .zip(&self.levels)
                .fold(Q::zero(), |sum, (p, &i)| sum.add(&p.mul(&residual[i])));
            if bound.sub(&intercept).is_positive() {
                return Err(invalid("settlement vertex violates the completion bound"));
            }
        }
        Ok(())
    }
}
