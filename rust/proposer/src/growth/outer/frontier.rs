//! Inverse robust optimization. How much probability of a named event can
//! coexist with nonpositive excess? The floor must EXCEED that mass, without
//! making any licensed law empty. A frontier describes a conditional query,
//! never evidence for a floor, an execution guarantee or an authorization.
use super::{invalid, prepare, verify, Certificate, Domain, Result, Solution, Support};
use crate::qmath::{q_div, q_gt, q_lt, verdict_to_result};
use crate::sparse_portfolio::sensitivity::{Book, Region, Update};
use exact::growth_certificate::probability_law;
use exact::num::Q;
use exact::policy_certificate::{bellman_excess, PolicyModel};
use exact::sparse::{check_sparse_lp, SparseCoefficient, SparseMatrix};

/// One common, precommitted draw over whole actions, not selectable legs.
/// A row describes a path property of that action under every settlement law.
/// `event` must be defined before estimating its probability. All outcomes
/// must have final gains; a censored clock allows any finite extension with
/// unchanged gain. Supply a fixed-horizon lower envelope for open positions.
pub struct Query<'a> {
    pub model: &'a PolicyModel,
    pub support: &'a Support,
    pub censored: &'a [Vec<bool>],
    pub open: &'a [Vec<bool>],
    pub hold: usize,
    pub terms: u64,
    pub policy: &'a [Q],
    pub event: &'a [Vec<bool>],
}

#[derive(Clone, PartialEq, Eq)]
pub struct Frontier {
    /// Max of zero and the verified upper on hold across *all* completions.
    pub hurdle: Q,
    pub laws: Vec<Law>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Law {
    pub id: u64,
    /// Minus the maximum feasible mass. Never exclude a law to win.
    pub capacity: Certificate,
    /// Minimum excess on the full law and on the largest adverse event
    /// floor. None denotes strict improvement even without a mass floor.
    pub base: Certificate,
    pub adverse: Option<(Q, Certificate)>,
    /// Minus the maximum possible delayed mass, before and at capacity.
    pub delay: Certificate,
    pub delay_at_capacity: Certificate,
}

#[derive(Clone, PartialEq, Eq)]
pub enum Test {
    Incompatible { law: u64 },
    UnboundedClock { law: u64 },
    Adverse { law: u64 },
    Strict,
}

impl Frontier {
    /// For a *verified* frontier only. A strict result concerns the supplied
    /// lower log enclosure, not the sharpness of an issuer's cash assumptions.
    pub fn test(&self, p: &Q) -> Result<Test> {
        test_laws(&self.laws, p)
    }
}
pub(in crate::growth) fn test_laws(laws: &[Law], p: &Q) -> Result<Test> {
    if p.is_negative() || q_gt(p, &Q::one()) || laws.is_empty() {
        return Err(invalid("invalid event floor or empty support"));
    }
    for l in laws {
        if q_gt(p, &l.capacity.value.neg()) {
            return Ok(Test::Incompatible { law: l.id });
        }
    }
    for l in laws {
        // Below capacity, mix any delayed law with a maximizer. At
        // capacity the entire feasible face may instead force zero delay.
        let d = if *p == l.capacity.value.neg() {
            &l.delay_at_capacity
        } else {
            &l.delay
        };
        if d.value.is_negative() {
            return Ok(Test::UnboundedClock { law: l.id });
        }
        if l.adverse.as_ref().is_some_and(|(cut, _)| !q_gt(p, cut)) {
            return Ok(Test::Adverse { law: l.id });
        }
    }
    Ok(Test::Strict)
}

// Express each equality in both directions with independent nonnegative
// slacks. Original columns (including support slacks) remain intact. The
// final row is -event·x ≤ -p. Only its RHS changes during root finding.
struct Face {
    id: u64,
    a: SparseMatrix,
    b: Vec<Q>,
    excess: Vec<Q>,
    delay: Vec<Q>,
    event: Vec<Q>,
}

impl Face {
    fn build(id: u64, d: &Domain, paths: Vec<Path>) -> Result<Self> {
        let n = d.a.columns;
        let rows =
            d.a.rows
                .checked_mul(2)
                .and_then(|x| x.checked_add(1))
                .ok_or_else(|| invalid("support rows"))?;
        let columns = n
            .checked_add(rows)
            .ok_or_else(|| invalid("support columns"))?;
        let mut a = SparseMatrix {
            rows,
            columns,
            coefficients: vec![],
        };
        let mut b = vec![];
        let mut push = |row, column, value| {
            a.coefficients
                .push(SparseCoefficient { row, column, value })
        };
        let mut entries = d.a.coefficients.iter().peekable();
        for (i, rhs) in d.b.iter().enumerate() {
            let mut group = vec![];
            while entries.peek().is_some_and(|e| e.row == i) {
                let e = entries.next().ok_or_else(|| invalid("missing row"))?;
                push(2 * i, e.column, e.value.clone());
                group.push(e);
            }
            push(2 * i, n + 2 * i, Q::one());
            for e in group {
                push(2 * i + 1, e.column, e.value.neg());
            }
            push(2 * i + 1, n + 2 * i + 1, Q::one());
            b.push(rhs.clone());
            b.push(rhs.neg());
        }
        let mut event = vec![Q::zero(); columns];
        let mut delay = event.clone();
        let mut excess = event.clone();
        if paths.len() > n {
            return Err(invalid("scope exceeds path coordinates"));
        }
        for (k, path) in paths.into_iter().enumerate() {
            if path.event && !path.weight.is_zero() {
                event[k] = path.weight.neg();
                push(rows - 1, k, path.weight.neg());
            }
            if path.censored {
                delay[k] = path.weight.neg();
            }
            excess[k] = path.weight.mul(&path.excess);
        }
        push(rows - 1, columns - 1, Q::one());
        b.push(Q::zero());
        Ok(Self {
            id,
            a,
            b,
            event,
            delay,
            excess,
        })
    }
}

pub(in crate::growth) struct Path {
    pub weight: Q,
    pub event: bool,
    pub censored: bool,
    pub excess: Q,
}

/// Invert a selected contingent policy: each cell is a latent atom and a
/// whole decision. Keep its ex ante mass, free its conditional execution law.
pub(in crate::growth) fn grouped(id: u64, cells: Vec<(Q, Vec<Path>)>) -> Result<Law> {
    let mut grades = vec![];
    let mut paths = vec![];
    let mut marginal = vec![];
    for (mass, row) in cells {
        if row.is_empty() || row.iter().any(|p| p.weight != Q::one()) {
            return Err(invalid("invalid signal cell"));
        }
        grades.extend(std::iter::repeat_n(marginal.len(), row.len()));
        marginal.push(mass);
        paths.extend(row);
    }
    if !probability_law(&marginal) {
        return Err(invalid("invalid policy projection"));
    }
    let support = Support {
        grades: vec![grades],
        marginals: vec![marginal],
        mixtures: std::collections::BTreeMap::new(),
        restrictions: vec![],
    };
    Face::build(id, &Domain::build(&support, 0)?, paths)?.solve()
}

/// At a common clock the two questions are E[Gπ]>0 and E[Gπ−Ghold]>0.
/// Neither requires comparing the worst law for π to the best law for hold.
#[derive(Clone, PartialEq, Eq)]
pub struct Paired {
    pub positive: Vec<Law>,
    pub relative: Vec<Law>,
}

impl Paired {
    pub fn test(&self, mass: &Q) -> Result<Test> {
        let result = test_laws(&self.positive, mass)?;
        if result == Test::Strict {
            test_laws(&self.relative, mass)
        } else {
            Ok(result)
        }
    }
}

/// Checked comparison at one supplied common floor. Per-law values are in
/// nats; the aggregate lower bounds divide by the common elapsed time once.
#[derive(Clone, PartialEq, Eq)]
pub struct At {
    pub mass: Q,
    pub elapsed: Q,
    pub positive_lower: Q,
    pub relative_lower: Q,
    pub positive: Vec<Certificate>,
    pub relative: Vec<Certificate>,
}

struct Scope {
    hurdle: Q,
    faces: Vec<Face>,
    // Hold occupies the same columns in every law. Replace its coefficient
    // w_hold·lo by (w_hold−1)·hi in the coupled contrast (cancel first).
    contrast: Vec<(usize, Q)>,
}

impl Scope {
    fn at(&self, mass: &Q) -> Result<Vec<Certificate>> {
        if mass.is_negative() || q_gt(mass, &Q::one()) {
            return Err(invalid("event floor outside [0,1]"));
        }
        self.faces
            .iter()
            .map(|face| {
                let mut b = face.b.clone();
                b[face.a.rows - 1] = mass.neg();
                let book = Book::compile(face.a.clone(), b, face.excess.clone(), 0)?;
                let sol = book.solution();
                Ok(Certificate {
                    primal: sol.primal,
                    dual: sol.dual,
                    value: sol.objective,
                })
            })
            .collect()
    }
    fn checked_rate(&self, mass: &Q, seconds: &Q, rows: &[Certificate]) -> Result<Q> {
        if self.faces.len() != rows.len() || mass.is_negative() || q_gt(mass, &Q::one()) {
            return Err(invalid("invalid floor or comparison population"));
        }
        let mut lower: Option<Q> = None;
        for (face, w) in self.faces.iter().zip(rows) {
            face.check(mass, &face.excess, w)?;
            lower = Some(match lower {
                None => w.value.clone(),
                Some(x) => x.min(&w.value),
            });
        }
        q_div(&lower.ok_or_else(|| invalid("empty comparison"))?, seconds)
    }
    fn relative(&mut self) {
        for face in &mut self.faces {
            for (j, x) in &self.contrast {
                face.excess[*j] = x.clone();
            }
        }
    }
    fn solve(&self) -> Result<Vec<Law>> {
        self.faces.iter().map(Face::solve).collect()
    }
    fn verify(&self, laws: &[Law]) -> Result<()> {
        if self.faces.len() != laws.len() {
            return Err(invalid("missing frontier law"));
        }
        for (face, law) in self.faces.iter().zip(laws) {
            face.verify(law)?;
        }
        Ok(())
    }
}

impl Query<'_> {
    fn faces(&self, solution: &Solution, paired: bool) -> Result<Scope> {
        verify(
            self.model,
            self.censored,
            self.open,
            self.hold,
            self.terms,
            self.support,
            solution,
        )?;
        let hurdle = if paired {
            None
        } else {
            Some(solution.comparison.hold_uniform_upper.max(&Q::zero()))
        };
        self.price_faces(hurdle)
    }

    // A paired comparison uses the actual hold columns inside each joint
    // law. Only the unpaired question requires an external rate on hold.
    fn price_faces(&self, uniform_hurdle: Option<Q>) -> Result<Scope> {
        let m = self.model;
        let gains = prepare(
            m,
            self.censored,
            self.open,
            self.hold,
            self.terms,
            self.support,
        )?;
        if self.policy.len() != m.actions.len()
            || !probability_law(self.policy)
            || self.event.len() != m.actions.len()
        {
            return Err(invalid("policy or event population"));
        }
        let mut contrast = vec![];
        if uniform_hurdle.is_none() {
            let hold = &m.actions[self.hold];
            let clock = &hold
                .outcomes
                .first()
                .ok_or_else(|| invalid("empty hold"))?
                .elapsed;
            for (i, a) in m.actions.iter().enumerate() {
                if (i == self.hold || self.policy[i].is_positive())
                    && (self.censored[i].iter().any(|x| *x)
                        || a.outcomes.iter().any(|o| o.elapsed != *clock))
                {
                    return Err(invalid("contrast requires a common fixed horizon"));
                }
            }
            let start: usize = m.actions[..self.hold]
                .iter()
                .map(|a| a.outcomes.len())
                .sum();
            let coefficient = self.policy[self.hold].sub(&Q::one());
            for (j, g) in gains[self.hold].iter().enumerate() {
                contrast.push((start + j, coefficient.mul(&g.upper)));
            }
        }
        let hurdle = match uniform_hurdle {
            Some(rate) => rate,
            None => Q::zero(),
        };
        let mut faces = vec![];
        for (h, law) in m.laws.iter().enumerate() {
            let d = Domain::build(self.support, h)?;
            let mut paths = vec![];
            for (i, act) in m.actions.iter().enumerate() {
                let w = &self.policy[i];
                if self.event[i].len() != act.outcomes.len()
                    || (!w.is_zero() && self.open[i].iter().any(|x| *x))
                {
                    return Err(invalid("missing event paths or open execution"));
                }
                for (j, path) in act.outcomes.iter().enumerate() {
                    paths.push(Path {
                        weight: w.clone(),
                        event: self.event[i][j],
                        censored: self.censored[i][j],
                        excess: bellman_excess(
                            &gains[i][j].lower,
                            &Q::zero(),
                            &Q::zero(),
                            &hurdle,
                            &path.elapsed,
                        ),
                    });
                }
            }
            faces.push(Face::build(law.law_id, &d, paths)?);
        }
        Ok(Scope {
            hurdle,
            faces,
            contrast,
        })
    }

    /// Require a feasible whole-law witness at the proposed floor in every
    /// law. No removal of grades, conditional outcomes or cross-arm rows.
    pub fn paired_at(&self, solution: &Solution, mass: &Q) -> Result<At> {
        self.price_at(self.faces(solution, true)?, mass)
    }

    /// Reconstruct the two paired objectives on a changed native cash
    /// path. Verify all path gains, marginal and action identities, each
    /// primal/dual pair and the common horizon. This local inverse question
    /// needs neither the earlier nominal optimum nor a reused price witness.
    pub fn reprice(&self, mass: &Q) -> Result<At> {
        self.price_at(self.price_faces(None)?, mass)
    }

    fn price_at(&self, mut scope: Scope, mass: &Q) -> Result<At> {
        let elapsed = self.model.actions[self.hold].outcomes[0].elapsed.clone();
        let positive = scope.at(mass)?;
        let positive_lower = scope.checked_rate(mass, &elapsed, &positive)?;
        scope.relative();
        let relative = scope.at(mass)?;
        let relative_lower = scope.checked_rate(mass, &elapsed, &relative)?;
        Ok(At {
            mass: mass.clone(),
            elapsed,
            positive_lower,
            relative_lower,
            positive,
            relative,
        })
    }

    /// Reconstruct the signed contrasts, clocks and restriction matrix. No
    /// pivot or search and no reliance on the certificate's claimed price.
    pub fn verify_at(&self, solution: &Solution, mass: &Q, w: &At) -> Result<()> {
        let mut scope = self.faces(solution, true)?;
        let elapsed = &self.model.actions[self.hold].outcomes[0].elapsed;
        if *mass != w.mass
            || *elapsed != w.elapsed
            || scope.checked_rate(mass, elapsed, &w.positive)? != w.positive_lower
        {
            return Err(invalid("positive rate mismatch"));
        }
        scope.relative();
        if scope.checked_rate(mass, elapsed, &w.relative)? != w.relative_lower {
            return Err(invalid("relative rate mismatch"));
        }
        Ok(())
    }

    /// Price the adverse primal witnesses at the opposite log endpoints.
    /// Each one is an attainable completion of the *same* restricted law,
    /// so it bounds the infimum from above. No maximization over executions
    /// and no comparison of an action and hold under unrelated worlds.
    pub fn ceilings_at(&self, solution: &Solution, w: &At) -> Result<(Q, Q)> {
        self.verify_at(solution, &w.mass, w)?;
        let gains = prepare(
            self.model,
            self.censored,
            self.open,
            self.hold,
            self.terms,
            self.support,
        )?;
        let price = |proofs: &[Certificate], relative: bool| -> Result<Q> {
            let mut ceiling: Option<Q> = None;
            for proof in proofs {
                let mut x = proof.primal.iter();
                let mut total = Q::zero();
                for (i, row) in gains.iter().enumerate() {
                    let weight = if relative && i == self.hold {
                        self.policy[i].sub(&Q::one())
                    } else {
                        self.policy[i].clone()
                    };
                    for gain in row {
                        let mass = x.next().ok_or_else(|| invalid("missing completion mass"))?;
                        let endpoint = if weight.is_negative() {
                            &gain.lower
                        } else {
                            &gain.upper
                        };
                        total = total.add(&mass.mul(&weight).mul(endpoint));
                    }
                }
                ceiling = Some(match ceiling {
                    None => total,
                    Some(old) => old.min(&total),
                });
            }
            q_div(
                &ceiling.ok_or_else(|| invalid("empty completion family"))?,
                &w.elapsed,
            )
        };
        Ok((price(&w.positive, false)?, price(&w.relative, true)?))
    }

    pub fn paired(&self, solution: &Solution) -> Result<Paired> {
        let mut scope = self.faces(solution, true)?;
        let positive = scope.solve()?;
        scope.relative();
        Ok(Paired {
            positive,
            relative: scope.solve()?,
        })
    }

    pub fn verify_paired(&self, solution: &Solution, w: &Paired) -> Result<()> {
        let mut scope = self.faces(solution, true)?;
        scope.verify(&w.positive)?;
        scope.relative();
        scope.verify(&w.relative)
    }

    pub fn solve(&self, solution: &Solution) -> Result<Frontier> {
        let scope = self.faces(solution, false)?;
        let laws = scope.solve()?;
        Ok(Frontier {
            hurdle: scope.hurdle,
            laws,
        })
    }

    /// Reconstruct from the actual support and gains, without running search.
    pub fn verify(&self, solution: &Solution, w: &Frontier) -> Result<()> {
        let scope = self.faces(solution, false)?;
        if w.hurdle != scope.hurdle {
            return Err(invalid("changed hurdle"));
        }
        scope.verify(&w.laws)
    }
}

impl Face {
    fn check(&self, p: &Q, c: &[Q], w: &Certificate) -> Result<()> {
        let mut b = self.b.clone();
        b[self.a.rows - 1] = p.neg();
        let checked = verdict_to_result(check_sparse_lp(&self.a, &b, c, &w.primal, &w.dual))?;
        if !checked.gap.is_zero() || checked.dual_objective != w.value {
            return Err(invalid("inexact frontier witness"));
        }
        Ok(())
    }

    fn verify(&self, l: &Law) -> Result<()> {
        let zero = Q::zero();
        if self.id != l.id {
            return Err(invalid("foreign frontier law"));
        }
        self.check(&zero, &self.event, &l.capacity)?;
        let cap = l.capacity.value.neg();
        self.check(&zero, &self.delay, &l.delay)?;
        self.check(&cap, &self.delay, &l.delay_at_capacity)?;
        self.check(&zero, &self.excess, &l.base)?;
        match &l.adverse {
            None if l.base.value.is_positive() => Ok(()),
            Some((p, bound))
                if !l.base.value.is_positive() && !p.is_negative() && !q_gt(p, &cap) =>
            {
                self.check(p, &self.excess, bound)?;
                // Capacity itself disproves every feasible floor. Otherwise
                // prove both a tie here and a positive slope for all p'>p.
                if bound.value.is_positive()
                    || (*p != cap
                        && (!bound.value.is_zero() || !bound.dual[self.a.rows - 1].is_negative()))
                {
                    return Err(invalid("not a sharp adverse face"));
                }
                Ok(())
            }
            None | Some(_) => Err(invalid("unjustified adverse cut")),
        }
    }

    fn solve(&self) -> Result<Law> {
        let mut book = Book::compile(self.a.clone(), self.b.clone(), self.event.clone(), 0)?;
        let mut cost = self.event.clone();
        let mut revision = 0u64;
        let last = self.a.rows - 1;
        let mut solve = |p: &Q, c: &[Q]| -> Result<Certificate> {
            let to = revision
                .checked_add(1)
                .ok_or_else(|| invalid("frontier revision overflow"))?;
            let changes: Vec<_> = cost
                .iter()
                .zip(c)
                .enumerate()
                .filter(|(_, (old, new))| old != new)
                .map(|(i, (_, x))| (i, x.clone()))
                .collect();
            let u = Update {
                from: revision,
                to,
                bounds: &[(last, p.neg())],
                costs: &changes,
            };
            let sol = match book.advance(&u)? {
                Region::Inside { .. } => book.solution(),
                Region::PrimalExit { .. } | Region::DualExit { .. } => book.repair(&u)?,
            };
            cost.clone_from_slice(c);
            revision = to;
            Ok(Certificate {
                value: sol.objective,
                dual: sol.dual,
                primal: sol.primal,
            })
        };
        let zero = Q::zero();
        let capacity = solve(&zero, &self.event)?;
        let cap = capacity.value.neg();
        let delay = solve(&zero, &self.delay)?;
        let delay_at_capacity = solve(&cap, &self.delay)?;
        let base = solve(&zero, &self.excess)?;
        let adverse = if base.value.is_positive() {
            None
        } else {
            let mut p = cap;
            let mut point = solve(&p, &self.excess)?;
            // The lower envelope value is increasing and piecewise linear
            // convex in p. Each strictly positive supporting line cuts off
            // its current basis forever. No tolerance or iteration budget.
            while point.value.is_positive() {
                let slope = point.dual[last].neg();
                if !slope.is_positive() {
                    return Err(invalid("nonpositive shadow price above root"));
                }
                let next = p.sub(&q_div(&point.value, &slope)?);
                if next.is_negative() || !q_lt(&next, &p) {
                    return Err(invalid("invalid supporting-line root"));
                }
                let mut at = solve(&next, &self.excess)?;
                if at.value.is_negative() {
                    return Err(invalid("supporting bound crossed"));
                }
                if at.value.is_zero() {
                    at.dual = point.dual;
                }
                p = next;
                point = at;
            }
            Some((p, point))
        };
        let row = Law {
            id: self.id,
            capacity,
            base,
            delay,
            delay_at_capacity,
            adverse,
        };
        self.verify(&row)?;
        Ok(row)
    }
}
