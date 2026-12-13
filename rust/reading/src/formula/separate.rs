//! Exact counterexamples for joint piecewise-affine programs. Each path in a
//! scalar circuit contributes a conjunction of rational half-spaces. Project
//! those by Fourier–Motzkin elimination, keeping open faces open, then lift
//! the feasible point back through the eliminated variables. No grid, floating
//! tolerance, independence assumption or enumeration of all input tuples.
//! This is a research separation oracle; a negative result is not a venue wall.
use super::{Bindings, Statement, ValueExpr};
use exact::{
    amount::ScalarExpr,
    num::{Cmp, Q},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, PartialEq, Eq)]
struct Affine {
    offset: Q,
    slopes: Bindings,
}
impl Affine {
    fn scalar(q: Q) -> Self {
        Self {
            offset: q,
            slopes: Bindings::new(),
        }
    }
    fn scaled(mut self, by: &Q) -> Self {
        if by.is_zero() {
            return Self::scalar(Q::zero());
        }
        for v in self.slopes.values_mut() {
            *v = v.mul(by);
        }
        self.offset = self.offset.mul(by);
        self
    }
    fn plus(mut self, rhs: Self) -> Self {
        self.offset = self.offset.add(&rhs.offset);
        for (k, v) in rhs.slopes {
            let x = self.slopes.entry(k).or_insert_with(Q::zero);
            *x = x.add(&v);
        }
        self.slopes.retain(|_, v| !v.is_zero());
        self
    }
    fn neg(self) -> Self {
        self.scaled(&Q::one().neg())
    }
    fn eval(&self, at: &Bindings) -> Q {
        self.slopes
            .iter()
            .fold(self.offset.clone(), |v, (key, w)| v.add(&w.mul(&at[key])))
    }
}

/// `form < 0` or `form ≤ 0`.
#[derive(Clone, PartialEq, Eq)]
struct Half {
    form: Affine,
    strict: bool,
}
impl Half {
    fn complement(&self) -> Self {
        Self {
            form: self.form.clone().neg(),
            strict: !self.strict,
        }
    }
    fn holds(&self, at: &Bindings) -> bool {
        let x = self.form.eval(at);
        x.is_negative() || (!self.strict && x.is_zero())
    }
}

fn tight(bounds: &[Half], at: &Bindings, direction: Cmp) -> Option<(Q, bool)> {
    let mut best: Option<(Q, bool)> = None;
    for b in bounds {
        let v = b.form.eval(at);
        if let Some((q, strict)) = &mut best {
            let order = v.compare(q);
            if order == Cmp::Equal {
                *strict |= b.strict;
            }
            if order != direction {
                continue;
            }
        }
        best = Some((v, b.strict));
    }
    best
}
fn between(lo: Option<(Q, bool)>, hi: Option<(Q, bool)>) -> Option<Q> {
    match (lo, hi) {
        (None, None) => Some(Q::zero()),
        (Some((x, s)), None) => Some(if s { x.add(&Q::one()) } else { x }),
        (None, Some((x, s))) => Some(if s { x.sub(&Q::one()) } else { x }),
        (Some((a, s)), Some((b, t))) => match a.compare(&b) {
            Cmp::Equal if !s && !t => Some(a),
            Cmp::Equal | Cmp::Greater => None,
            Cmp::Less => Some(
                a.add(&b)
                    .mul(&crate::quantity::quantity("1/2").expect("one half")),
            ),
        },
    }
}
fn feasible(inequalities: &[Half]) -> Option<Bindings> {
    let mut rows = inequalities.to_vec();
    let mut stack = vec![];
    loop {
        let mut degrees = BTreeMap::<String, (usize, usize)>::new();
        for row in &rows {
            if row.form.slopes.is_empty() && !row.holds(&Bindings::new()) {
                return None;
            }
            for (k, v) in &row.form.slopes {
                let d = degrees.entry(k.clone()).or_default();
                if v.is_negative() {
                    d.0 += 1;
                } else {
                    d.1 += 1;
                }
            }
        }
        let univariate = degrees.len() == 1;
        let Some((name, _)) = degrees.into_iter().min_by_key(|(_, (a, b))| a * b) else {
            break;
        };
        let (mut lower, mut upper, mut keep) = (vec![], vec![], vec![]);
        for mut row in rows {
            if let Some(Q::Of { sign, size }) = row.form.slopes.remove(&name) {
                let scale = Q::one().neg().over(sign, &size);
                row.form = row.form.scaled(&scale);
                if scale.is_positive() {
                    lower.push(row);
                } else {
                    upper.push(row);
                }
            } else if !row.form.slopes.is_empty() {
                keep.push(row);
            }
        }
        // The last coordinate is a single interval. Compare its two
        // tight bounds at lift time instead of forming every pair. At all
        // earlier pivots retain only the tightest parallel half-space;
        // positive scaling preserves direction and open/closed status.
        if univariate {
            stack.push((name, lower, upper));
            break;
        }
        let mut normals = std::collections::BTreeMap::new();
        for l in &lower {
            for h in &upper {
                let mut form = l.form.clone().plus(h.form.clone().neg());
                let strict = l.strict || h.strict;
                let Some(Q::Of { size, .. }) = form.slopes.values().next() else {
                    if form.offset.is_positive() || strict && form.offset.is_zero() {
                        return None;
                    }
                    continue;
                };
                let scale = size.reciprocal().to_q();
                form = form.scaled(&scale);
                let signature = form
                    .slopes
                    .iter()
                    .map(|(k, q)| {
                        let Q::Of { size, .. } = q else {
                            unreachable!()
                        };
                        let limbs = |z: &exact::num::Mag| {
                            (0..z.limb_len()).map(|i| z.limb_at(i)).collect::<Vec<_>>()
                        };
                        (
                            k.clone(),
                            q.is_negative(),
                            limbs(size.numer().as_mag()),
                            limbs(size.denom().as_mag()),
                        )
                    })
                    .collect::<Vec<_>>();
                let i = *normals.entry(signature).or_insert(keep.len());
                if let Some(row) = keep.get_mut(i) {
                    match row.form.offset.compare(&form.offset) {
                        Cmp::Equal => row.strict |= strict,
                        Cmp::Less => *row = Half { form, strict },
                        Cmp::Greater => (),
                    }
                } else {
                    keep.push(Half { form, strict });
                }
            }
        }
        stack.push((name, lower, upper));
        rows = keep;
    }
    // A coordinate can disappear when projecting another one (e.g.
    // x+y=1 leaves y free). Seed those unrestricted directions at zero;
    // every pivot is overwritten with a value in its lifted interval.
    let mut model = Bindings::new();
    for row in inequalities {
        for k in row.form.slopes.keys() {
            model.insert(k.clone(), Q::zero());
        }
    }
    while let Some((name, l, h)) = stack.pop() {
        let q = between(
            tight(&l, &model, Cmp::Greater),
            tight(&h, &model, Cmp::Less),
        )?;
        model.insert(name, q);
    }
    Some(model)
}

enum Branch {
    Split(Half),
    Outside(&'static str),
}
type ResultAt<T> = Result<T, Branch>;
struct Path<'a> {
    fixed: &'a Bindings,
    trail: &'a [Half],
}
impl Path<'_> {
    fn holds(&self, form: Affine, strict: bool) -> ResultAt<bool> {
        let test = Half { form, strict };
        if test.form.slopes.is_empty() {
            return Ok(test.holds(self.fixed));
        }
        if self.trail.contains(&test) {
            return Ok(true);
        }
        if self.trail.contains(&test.complement()) {
            return Ok(false);
        }
        Err(Branch::Split(test))
    }
    fn linear(&self, e: &ValueExpr) -> ResultAt<Affine> {
        use ScalarExpr::*;
        Ok(match e {
            Const { value } => Affine::scalar(value.clone()),
            Input { name } => match self.fixed.get(name) {
                Some(q) => Affine::scalar(q.clone()),
                None => Affine {
                    offset: Q::zero(),
                    slopes: Bindings::from([(name.clone(), Q::one())]),
                },
            },
            Neg { a } => self.linear(a)?.neg(),
            Add { a, b } => self.linear(a)?.plus(self.linear(b)?),
            Mul { a, b } => {
                let x = self.linear(a)?;
                let y = self.linear(b)?;
                if x.slopes.is_empty() {
                    y.scaled(&x.offset)
                } else if y.slopes.is_empty() {
                    x.scaled(&y.offset)
                } else {
                    return Err(Branch::Outside("non-affine product"));
                }
            }
            DivOr { a, b, otherwise } => {
                let y = self.linear(b)?;
                if !y.slopes.is_empty() {
                    return Err(Branch::Outside("variable denominator"));
                }
                match y.offset {
                    Q::Zero => self.linear(otherwise)?,
                    Q::Of { sign, size } => self.linear(a)?.scaled(&Q::one().over(sign, &size)),
                }
            }
            Round { a, mode, quantum } => {
                let x = self.linear(a)?;
                if !x.slopes.is_empty() {
                    return Err(Branch::Outside("variable rounding"));
                }
                Affine::scalar(mode.apply(quantum, &x.offset))
            }
            Least { a, b } | Greatest { a, b } => {
                let x = self.linear(a)?;
                let y = self.linear(b)?;
                if self.holds(x.clone().plus(y.clone().neg()), false)? == matches!(e, Least { .. })
                {
                    x
                } else {
                    y
                }
            }
            IfLe {
                a,
                b,
                when_le,
                otherwise,
            } => {
                let yes = self.holds(self.linear(a)?.plus(self.linear(b)?.neg()), false)?;
                self.linear(if yes { when_le } else { otherwise })?
            }
        })
    }
}

/// Find a simultaneous assignment satisfying every 0/1 requirement. A zero
/// guard is not an award; it must be negated explicitly to search for holes.
pub fn witness(requirements: &[ValueExpr], fixed: &Bindings) -> Result<Option<Bindings>, String> {
    let mut ports = BTreeSet::new();
    for e in requirements {
        super::expression::names(e, &mut ports);
    }
    let mut pending = vec![vec![]];
    let mut unsupported = None;
    while let Some(trail) = pending.pop() {
        let Some(mut world) = feasible(&trail) else {
            continue;
        };
        let path = Path {
            fixed,
            trail: &trail,
        };
        let test = requirements.iter().try_fold(true, |ok, e| {
            if !ok {
                return Ok(false);
            }
            let x = path.linear(e)?.plus(Affine::scalar(Q::one().neg()));
            Ok(path.holds(x.clone(), false)? && path.holds(x.neg(), false)?)
        });
        match test {
            Ok(false) => (),
            Ok(true) => {
                world.extend(fixed.clone());
                for key in &ports {
                    world.entry((*key).to_owned()).or_insert_with(Q::zero);
                }
                if !trail.iter().all(|t| t.holds(&world)) {
                    return Err("inconsistent projection".into());
                }
                for e in requirements {
                    if Statement::Predicate(e.clone()).evaluate(&world)? != Some(Q::one()) {
                        return Err("kernel rejected witness".into());
                    }
                }
                return Ok(Some(world));
            }
            Err(Branch::Outside(why)) => unsupported = Some(why),
            Err(Branch::Split(h)) => {
                let mut yes = trail.clone();
                yes.push(h.clone());
                let mut no = trail;
                no.push(h.complement());
                pending.push(no);
                pending.push(yes);
            }
        }
    }
    match unsupported {
        Some(why) => Err(why.into()),
        None => Ok(None),
    }
}
