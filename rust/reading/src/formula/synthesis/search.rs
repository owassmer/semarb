//! Inverse semantics of a decision DAG. A subproblem is the set of
//! executions reaching it, not a substring of an existing parse. Factor
//! affine spans by divided differences, then solve for every coefficient
//! in the declaration. No fitted ordinate becomes a literal.
use super::*;
type Ground = BTreeMap<Num, BTreeSet<Term>>;
type Rows = Vec<usize>;
fn insert(m: &mut Ground, v: Q, term: Term) {
    let set = m.entry(Num(v)).or_default();
    if let Some(best) = set.first() {
        match term.nodes().cmp(&best.nodes()) {
            Ordering::Less => set.clear(),
            Ordering::Greater => return,
            Ordering::Equal => (),
        }
    }
    set.insert(term);
}
fn scalars(source: &Source) -> (Ground, Ground) {
    let mut numbers = Ground::new();
    let mut amounts = Ground::new();
    for (i, f) in source.fields.iter().enumerate() {
        let to = if f.unit == "$" {
            &mut amounts
        } else {
            &mut numbers
        };
        insert(to, f.value.clone(), Term::literal(i));
    }
    let mut factors = numbers.clone();
    let one = Term::atom("one");
    insert(&mut factors, Q::one(), one.clone());
    insert(&mut factors, Q::zero(), Term::atom("zero"));
    for (n, ts) in &numbers {
        for t in ts {
            let neg = Term::unary("neg", t);
            insert(&mut factors, n.0.neg(), neg.clone());
            insert(
                &mut factors,
                Q::one().sub(&n.0),
                Term::binary("add", &one, &neg),
            );
            insert(
                &mut factors,
                n.0.sub(&Q::one()),
                Term::binary("add", t, &Term::unary("neg", &one)),
            );
            insert(
                &mut factors,
                Q::one().add(&n.0),
                Term::binary("add", &one, t),
            );
        }
    }
    let mut values = factors.clone();
    for (a, ats) in &amounts {
        for t in ats {
            insert(&mut values, a.0.clone(), t.clone());
            insert(&mut values, a.0.neg(), Term::unary("neg", t));
            for (b, bts) in &factors {
                for u in bts {
                    insert(&mut values, a.0.mul(&b.0), Term::binary("mul", t, u));
                }
            }
            for (b, bts) in &amounts {
                for u in bts {
                    insert(&mut values, a.0.add(&b.0), Term::binary("add", t, u));
                    insert(
                        &mut values,
                        a.0.sub(&b.0),
                        Term::binary("add", t, &Term::unary("neg", u)),
                    );
                }
            }
        }
    }
    (factors, values)
}
fn ratio(x: &Q, y: &Q) -> Result<Q, String> {
    match y {
        Q::Zero => Err("coincident coordinates".into()),
        Q::Of { sign, size } => Ok(x.over(*sign, size)),
    }
}
#[derive(Clone, Default)]
struct Best {
    cost: Option<(usize, usize)>,
    terms: BTreeSet<Term>,
}
impl Best {
    fn add(&mut self, leaves: usize, t: Term) {
        let c = (leaves, t.nodes());
        if self.cost.is_some_and(|old| old < c) {
            return;
        }
        if self.cost != Some(c) {
            self.cost = Some(c);
            self.terms.clear()
        }
        self.terms.insert(t);
    }
}
struct Search<'a> {
    points: &'a [Trial],
    values: &'a Ground,
    guards: &'a Ground,
    origins: &'a [(Q, Term)],
    axes: Vec<String>,
    y: Vec<Option<Q>>,
    memo: BTreeMap<Rows, Best>,
}
impl Search<'_> {
    fn value(&self, i: usize) -> &Q {
        self.y[i].as_ref().expect("active observation")
    }
    /// Solve y=b+s(x-t) backwards. A declaration may print neither the
    /// intercept nor the slope as a single literal. Every degree of
    /// freedom (including the pivot) still needs an independent address.
    fn through(&self, best: &mut Best, axis: &str, x: &Q, y: &Q, known: &Q) -> Result<(), String> {
        for (base, b) in self.origins {
            let delta = y.sub(base);
            for (pivot, ts) in self.guards {
                let distance = x.sub(&pivot.0);
                if distance.is_zero() {
                    continue;
                }
                let slope = ratio(&delta, &distance)?;
                if slope.is_zero() || *known != slope {
                    continue;
                }
                let Some(scales) = self.values.get(&Num(slope.clone())) else {
                    continue;
                };
                for t in ts {
                    for s in scales {
                        let input = Term::input(axis);
                        let arg = if pivot.0.is_zero() {
                            input
                        } else if t.0 == "neg" {
                            Term::binary("add", &input, &t.1[0])
                        } else {
                            Term::binary("add", &input, &Term::unary("neg", t))
                        };
                        let change = if slope == Q::one() {
                            arg
                        } else {
                            Term::binary("mul", s, &arg)
                        };
                        best.add(1, Term::binary("add", b, &change));
                    }
                }
            }
        }
        Ok(())
    }
    fn affine(&self, rows: &Rows) -> Result<Best, String> {
        let mut best = Best::default();
        let i = rows[0];
        let y = self.value(i);
        if rows.iter().all(|&j| self.value(j) == y) {
            if let Some(ts) = self.values.get(&Num(y.clone())) {
                for t in ts {
                    best.add(1, t.clone())
                }
            }
            // A singleton determines a constant only. It cannot identify
            // a slope: allowing arbitrary pivots through it interpolates
            // isolated labels with unrelated literals from the document.
            return Ok(best);
        }
        for axis in &self.axes {
            let x = |k: usize| &self.points[k].history[axis];
            let Some(&j) = rows.iter().find(|&&j| x(j) != x(i)) else {
                continue;
            };
            let slope = ratio(&self.value(j).sub(y), &x(j).sub(x(i)))?;
            let intercept = y.sub(&slope.mul(x(i)));
            let Some(ss) = self.values.get(&Num(slope.clone())) else {
                continue;
            };
            if !rows
                .iter()
                .all(|&k| intercept.add(&slope.mul(x(k))) == *self.value(k))
            {
                continue;
            }
            let Some(bs) = self.values.get(&Num(intercept.clone())) else {
                // Choose a witness away from any particular pivot.
                self.through(&mut best, axis, x(i), y, &slope)?;
                self.through(&mut best, axis, x(j), self.value(j), &slope)?;
                continue;
            };
            for s in ss {
                for b in bs {
                    let input = Term::input(axis);
                    let v = if slope == Q::one() {
                        input
                    } else {
                        Term::binary("mul", s, &input)
                    };
                    best.add(
                        1,
                        if intercept.is_zero() {
                            v
                        } else {
                            Term::binary("add", b, &v)
                        },
                    );
                }
            }
        }
        Ok(best)
    }
    fn solve(&mut self, rows: &Rows) -> Result<Best, String> {
        if let Some(b) = self.memo.get(rows) {
            return Ok(b.clone());
        }
        let mut best = self.affine(rows)?;
        if best.terms.is_empty() {
            for axis in self.axes.clone() {
                let mut sorted = rows.clone();
                sorted.sort_by_key(|&i| Num(self.points[i].history[&axis].clone()));
                for i in 1..sorted.len() {
                    let a = &self.points[sorted[i - 1]].history[&axis];
                    let b = &self.points[sorted[i]].history[&axis];
                    if a == b {
                        continue;
                    }
                    let mut left = sorted[..i].to_vec();
                    let mut right = sorted[i..].to_vec();
                    left.sort_unstable();
                    right.sort_unstable();
                    let l = self.solve(&left)?;
                    let Some((nl, _)) = l.cost else { continue };
                    if best.cost.is_some_and(|(n, _)| nl >= n) {
                        continue;
                    }
                    let r = self.solve(&right)?;
                    let Some((nr, _)) = r.cost else { continue };
                    if best.cost.is_some_and(|(n, _)| nl + nr > n) {
                        continue;
                    }
                    let mut tests = Best::default();
                    for (v, ops) in self.guards.range(Num(a.clone())..=Num(b.clone())) {
                        for op in ops {
                            for relation in ["lt", "le"] {
                                if relation == "lt" && &v.0 == a || relation == "le" && &v.0 == b {
                                    continue;
                                }
                                tests.add(1, Term::binary(relation, &Term::input(&axis), op));
                            }
                        }
                    }
                    for low in &l.terms {
                        for high in &r.terms {
                            for test in &tests.terms {
                                best.add(
                                    nl + nr,
                                    Term(
                                        "choose".into(),
                                        vec![test.clone(), low.clone(), high.clone()],
                                    ),
                                );
                            }
                            // A continuous envelope needs no authority for a
                            // guessed cut. The intersection follows from its two
                            // independently grounded expressions.
                            if nl == 1 && nr == 1 {
                                let line =
                                    |part: &Rows, other: &Rows| -> Result<(bool, bool), String> {
                                        let i = part[0];
                                        let x = |k: usize| &self.points[k].history[&axis];
                                        let slope =
                                            if part.iter().all(|&j| self.value(j) == self.value(i))
                                            {
                                                Q::zero()
                                            } else {
                                                let Some(&j) = part.iter().find(|&&j| x(j) != x(i))
                                                else {
                                                    return Ok((false, false));
                                                };
                                                ratio(
                                                    &self.value(j).sub(self.value(i)),
                                                    &x(j).sub(x(i)),
                                                )?
                                            };
                                        let at = |k| self.value(i).add(&slope.mul(&x(k).sub(x(i))));
                                        if !part.iter().all(|&k| at(k) == *self.value(k)) {
                                            return Ok((false, false));
                                        }
                                        Ok((
                                            other.iter().all(|&k| {
                                                at(k).compare(self.value(k)) != Cmp::Less
                                            }),
                                            other.iter().all(|&k| {
                                                at(k).compare(self.value(k)) != Cmp::Greater
                                            }),
                                        ))
                                    };
                                if self.axes.len() == 1 {
                                    let (ma, xa) = line(&left, &right)?;
                                    let (mb, xb) = line(&right, &left)?;
                                    if ma && mb {
                                        best.add(2, Term::binary("min", low, high))
                                    }
                                    if xa && xb {
                                        best.add(2, Term::binary("max", low, high))
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        self.memo.insert(rows.clone(), best.clone());
        Ok(best)
    }
    fn fit(&mut self, labels: Vec<Option<Q>>) -> Result<BTreeSet<Term>, String> {
        self.memo.clear();
        self.y = labels;
        let active = self
            .y
            .iter()
            .enumerate()
            .filter_map(|(i, y)| y.as_ref().map(|_| i))
            .collect::<Vec<_>>();
        if active.is_empty() {
            return Err("no positive evidence for obligation".into());
        }
        let fit = self.solve(&active)?;
        if fit.terms.is_empty() {
            return Err("no grounded affine decision program".into());
        }
        Ok(fit.terms)
    }
}
pub(super) fn solve(
    source: &Source,
    keys: &[FlowKey],
    points: &[Trial],
) -> Result<Vec<Vec<Term>>, String> {
    // A program must be defined on every history it explains. For example, a
    // word determination can share the strike but supply no numeric difference.
    let axes = points[0]
        .history
        .keys()
        .filter(|axis| points.iter().all(|trial| trial.history.contains_key(*axis)))
        .cloned()
        .collect();
    let (guards, values) = scalars(source);
    let origins = source
        .fields
        .iter()
        .enumerate()
        .filter(|(_, f)| f.unit == "$")
        .map(|(i, f)| (f.value.clone(), Term::literal(i)))
        .collect::<Vec<_>>();
    let mut engine = Search {
        origins: &origins,
        points,
        axes,
        values: &values,
        guards: &guards,
        y: vec![],
        memo: BTreeMap::new(),
    };
    let mut outputs = vec![vec![]];
    for key in keys {
        let y = points
            .iter()
            .map(|t| t.awards.get(key).cloned())
            .collect::<Vec<_>>();
        let activations = engine.fit(
            y.iter()
                .map(|q| Some(if q.is_some() { Q::one() } else { Q::zero() }))
                .collect(),
        )?;
        let amounts = engine.fit(y)?;
        let mut next = vec![];
        for active in &activations {
            for amount in &amounts {
                for prefix in &outputs {
                    let guard = Term::binary("eq", active, &Term::atom("one"));
                    let mut row = prefix.clone();
                    row.push(Term::binary("pay", &guard, amount));
                    next.push(row);
                }
            }
        }
        outputs = next;
    }
    Ok(outputs)
}
