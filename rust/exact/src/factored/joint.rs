//! Credal events whose truth depends on several scopes. A prefix needs
//! only the conjunctions it can still complete. Equal residual tests have
//! identical continuations, so retain just their least cost. Probability
//! restrictions never remove a world from the solvency calculation.
use super::{FactoredDomain, Q};
use alloc::vec::Vec;

#[derive(Clone, PartialEq, Eq)]
pub struct WorldTest {
    pub scope: usize,
    pub worlds: Vec<usize>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct JointAtom {
    pub tests: Vec<WorldTest>,
    pub row: usize,
    pub coefficient: Q,
}

fn worlds_valid(worlds: &[usize], count: usize) -> bool {
    let mut i = 0usize;
    while i < worlds.len() {
        if worlds[i] >= count || (i > 0 && worlds[i] <= worlds[i - 1]) {
            return false;
        }
        i += 1;
    }
    true
}

fn tests_valid(domain: &FactoredDomain, tests: &[WorldTest]) -> bool {
    let mut t = 0usize;
    while t < tests.len() {
        let scope = tests[t].scope;
        if scope >= domain.scopes.len()
            || (t > 0 && scope <= tests[t - 1].scope)
            || !worlds_valid(&tests[t].worlds, domain.scopes[scope].worlds)
        {
            return false;
        }
        t += 1;
    }
    !tests.is_empty()
}

pub(super) fn valid(domain: &FactoredDomain) -> bool {
    let mut a = 0usize;
    while a < domain.atoms.len() {
        let atom = &domain.atoms[a];
        if atom.row >= domain.bounds.len() || atom.coefficient.is_zero() || !tests_valid(domain, &atom.tests) {
            return false;
        }
        a += 1;
    }
    true
}

fn matches(test: &WorldTest, world: usize) -> bool {
    let mut i = 0usize;
    while i < test.worlds.len() && test.worlds[i] < world {
        i += 1;
    }
    i < test.worlds.len() && test.worlds[i] == world
}

pub(super) fn active(tests: &[WorldTest], worlds: &[usize]) -> bool {
    let mut t = 0usize;
    while t < tests.len() {
        if !matches(&tests[t], worlds[tests[t].scope]) {
            return false;
        }
        t += 1;
    }
    true
}

fn term_value(a: &JointAtom, worlds: &[usize]) -> Q {
    if active(&a.tests, worlds) {
        return a.coefficient.clone();
    }
    Q::zero()
}

pub(super) fn activity(atoms: &[JointAtom], worlds: &[usize], mass: &Q, rows: Vec<Q>) -> Vec<Q> {
    let mut rows = rows;
    let mut i = 0usize;
    while i < atoms.len() {
        let row = atoms[i].row;
        let delta = mass.mul(&term_value(&atoms[i], worlds));
        rows[row] = rows[row].add(&delta);
        i += 1;
    }
    rows
}

/// Pairs of atom and next test. Only checked domains and matching duals.
pub fn root(atoms: &[JointAtom], y: &[Q]) -> Vec<(usize, usize)> {
    let mut open = Vec::new();
    let mut i = 0usize;
    while i < atoms.len() {
        if !y[atoms[i].row].is_zero() {
            open.push((i, 0));
        }
        i += 1;
    }
    open
}

/// Pay the row once on completing its final test. Incompatible paths
/// retire the atom at no cost. Future choices depend only on the result.
pub fn advance(
    atoms: &[JointAtom],
    y: &[Q],
    open: &[(usize, usize)],
    scope: usize,
    world: usize,
) -> (Vec<(usize, usize)>, Q) {
    let mut next = Vec::new();
    let mut debit = Q::zero();
    let mut i = 0usize;
    while i < open.len() {
        let (a, t) = open[i];
        let atom = &atoms[a];
        let test = &atom.tests[t];
        if test.scope != scope {
            next.push((a, t));
        } else if matches(test, world) {
            if t + 1 == atom.tests.len() {
                debit = debit.add(&y[atom.row].mul(&atom.coefficient));
            } else {
                next.push((a, t + 1));
            }
        }
        i += 1;
    }
    (next, debit)
}

struct State {
    open: Vec<(usize, usize)>,
    cost: Q,
}

fn equal(a: &[(usize, usize)], b: &[(usize, usize)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0usize;
    while i < a.len() {
        if a[i].0 != b[i].0 || a[i].1 != b[i].1 {
            return false;
        }
        i += 1;
    }
    true
}

fn insert(states: Vec<State>, open: Vec<(usize, usize)>, cost: Q) -> Vec<State> {
    let mut states = states;
    let mut i = 0usize;
    while i < states.len() && !equal(&states[i].open, &open) {
        i += 1;
    }
    if i == states.len() {
        states.push(State { open, cost });
        return states;
    }
    let least = states[i].cost.min(&cost);
    states[i].cost = least;
    states
}

fn extend(
    atoms: &[JointAtom],
    y: &[Q],
    row: &[Q],
    scope: usize,
    state: &State,
    next: Vec<State>,
) -> Vec<State> {
    let mut next = next;
    let mut w = 0usize;
    while w < row.len() {
        let (open, debit) = advance(atoms, y, &state.open, scope, w);
        let cost = state.cost.add(&row[w]).sub(&debit);
        next = insert(next, open, cost);
        w += 1;
    }
    next
}

fn step(atoms: &[JointAtom], y: &[Q], row: &[Q], scope: usize, current: &[State]) -> Vec<State> {
    let mut next = Vec::new();
    let mut i = 0usize;
    while i < current.len() {
        next = extend(atoms, y, row, scope, &current[i], next);
        i += 1;
    }
    next
}

pub(super) fn minimum(atoms: &[JointAtom], y: &[Q], rows: &[Vec<Q>]) -> Q {
    let mut current = insert(Vec::new(), root(atoms, y), Q::zero());
    let mut s = 0usize;
    while s < rows.len() {
        current = step(atoms, y, &rows[s], s, &current);
        s += 1;
    }
    // A checked domain has at least one world per scope. Every test
    // is exhausted at the last scope, hence one terminal state.
    current[0].cost.clone()
}
