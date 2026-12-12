//! Behavioral partition under a shared translation. Each literal is a comparison
//! of a measured point x_i + d with k_i. Between consecutive k_i - x_i no atom
//! can change. Equalities are their own cells, including coincident boundaries.
//! This gives a complete separating set along this direction without discretizing
//! rates or assuming this is the only admissible deformation of the world.
use super::link::{exercise, half};
use crate::program::Program;
use exact::num::{Cmp, Q};
use std::cmp::Ordering;

pub struct Test<'a> {
    pub program: &'a Program,
    pub point: &'a Q,
    pub threshold: &'a Q,
}

pub struct Cell {
    pub offset: Q,
    pub boundary: bool,
    pub activations: Vec<bool>,
}

fn atomic(p: &Program) -> Result<(), String> {
    let guard = p
        .proposition()
        .and_then(|n| n.arguments.get("when"))
        .and_then(|i| p.nodes().get(i))
        .ok_or("expected a cited question")?;
    if !matches!(guard.kind.as_str(), "lt" | "le" | "eq" | "gt" | "ge")
        || guard
            .arguments
            .values()
            .any(|i| !matches!(p.nodes()[i].kind.as_str(), "observation" | "parameter"))
    {
        return Err("not a translation of an atomic comparison".into());
    }
    Ok(())
}

/// Only after verifying the two bare scalar ports can the compiler exhaust
/// the denotation with three exact evaluations. Includes reversed operands.
pub fn cells(p: &Program) -> Result<[bool; 3], String> {
    atomic(p)?;
    let k = Q::one();
    Ok([
        exercise(p, &Q::zero(), &k)?,
        exercise(p, &k, &k)?,
        exercise(p, &Q::from_u64(2), &k)?,
    ])
}

pub fn partition(tests: &[Test<'_>]) -> Result<Vec<Cell>, String> {
    let mut cuts = Vec::new();
    for test in tests {
        atomic(test.program)?;
        cuts.push(test.threshold.sub(test.point));
    }
    cuts.sort_by(|a, b| match a.compare(b) {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    });
    cuts.dedup();
    let mut out = Vec::new();
    let mut visit = |offset: Q, boundary| -> Result<(), String> {
        let activations = tests
            .iter()
            .map(|t| exercise(t.program, &t.point.add(&offset), t.threshold))
            .collect::<Result<_, _>>()?;
        out.push(Cell {
            offset,
            boundary,
            activations,
        });
        Ok(())
    };
    let mut cuts = cuts.into_iter();
    let mut last = cuts.next().ok_or("empty partition")?;
    visit(last.sub(&Q::one()), false)?;
    for cut in cuts {
        let interior = last.add(&cut).mul(&half());
        visit(last, true)?;
        visit(interior, false)?;
        last = cut;
    }
    visit(last.clone(), true)?;
    visit(last.add(&Q::one()), false)?;
    Ok(out)
}
