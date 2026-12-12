//! What a settlement law implies about an intervention event in the
//! supplied path support, *without* the forecaster's execution weights.
//!
//! This is an identification calculation, not a transfer or coverage
//! license. Missing support is not evidence of impossibility. In particular,
//! never infer a minimum fill rate from a menu that omitted the hold path.
//! Any stronger constraint requires independent publisher or intervention
//! evidence. No observed clock here implies usable cash.

use super::{HoldCompletion, Responses};
use exact::{growth_certificate::probability_law, num::Q};
use std::collections::BTreeSet;

pub struct Bounds {
    pub id: [u8; 32],
    pub vertex: usize,
    pub lower: Q,
    pub upper: Q,
    /// Joint masses in the original action's outcome order. These are
    /// distinct extremizers, not simultaneous evidence for other events.
    pub minimizer: Vec<Q>,
    pub maximizer: Vec<Q>,
}

struct Marginal {
    id: [u8; 32],
    vertex: usize,
    grades: Vec<Q>,
}

pub struct Envelope {
    action: usize,
    grade: Vec<usize>,
    laws: Vec<Marginal>,
    hold: Result<HoldCompletion, String>,
}

fn project(grade: &[usize], path: &[Q], size: usize) -> Result<Vec<Q>, String> {
    if grade.len() != path.len() || !probability_law(path) {
        return Err("invalid intervention measure".into());
    }
    let mut result = vec![Q::zero(); size];
    for (&g, q) in grade.iter().zip(path) {
        let p = result.get_mut(g).ok_or("foreign settlement row")?;
        *p = p.add(q);
    }
    Ok(result)
}

/// Bind the action index and all vertices to the authenticated assessment.
/// Do not identify laws by list position alone. Conditioning on a common
/// fixing assumes the act itself cannot change that fixing distribution.
pub fn analyze(r: &Responses<'_>, action: usize, hold: usize) -> Result<Envelope, String> {
    let a = r.actions().get(action).ok_or("foreign action")?;
    let base = r.actions().get(hold).ok_or("foreign hold")?;
    if a.legs.is_empty() || !base.legs.is_empty() || r.laws().is_empty() {
        return Err("invalid intervention or hold".into());
    }
    let n = r.assessment().issue().manifest.domain.rows.len();
    let grade = a
        .outcomes
        .iter()
        .map(|p| p.settlement_row)
        .collect::<Vec<_>>();
    let mut laws = Vec::with_capacity(r.laws().len());
    let mut ids = BTreeSet::new();
    for h in r.assessment().survivors() {
        let projection = &h.domain.projection;
        let width = projection.first().ok_or("empty settlement domain")?.len();
        if !ids.insert(h.id)
            || width == 0
            || projection.len() != n
            || projection.iter().any(|row| row.len() != width)
        {
            return Err("ambiguous settlement vertex family".into());
        }
        for vertex in 0..width {
            let law = r
                .laws()
                .get(laws.len())
                .ok_or("missing intervention vertex")?;
            let grades = projection
                .iter()
                .map(|row| row[vertex].clone())
                .collect::<Vec<_>>();
            if law.id != h.id
                || law.vertex != vertex
                || !probability_law(&grades)
                || project(
                    &grade,
                    law.probabilities
                        .get(action)
                        .ok_or("missing action masses")?,
                    n,
                )? != grades
            {
                return Err("intervention changed the settlement vertex".into());
            }
            laws.push(Marginal {
                id: h.id,
                vertex,
                grades,
            });
        }
    }
    if laws.len() != r.laws().len() {
        return Err("unmatched intervention vertex".into());
    }
    Ok(Envelope {
        action,
        grade,
        laws,
        hold: r.hold_completion(),
    })
}

impl Envelope {
    pub fn action(&self) -> usize {
        self.action
    }
    pub fn grades(&self) -> &[usize] {
        &self.grade
    }
    pub fn marginals(&self) -> impl Iterator<Item = &[Q]> {
        self.laws.iter().map(|h| h.grades.as_slice())
    }

    /// A negative control for the whole menu. Failure to construct this
    /// witness is an open support obligation, not a positive trade signal.
    pub fn hold_completion(&self) -> Result<&HoldCompletion, String> {
        self.hold.as_ref().map_err(Clone::clone)
    }

    /// Sharp extrema on the declared path lists. A grade's mass is forced
    /// into the event iff every path for that grade lies inside. Any one
    /// compatible path suffices for the upper bound, even if the execution
    /// model gave it weight zero. Never drop a structural zero-mass grade.
    pub fn event(&self, mask: &[bool]) -> Result<Vec<Bounds>, String> {
        self.hold_completion()?;
        extrema(&self.grade, &self.laws, mask)
    }
}

fn extrema(grade: &[usize], laws: &[Marginal], mask: &[bool]) -> Result<Vec<Bounds>, String> {
    if mask.len() != grade.len() {
        return Err("event mask dimensions".into());
    }
    let n = laws.first().ok_or("no settlement laws")?.grades.len();
    let mut choices = vec![[None, None]; n];
    for (i, (&g, &inside)) in grade.iter().zip(mask).enumerate() {
        let pair = choices.get_mut(g).ok_or("foreign event grade")?;
        pair[usize::from(inside)].get_or_insert(i);
    }
    let mut bounds = Vec::with_capacity(laws.len());
    for law in laws {
        if law.grades.len() != n || !probability_law(&law.grades) {
            return Err("invalid settlement probabilities".into());
        }
        let mut minimizer = vec![Q::zero(); grade.len()];
        let mut maximizer = minimizer.clone();
        let mut lower = Q::zero();
        let mut upper = Q::zero();
        for (&[out, inside], mass) in choices.iter().zip(&law.grades) {
            let lo = out.or(inside).ok_or("unrepresented settlement grade")?;
            let hi = inside.or(out).ok_or("unrepresented settlement grade")?;
            minimizer[lo] = mass.clone();
            maximizer[hi] = mass.clone();
            if mask[lo] {
                lower = lower.add(mass);
            }
            if mask[hi] {
                upper = upper.add(mass);
            }
        }
        if project(grade, &minimizer, n)? != law.grades
            || project(grade, &maximizer, n)? != law.grades
        {
            return Err("event witness lost settlement mass".into());
        }
        bounds.push(Bounds {
            id: law.id,
            vertex: law.vertex,
            lower,
            upper,
            minimizer,
            maximizer,
        });
    }
    Ok(bounds)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn optional_forced_and_impossible_share_one_grade_distribution() {
        let laws = [
            Marginal {
                id: [1; 32],
                vertex: 0,
                grades: vec![
                    Q::from_u64_ratio(
                        exact::num::Sign::Pos,
                        1,
                        exact::num::PosMag::from_u64(2).unwrap()
                    );
                    2
                ],
            },
            Marginal {
                id: [1; 32],
                vertex: 1,
                grades: vec![Q::one(), Q::zero()],
            },
        ];
        let grades = [1, 0, 0];
        let b = extrema(&grades, &laws, &[true, true, false]).unwrap();
        assert!(b[0].lower == laws[0].grades[1] && b[0].upper == Q::one());
        assert!(b[1].lower.is_zero() && b[1].upper == Q::one());
        assert!(b[1].minimizer == [Q::zero(), Q::zero(), Q::one()]);
        assert!(b[1].maximizer == [Q::zero(), Q::one(), Q::zero()]);
        assert!(extrema(&grades, &laws, &[false; 2]).is_err());
        assert!(extrema(&[0, 0], &laws[1..], &[false; 2]).is_err());
        assert!(extrema(&[2, 0, 1], &laws, &[false; 3]).is_err());
        assert!(project(&[0, 1], &[Q::one(), Q::one()], 2).is_err());
    }
}
