//! A reading choice is made once, not once per payment or per position.
//! Compare the two sets of complete vectors, never their marginal hulls.
use super::{
    expression::truth,
    graph::{and, or},
    separate::witness,
    Awards, Bindings, Graph, ValueExpr,
};

pub struct Separation {
    pub history: Bindings,
    pub left: Vec<Awards>,
    pub right: Vec<Awards>,
}
fn image(graphs: &[Graph], h: &Bindings) -> Result<Vec<Awards>, String> {
    let mut results = vec![];
    for g in graphs {
        let v = g.evaluate(h)?;
        if !results.contains(&v) {
            results.push(v);
        }
    }
    Ok(results)
}
/// Exists a world and an interpretation on one side whose entire vector
/// differs from every interpretation on the other. All inequalities must
/// hold for one assignment, including facts shared across interpretations.
pub fn separate(
    left: &[Graph],
    right: &[Graph],
    domain: &[ValueExpr],
    fixed: &Bindings,
) -> Result<Option<Separation>, String> {
    if left.is_empty() || right.is_empty() {
        return Err("no candidate interpretation".into());
    }
    for g in left.iter().chain(right) {
        if let Some(bad) = g.audit(domain, fixed)? {
            return Err(format!("invalid reading: {:?}", bad.violation));
        }
    }
    for (a, b) in [(left, right), (right, left)] {
        for g in a {
            let mut query = domain.to_vec();
            let different = b.iter().fold(truth(true), |goal, k| {
                and(goal, or(g.not_in(k), k.not_in(g)))
            });
            query.push(different);
            if let Some(mut history) = witness(&query, fixed)? {
                for k in left.iter().chain(right) {
                    k.fill(&mut history);
                }
                let left = image(left, &history)?;
                let right = image(right, &history)?;
                if left.iter().all(|x| right.contains(x)) && right.iter().all(|x| left.contains(x))
                {
                    return Err("counterexample failed joint replay".into());
                }
                return Ok(Some(Separation {
                    history,
                    left,
                    right,
                }));
            }
        }
    }
    Ok(None)
}
