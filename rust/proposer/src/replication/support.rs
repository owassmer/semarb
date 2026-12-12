//! Sparse certificate for additive, coupled support. A column is a local
//! admissible tuple, never a complete-world row. Each global world induces
//! feasible one-hot marginals: mass one per clique and equal mass on both
//! sides of every named separator event. The LP may admit extra fractional
//! points, so only its dual is a lower bound. The upper witness below is an
//! actual feasible assignment, never an LP point rounded to a putative world.

use super::{project_tuple, FactorGraph, SeparatorMessage};
use crate::qmath::{q_cmp, verdict_to_result, ProposerError};
use exact::num::Q;
use exact::opt::Opt;
use exact::sparse::{
    check_sparse_lp, sparse_transpose_vector, CheckedSparseLp, SparseCoefficient, SparseMatrix,
};
use std::collections::{BTreeMap, BTreeSet};

fn invalid(reason: &str) -> ProposerError {
    ProposerError::InvalidInput(reason.to_owned())
}

/// The incidence is independent of price, and can be reused for repeated
/// costs on this immutable graph. Recompile on any change to support,
/// orientation, tuple order or messages. The primal is checked every time.
pub struct Support<'a> {
    graph: &'a FactorGraph,
    matrix: SparseMatrix,
    rhs: Vec<Q>,
    transfer: Vec<Q>,
    primal: Vec<Q>,
}

impl<'a> Support<'a> {
    pub fn compile(
        graph: &'a FactorGraph,
        messages: &[SeparatorMessage],
        world: &[usize],
    ) -> Result<Self, ProposerError> {
        if graph.cliques.is_empty()
            || world.len() != graph.alphabet_sizes.len()
            || world.iter().zip(&graph.alphabet_sizes).any(|(x, n)| x >= n)
        {
            return Err(invalid("incomplete or foreign support assignment"));
        }
        let mut coefficients = Vec::new();
        let mut offsets = Vec::new();
        let mut primal = Vec::new();
        for (i, c) in graph.cliques.iter().enumerate() {
            if c.vars.iter().any(|&v| v >= world.len())
                || c.vars.iter().collect::<BTreeSet<_>>().len() != c.vars.len()
            {
                return Err(invalid("repeated or foreign factor variable"));
            }
            offsets.push(primal.len());
            let mut seen = BTreeSet::new();
            let mut matched = false;
            for tuple in &c.allowed_tuples {
                if tuple.len() != c.vars.len()
                    || tuple
                        .iter()
                        .zip(&c.vars)
                        .any(|(x, &v)| *x >= graph.alphabet_sizes[v])
                    || !seen.insert(tuple)
                {
                    return Err(invalid("invalid or repeated local assignment"));
                }
                let chosen = tuple.iter().zip(&c.vars).all(|(x, &v)| *x == world[v]);
                matched |= chosen;
                coefficients.push(SparseCoefficient {
                    row: i,
                    column: primal.len(),
                    value: Q::one(),
                });
                primal.push(if chosen { Q::one() } else { Q::zero() });
            }
            if !matched {
                return Err(invalid("global assignment violates factor"));
            }
        }
        let mut rhs = vec![Q::one(); graph.cliques.len()];
        let mut transfer = vec![Q::zero(); graph.cliques.len()];
        for m in messages {
            let ends = [m.from_clique, m.to_clique];
            if ends[0] == ends[1]
                || ends.iter().any(|&i| i >= graph.cliques.len())
                || m.sep_vars.iter().collect::<BTreeSet<_>>().len() != m.sep_vars.len()
                || m.sep_vars
                    .iter()
                    .any(|v| ends.iter().any(|&i| !graph.cliques[i].vars.contains(v)))
            {
                return Err(invalid("invalid separator incidence"));
            }
            let mut rows = BTreeMap::new();
            for (event, delta) in &m.values {
                if event.len() != m.sep_vars.len()
                    || event
                        .iter()
                        .zip(&m.sep_vars)
                        .any(|(x, &v)| *x >= graph.alphabet_sizes[v])
                {
                    return Err(invalid("invalid separator event"));
                }
                rows.insert(event, rhs.len());
                transfer.push(delta.clone());
                rhs.push(Q::zero());
            }
            for i in ends {
                let c = &graph.cliques[i];
                let sign = if i == m.from_clique {
                    Q::one()
                } else {
                    Q::one().neg()
                };
                for (j, t) in c.allowed_tuples.iter().enumerate() {
                    let event = project_tuple(&c.vars, t, &m.sep_vars);
                    if let Some(&row) = rows.get(&event) {
                        coefficients.push(SparseCoefficient {
                            row,
                            column: offsets[i] + j,
                            value: sign.clone(),
                        });
                    }
                }
            }
        }
        coefficients.sort_unstable_by_key(|e| (e.row, e.column));
        let matrix = SparseMatrix {
            rows: rhs.len(),
            columns: primal.len(),
            coefficients,
        };
        Ok(Self {
            graph,
            matrix,
            rhs,
            transfer,
            primal,
        })
    }

    /// The pure kernel checks directly against the original costs, not a
    /// proposer-asserted sum of reparameterized minima. A gap can be real
    /// (e.g. a frustrated cycle). Nothing here licenses issuer support.
    pub fn price(&self, costs: &[Vec<Q>]) -> Result<CheckedSparseLp, ProposerError> {
        if costs.len() != self.graph.cliques.len() {
            return Err(invalid("factor count"));
        }
        let mut dual = self.transfer.clone();
        let adjustment = match sparse_transpose_vector(&self.matrix, &dual) {
            Opt::Some { value } => value,
            Opt::None => return Err(invalid("separator dimensions")),
        };
        let mut cost = Vec::with_capacity(self.matrix.columns);
        for (i, (c, values)) in self.graph.cliques.iter().zip(costs).enumerate() {
            if c.allowed_tuples.len() != values.len() {
                return Err(invalid("tuple count"));
            }
            let start = cost.len();
            dual[i] = values
                .iter()
                .zip(&adjustment[start..])
                .map(|(x, d)| x.sub(d))
                .min_by(q_cmp)
                .ok_or(ProposerError::EmptyWorldSet)?;
            cost.extend_from_slice(values);
        }
        verdict_to_result(check_sparse_lp(
            &self.matrix,
            &self.rhs,
            &cost,
            &self.primal,
            &dual,
        ))
    }
}
