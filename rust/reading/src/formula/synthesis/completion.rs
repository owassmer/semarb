//! Check proposed continuations against an independently extracted
//! obligation inventory. Cited clauses retain their entire scope, not
//! just the histories that happened to occur in a teaching table.
use super::*;
use crate::formula::{
    expression::truth,
    graph::{and, not, or},
    Violation,
};

pub struct Completion {
    pub graph: Graph,
    /// Index in the source proposals, absent for already complete provisions.
    pub inferred: Option<usize>,
}
pub struct Inquiry {
    pub candidates: Vec<Completion>,
    /// An actual feasible witness against each incompatible completion.
    pub conflicts: BTreeMap<usize, Bindings>,
}
impl Solutions {
    /// The public subscriber supplies only applicable layers at this cut.
    /// Each existing citation must resolve there too. In particular a prior
    /// version's exact amounts cannot be used after its withdrawal.
    pub fn in_scope(
        &self,
        scope: &crate::corpus::Closure<'_>,
        keys: &[FlowKey],
        provisions: &Graph,
        support: &[ValueExpr],
        fixed: &Bindings,
    ) -> Result<Inquiry, String> {
        if !scope.owed.is_empty() || !scope.disputed.is_empty() || !scope.unread.is_empty() {
            return Err("incomplete governing scope".into());
        }
        let layers = scope
            .documents
            .iter()
            .map(|d| SourceText::read(d).map_err(|e| e.to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        for graph in std::iter::once(provisions).chain(&self.graphs) {
            for cite in graph
                .requirements
                .iter()
                .flat_map(|r| &r.evidence)
                .chain(graph.flows.iter().flat_map(|f| &f.evidence))
            {
                let layer = layers
                    .iter()
                    .find(|l| l.original().version() == &cite.original().version)
                    .ok_or("foreign governing layer")?;
                if layer.text_at(cite).map_err(|e| e.to_string())?.is_empty() {
                    return Err("empty governing citation".into());
                }
            }
        }
        self.complete(keys, provisions, support, fixed)
    }

    /// Demand the *same* inventory, output keys and clocks. Learned cash
    /// only occupies uncovered cells; an inactive implication remains
    /// inactive. Never infer a new entitlement from a missing payment.
    pub fn complete(
        &self,
        keys: &[FlowKey],
        provisions: &Graph,
        support: &[ValueExpr],
        fixed: &Bindings,
    ) -> Result<Inquiry, String> {
        let mut seen = BTreeSet::new();
        for k in keys {
            if !seen.insert(&k.obligation)
                || !provisions
                    .requirements
                    .iter()
                    .any(|r| r.obligation == k.obligation)
            {
                return Err("unmatched obligation".into());
            }
        }
        if seen.len() != provisions.requirements.len()
            || provisions.flows.iter().any(|f| !keys.contains(&f.key))
        {
            return Err("foreign output port".into());
        }
        let mut open = Inquiry {
            candidates: vec![],
            conflicts: BTreeMap::new(),
        };
        match provisions.audit(support, fixed)? {
            None => {
                open.candidates.push(Completion {
                    graph: provisions.clone(),
                    inferred: None,
                });
                return Ok(open);
            }
            Some(f) if matches!(f.violation, Violation::Missing(_)) => (),
            Some(f) => return Err(format!("contradictory scope: {:?}", f.violation)),
        }
        // Audit the union *before* substituting. A completion that would
        // contradict an already-covered region is not a compatible law.
        for (index, graph) in self.graphs.iter().enumerate() {
            if graph.flows.len() != keys.len()
                || keys
                    .iter()
                    .any(|k| !graph.flows.iter().any(|f| &f.key == k))
            {
                return Err("candidate inventory or clock differs from declaration".into());
            }
            let mut joint = provisions.clone();
            joint.flows.extend_from_slice(&graph.flows);
            if let Some(f) = joint.audit(support, fixed)? {
                open.conflicts.insert(index, f.history);
                continue;
            }
            for f in &mut joint.flows[provisions.flows.len()..] {
                let covered = provisions
                    .flows
                    .iter()
                    .filter(|g| g.key == f.key)
                    .fold(truth(false), |a, g| or(a, g.when.clone()));
                f.when = and(f.when.clone(), not(covered));
            }
            if joint.audit(support, fixed)?.is_some() {
                return Err("completion changed payment coverage".into());
            }
            open.candidates.push(Completion {
                graph: joint,
                inferred: Some(index),
            });
        }
        Ok(open)
    }
}
impl Inquiry {
    /// Public::refresh_with accepts one conditional graph. Return one
    /// only if every surviving proposal has the same economic effects.
    /// A chosen candidate never enters issuer-certified support.
    pub fn consensus(&self) -> Result<Graph, String> {
        let first = self.candidates.first().ok_or("no compatible program")?;
        // Do not export a whole graph on the strength of agreement
        // under a restricted history or a selected measurement.
        for p in &self.candidates {
            if p.graph.audit(&[], &Bindings::new())?.is_some() {
                return Err("conditional-only scope".into());
            }
        }
        if self
            .challenge(&[], &Bindings::new(), |_, _| Q::one())?
            .is_some()
        {
            return Err("different attainable payments; retain joint alternatives".into());
        }
        Ok(first.graph.clone())
    }
    pub fn challenge(
        &self,
        support: &[ValueExpr],
        fixed: &Bindings,
        utility: impl Fn(&Awards, &Awards) -> Q,
    ) -> Result<Option<Challenge>, String> {
        let graphs = self
            .candidates
            .iter()
            .map(|c| c.graph.clone())
            .collect::<Vec<_>>();
        challenge(&graphs, support, fixed, utility)
    }
}
