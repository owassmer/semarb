//! The student proposes continuations of an independently extracted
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
    /// None iff every required cell was already covered by the caller's
    /// provisions. A score is neither a likelihood nor a guarantee.
    pub inferred: Option<(usize, i64)>,
}
pub struct Inquiry {
    pub candidates: Vec<Completion>,
    pub unresolved: BTreeMap<usize, Vec<Vec<usize>>>,
    /// An actual feasible witness against each incompatible completion.
    pub conflicts: BTreeMap<usize, Bindings>,
}
impl Model {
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
        for cite in provisions
            .requirements
            .iter()
            .flat_map(|r| &r.evidence)
            .chain(provisions.flows.iter().flat_map(|f| &f.evidence))
        {
            let layer = layers
                .iter()
                .find(|l| l.original().version() == &cite.original().version)
                .ok_or("foreign governing layer")?;
            if layer.text_at(cite).map_err(|e| e.to_string())?.is_empty() {
                return Err("empty governing citation".into());
            }
        }
        let source = Source::read(&layers.iter().collect::<Vec<_>>())?;
        self.complete(&source, keys, provisions, support, fixed)
    }

    /// Demand the *same* inventory, output keys and clocks. Learned cash
    /// only occupies uncovered cells; an inactive implication remains
    /// inactive. Never infer a new entitlement from a missing payment.
    pub fn complete(
        &self,
        source: &Source,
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
            unresolved: BTreeMap::new(),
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
        let chart = self.chart(source, keys)?;
        open.unresolved = chart.unresolved;
        for p in chart.predictions {
            let mut joint = provisions.clone();
            joint.flows.extend_from_slice(&p.graph.flows);
            if let Some(f) = joint.audit(support, fixed)? {
                open.conflicts.insert(p.program, f.history);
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
                inferred: Some((p.program, p.score)),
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
        if !self.unresolved.is_empty() {
            return Err("unresolved program arguments".into());
        }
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
