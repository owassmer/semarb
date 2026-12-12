//! Lift calibrated settlement evidence into complete and incomplete execution
//! at a common spendable horizon. Couple adversarially; a violation of the
//! transport hypothesis affects growth, never hard funding.
use super::response::{self, Responses};
use crate::economic::release::Valuation;
use crate::economic::{
    release::horizon::{self, Envelope},
    EconomicInput,
};
use exact::num::Q;
use proposer::{growth::outer, q_to_ratio_string as ratio};
use response::transport::Transport;
use serde_json::{json, Value};

/// Diagnostic under only the settlement restriction. Do not license a trading
/// action from either endpoint, even when all of its *listed* paths have fills.
pub fn marginal_audit(r: &Responses<'_>) -> Result<Value, String> {
    let hold = r
        .actions()
        .iter()
        .position(|a| a.legs.is_empty())
        .ok_or("missing hold")?;
    let mut rows = Vec::new();
    for (i, a) in r.actions().iter().enumerate() {
        if i == hold {
            continue;
        }
        let env = response::outer::analyze(r, i, hold)?;
        let event = a
            .outcomes
            .iter()
            .map(|p| p.fills.iter().any(|f| !f.is_empty()))
            .collect::<Vec<_>>();
        let bounds=match env.event(&event){
            Ok(v)=>json!(v.iter().map(|q|json!({"id":q.id,"vertex":q.vertex,"lower":ratio(&q.lower),"upper":ratio(&q.upper)})).collect::<Vec<_>>()),
            Err(reason)=>json!({"support_obligation":reason}),
        };
        rows.push(json!({"action":i,"tag":a.tag,"hold_compatible":env.hold_completion().is_ok(),"any_fill_on_listed_paths":bounds}));
    }
    Ok(Value::Array(rows))
}

pub(crate) struct Identified {
    pub envelope: Envelope,
    pub transport: Transport,
    solution: outer::Solution,
    pub bound: outer::frontier::At,
}
impl Identified {
    pub fn check(&self) -> Result<(), String> {
        self.envelope
            .query()
            .verify_at(&self.solution, &self.transport.mass, &self.bound)
            .map_err(|e| e.to_string())
    }
    pub fn beats_hold(&self) -> bool {
        self.bound.positive_lower.is_positive() && self.bound.relative_lower.is_positive()
    }
    pub fn receipt(&self) -> Value {
        let q = |v: &[Q]| v.iter().map(ratio).collect::<Vec<_>>();
        let witness = |w: &outer::Certificate| json!({"value":ratio(&w.value),"primal":q(&w.primal),"dual":q(&w.dual)});
        let b = &self.bound;
        json!({"objective":"spendable wealth, paired holding contrast at common horizon","transport":self.transport.receipt,"mass":ratio(&b.mass),"elapsed":ratio(&b.elapsed),"positive_lower":ratio(&b.positive_lower),"relative_lower":ratio(&b.relative_lower),
            "positive":b.positive.iter().map(witness).collect::<Vec<_>>(),"relative":b.relative.iter().map(witness).collect::<Vec<_>>(),
            "grades":self.envelope.law.grades,"marginals":self.envelope.law.marginals.iter().map(|m|q(m)).collect::<Vec<_>>(),
            "balances":self.envelope.model.states.iter().map(|s|s.pools.iter().map(|p|json!([p.pool_id,ratio(&p.opening_cash)])).collect::<Vec<_>>()).collect::<Vec<_>>()})
    }
}

pub(crate) fn identify(
    input: &EconomicInput,
    r: &Responses<'_>,
    p: &Valuation,
    index: usize,
    transport: Transport,
) -> Result<Identified, String> {
    let action = p.program(index)?.action;
    let env = response::outer::analyze(r, action, p.action_indices[p.hold])?;
    let marginals = env.marginals().map(<[Q]>::to_vec).collect();
    let seconds =
        proposer::q_ratio_u64(transport.horizon, 1_000_000_000).map_err(|e| e.to_string())?;
    let envelope = horizon::build(
        input,
        p,
        &r.assessment().issue().manifest.domain,
        index,
        seconds,
        &transport.opportunity,
        marginals,
    )?;
    let q = envelope.query();
    let solution = outer::solve(q.model, q.censored, q.open, q.hold, q.terms, q.support)
        .map_err(|e| e.to_string())?;
    let bound = q
        .paired_at(&solution, &transport.mass)
        .map_err(|e| e.to_string())?;
    let result = Identified {
        envelope,
        transport,
        solution,
        bound,
    };
    result.check()?;
    Ok(result)
}
