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
        rows.push(json!({"action":i,"tag":a.tag,"legs":a.legs.iter().map(|l|json!({"origin":l.origin,"listing":l.listing,"quantity":ratio(&l.quantity),"limit":ratio(&l.limit),"buy":matches!(l.side,exact::schema::Side::Buy),"book":l.book_seq,"condition":l.condition,"liquidity":l.liquidity})).collect::<Vec<_>>(),"transport_declared":r.transfer.is_some(),"hold_compatible":env.hold_completion().is_ok(),"any_fill_on_listed_paths":bounds}));
    }
    if !r.unavailable.is_empty(){ rows.push(json!({"unavailable":r.unavailable})); }
    Ok(Value::Array(rows))
}

/// The inverse and forward decisions are evaluations of one native program.
/// No price, law, route, reserve or clock comes from a second optimizer.
pub(crate) struct Frontier {
    economics: horizon::Economics,
    envelope: Envelope,
    optimistic: outer::frontier::At,
    solution: outer::Solution,
    cuts: outer::frontier::Paired,
}

pub(crate) struct Identified {
    pub economics: horizon::Economics,
    pub envelope: Envelope,
    pub transport: Transport,
    solution: outer::Solution,
    cuts: outer::frontier::Paired,
    pub bound: outer::frontier::At,
    /// Upper witnesses on the same spendable objective, not on unobserved opportunities.
    pub upper: Q,
    pub relative_upper: Q,
}

fn hypotheses(envelope: &Envelope) -> Vec<Value> {
    envelope.survivors.iter().enumerate().map(|(i, id)| {
        let others = envelope.law.mixtures.get(&i).into_iter().flatten().count();
        json!({"law":i, "id":id, "vertices":1 + others})
    }).collect()
}

fn strict(cuts: &outer::frontier::Paired, mass: &Q) -> Result<bool, String> {
    Ok(cuts.test(mass).map_err(|e| e.to_string())? == outer::frontier::Test::Strict)
}

impl Frontier {
    pub(crate) fn solve(envelope: Envelope) -> Result<Self, String> {
        let q = envelope.query();
        let solution = outer::solve(q.model, q.censored, q.open, q.hold, q.terms, q.support)
            .map_err(|e| e.to_string())?;
        let cuts = q.paired(&solution).map_err(|e| e.to_string())?;
        q.verify_paired(&solution, &cuts)
            .map_err(|e| e.to_string())?;
        let capacity = cuts.positive.iter().chain(&cuts.relative)
            .map(|l| l.capacity.value.neg())
            .reduce(|a, b| a.min(&b))
            .ok_or("empty frontier")?;
        let optimistic = q.paired_at(&solution, &capacity).map_err(|e| e.to_string())?;
        q.verify_at(&solution, &capacity, &optimistic).map_err(|e| e.to_string())?;
        Ok(Self {
            economics: envelope.economics()?,
            envelope,
            optimistic,
            solution,
            cuts,
        })
    }
    /// The maximum adverse completion mass is a strict boundary. The
    /// smallest feasible capacity across laws is inclusive. Do not drop
    /// a law to increase capacity, or round a tie into a positive decision.
    pub(crate) fn boundary(&self) -> Option<Q> {
        self.cuts
            .positive
            .iter()
            .chain(&self.cuts.relative)
            .filter_map(|l| l.adverse.as_ref().map(|a| a.0.clone()))
            .reduce(|a, b| a.max(&b))
    }
    pub(crate) fn at_capacity(&self) -> (&Envelope, &horizon::Economics, &outer::frontier::At) {
        (&self.envelope, &self.economics, &self.optimistic)
    }
    pub(crate) fn receipt(&self) -> Result<Value, String> {
        let (_, economics, optimistic) = self.at_capacity();
        let capacity = &optimistic.mass;
        let limit = self.boundary();
        let rows = |laws: &[outer::frontier::Law]| {
            laws.iter().map(|l|json!({"law":l.id,"capacity":ratio(&l.capacity.value.neg()),"largest_nonpositive_mass":l.adverse.as_ref().map(|(v,_)|ratio(v))})).collect::<Vec<_>>()
        };
        let required = limit.as_ref().map(ratio);
        let possible = strict(&self.cuts, capacity)?;
        let peak = &economics.prefix;
        Ok(
            json!({"event":"whole ordered basket completed and usable by the common horizon",
            "peak_cash_draw":ratio(&peak.cash_draw),"seconds":ratio(&optimistic.elapsed),"required_mass_strictly_above":required,"maximum_compatible_mass":ratio(capacity),
            "possible":possible,"absolute":rows(&self.cuts.positive),"vs_hold":rows(&self.cuts.relative),"review_envelope":self.envelope.review,
            "hypotheses":hypotheses(&self.envelope),
            "at_capacity":{"cost":economics.limits(optimistic)?,"rate_lower":ratio(&optimistic.positive_lower),"vs_hold_lower":ratio(&optimistic.relative_lower)}}),
        )
    }
    /// Reprice exactly one additional settled trial against the verified
    /// paired cuts. Keep both the other simultaneous bound and all original
    /// laws fixed. Do not extrapolate to a different policy or horizon.
    pub(crate) fn learning(&self, transport: &Transport) -> Result<Value, String> {
        let current = strict(&self.cuts, &transport.mass)?;
        let channel = |e: &response::transport::Experiment, other: &Q| -> Result<Value, String> {
            // Test this source on its own, within every law's capacity.
            let ceiling = if e.applicable { Q::one() } else { Q::zero() };
            let compatible = ceiling.min(&self.optimistic.mass);
            let project = |hit| -> Result<Value, String> {
                let mass = e.next(hit)?.max(other);
                let wins = strict(&self.cuts, &mass)?;
                Ok(json!({"completion_lower":ratio(&mass),"beats_hold":wins,"changes_decision":wins != current}))
            };
            Ok(json!({"n":e.n,"hits":e.hits,"alpha":ratio(&e.alpha),"applicable":e.applicable,
                "ceiling":ratio(&ceiling), "compatible_ceiling":ratio(&compatible),
                "beats_hold_at_compatible_ceiling_alone":strict(&self.cuts, &compatible)?,
                "historical_floor_required_strictly_above":self.boundary().as_ref().map(ratio),
                "next_hit":project(true)?,"next_miss":project(false)?}))
        };
        let other = match &transport.paid {
            Some(p) => p.mass.clone(),
            None => Q::zero(),
        };
        Ok(json!({"scope":"one further nonoverlapping trial with fixed costs, horizon, risk and transfer",
            "public":channel(&transport.public, &other)?,
            "paid":transport.paid.as_ref().map(|e|channel(e,&transport.public.mass)).transpose()?}))
    }

    pub(crate) fn identify(self, transport: Transport) -> Result<Identified, String> {
        let q = self.envelope.query();
        let bound = q
            .paired_at(&self.solution, &transport.mass)
            .map_err(|e| e.to_string())?;
        let (upper, relative_upper) = q.ceilings_at(&self.solution, &bound).map_err(|e| e.to_string())?;
        let result = Identified {
            upper,
            relative_upper,
            economics: self.economics,
            envelope: self.envelope,
            transport,
            solution: self.solution,
            cuts: self.cuts,
            bound,
        };
        result.check()?;
        Ok(result)
    }
}

impl Identified {
    pub fn check(&self) -> Result<(), String> {
        let q = self.envelope.query();
        q.verify_paired(&self.solution, &self.cuts)
            .map_err(|e| e.to_string())?;
        if self.bound.mass != self.transport.mass
            || q.ceilings_at(&self.solution, &self.bound).map_err(|e| e.to_string())?
                != (self.upper.clone(), self.relative_upper.clone())
            || self.upper.sub(&self.bound.positive_lower).is_negative()
            || self.relative_upper.sub(&self.bound.relative_lower).is_negative()
        {
            return Err("inconsistent growth bracket or intervention mass".into());
        }
        if strict(&self.cuts, &self.transport.mass)? != self.beats_hold() {
            return Err("inverse frontier and achieved growth disagree".into());
        }
        Ok(())
    }
    pub fn beats_hold(&self) -> bool {
        self.bound.positive_lower.is_positive() && self.bound.relative_lower.is_positive()
    }
    pub fn receipt(&self) -> Value {
        let q = |v: &[Q]| v.iter().map(ratio).collect::<Vec<_>>();
        let witness = |w: &outer::Certificate| json!({"value":ratio(&w.value),"primal":q(&w.primal),"dual":q(&w.dual)});
        let b = &self.bound;
        let mut receipt=json!({"objective":"spendable wealth, paired holding contrast at common horizon","transport":self.transport.receipt,"mass":ratio(&b.mass),"elapsed":ratio(&b.elapsed),"positive_lower":ratio(&b.positive_lower),"relative_lower":ratio(&b.relative_lower),
            "positive":b.positive.iter().map(witness).collect::<Vec<_>>(),"relative":b.relative.iter().map(witness).collect::<Vec<_>>(),
            "hypotheses":hypotheses(&self.envelope),
            "grades":self.envelope.law.grades,"marginals":self.envelope.law.marginals.iter().map(|m|q(m)).collect::<Vec<_>>(),
            "balances":self.envelope.model.states.iter().map(|s|s.pools.iter().map(|p|json!([p.pool_id,ratio(&p.opening_cash)])).collect::<Vec<_>>()).collect::<Vec<_>>()});
        if let Some(review)=&self.envelope.review {
            receipt["review_envelope"]=review.clone();
        }
        if !self.envelope.law.mixtures.is_empty() {
            receipt["other_vertices"]=json!(self.envelope.law.mixtures.iter().map(|(i,rows)|json!([i,rows.iter().map(|v|q(v)).collect::<Vec<_>>()])).collect::<Vec<_>>());
        }
        receipt
    }
}

/// The issued settlement laws, grouped by the hypothesis each is a vertex
/// of. Barycentric coordinates are shared across action and hold inside one
/// hypothesis, never between survivors. Nothing is mixed into a law here.
fn families(
    ids: &[([u8; 32], usize)],
    vertices: Vec<Vec<Q>>,
) -> Result<Vec<horizon::Hypothesis>, String> {
    let n = vertices.first().ok_or("empty settlement law")?.len();
    if n == 0 || ids.len() != vertices.len() {
        return Err("invalid settlement law coordinates".into());
    }
    let mut families: Vec<horizon::Hypothesis> = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    for (&(id, index), vertex) in ids.iter().zip(vertices) {
        if vertex.len() != n || !exact::growth_certificate::probability_law(&vertex) {
            return Err("misaligned settlement vertex".into());
        }
        match families.last_mut().filter(|f| f.id == id) {
            Some(family) if index == family.vertices.len() => family.vertices.push(vertex),
            None if index == 0 && seen.insert(id) => families.push(horizon::Hypothesis {
                id,
                vertices: vec![vertex],
            }),
            _ => return Err("noncontiguous survivor".into()),
        }
    }
    Ok(families)
}

pub(crate) fn settlement(
    r: &Responses<'_>,
    action: usize,
    hold: usize,
) -> Result<horizon::Settlement, String> {
    let env = response::outer::analyze(r, action, hold)?;
    let vertices = env.marginals().map(<[Q]>::to_vec).collect::<Vec<_>>();
    let ids = r.laws().iter().map(|law| (law.id, law.vertex)).collect::<Vec<_>>();
    Ok(horizon::Settlement {
        families: families(&ids, vertices)?,
        review: None,
    })
}

#[test]
fn issued_laws_group_by_hypothesis_unchanged() -> Result<(), String> {
    let quarter = intake::forecast::number("1/4")?;
    let rest = Q::one().sub(&quarter);
    let rows = vec![
        vec![Q::one(), Q::zero()],
        vec![rest.clone(), quarter.clone()],
        vec![quarter, rest],
    ];
    let ids = vec![([1; 32], 0), ([1; 32], 1), ([2; 32], 0)];
    let grouped = families(&ids, rows.clone())?;
    assert!(grouped.len() == 2);
    assert_eq!(grouped[0].id, ids[0].0);
    assert_eq!(grouped[1].id, ids[2].0);
    // Every vertex is the issued law itself: no mass is moved to an
    // outcome the issuer did not put it on.
    assert!(grouped[0].vertices == rows[..2]);
    assert!(grouped[1].vertices == rows[2..]);
    let mut stale = ids.clone();
    stale[2].1 = 1;
    assert!(families(&stale, rows.clone()).is_err());
    stale[2] = ids[0];
    assert!(families(&stale, rows.clone()).is_err());
    let mut short = rows.clone();
    short[1] = vec![Q::one()];
    assert!(families(&ids, short).is_err());
    let mut unnormalized = rows;
    unnormalized[0] = vec![Q::one(), Q::one()];
    assert!(families(&ids, unnormalized).is_err());
    Ok(())
}

pub(crate) fn frontier(
    input: &EconomicInput,
    r: &Responses<'_>,
    p: &Valuation,
    index: usize,
    recovered: &[(Vec<Q>,Q)],
) -> Result<Frontier, String> {
    let action = p.program(index)?.action;
    let settlement = settlement(r, action, p.action_indices[p.hold])?;
    let seconds = proposer::q_ratio_u64(r.horizon_ns, 1_000_000_000).map_err(|e| e.to_string())?;
    // Without a transfer premise this is only an optimistic screen at
    // zero displacement. Such a menu cannot produce Transport evidence.
    let opportunity = match &r.transfer {
        Some(t) => intake::forecast::number(&t.opportunity_cost)?,
        None => Q::zero(),
    };
    Frontier::solve(horizon::build(
        input,
        p,
        &r.assessment().issue().manifest.domain,
        index,
        (seconds,&opportunity),
        settlement,
        recovered,
    )?)
}
