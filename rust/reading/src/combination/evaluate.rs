//! One projection for valuation and replay. Every award, eligibility flag and
//! activation comes from exact::circuit::check, including the partial prefixes.
use super::{
    circuit::Field,
    network::Instance,
    timeline::{Statement, Status},
    terms::{Effect, Program, Qualification},
};
use exact::{certificate::Verdict, num::Q, opt::Opt};
use std::collections::BTreeMap;

#[derive(Clone, PartialEq, Eq)]
pub enum Action {
    Wait,
    Review,
    Void,
    Return(Q),
    Pay(Q, Option<Q>),
}

/// Outcome of the parent under one joint assignment. Keep the branch index:
/// it identifies the applicable clause and its timing and precedence. A child
/// exception is evidence on that child, not permission to void its parent.
pub enum Resolution<'a> {
    Branches(Vec<(usize, Action)>),
    Exceptions(BTreeMap<&'a view::Key, &'a Status>),
}

impl Instance {
    /// Look up each original selection against the same shared map. Even
    /// opposite selections on the same claim refer to the same determination.
    pub fn resolve<'a>(
        &self,
        outcomes: &'a BTreeMap<view::Key, Status>,
        facts: &BTreeMap<&str, Q>,
    ) -> Result<Resolution<'a>, String> {
        let mut selected = Vec::with_capacity(self.declaration().legs.len());
        let mut exceptions = BTreeMap::new();
        for leg in &self.declaration().legs {
            let (key, status) = outcomes.get_key_value(&leg.market).ok_or("missing constituent evidence")?;
            status.validate()?;
            match status {
                Status::Settled { .. } => selected.push(status.selected(leg.outcome).cloned()),
                Status::Open => selected.push(None),
                Status::Voided | Status::Review => { exceptions.insert(key, status); }
            }
        }
        if !exceptions.is_empty() {
            return Ok(Resolution::Exceptions(exceptions));
        }
        evaluate(self.program(), &selected, facts).map(Resolution::Branches)
    }
}

pub fn inputs(
    p: &Program,
    selected: &[Option<Q>],
    facts: &BTreeMap<&str, Q>,
) -> Result<Vec<Opt<Q>>, String> {
    if selected.len() != p.parameters.arity {
        return Err("different arity".into());
    }
    p.circuit
        .inputs()
        .iter()
        .map(|port| {
            let value = match port.field {
                Field::Determined(i) => Some(
                    if selected.get(i).ok_or("bad determined index")?.is_some() {
                        Q::one()
                    } else {
                        Q::zero()
                    },
                ),
                Field::Selected(i) => selected.get(i).ok_or("bad input index")?.clone(),
                Field::Fact(i) | Field::Amount(i) => facts
                    .get(p.facts.get(&i).ok_or("unknown fact")?.as_str())
                    .cloned(),
            };
            Ok(match value {
                None => Opt::None,
                Some(value) => Opt::Some { value },
            })
        })
        .collect()
}

pub fn evaluate(
    p: &Program,
    selected: &[Option<Q>],
    facts: &BTreeMap<&str, Q>,
) -> Result<Vec<(usize, Action)>, String> {
    let bindings = inputs(p, selected, facts)?;
    let mut amounts = match p.check(&bindings) {
        Verdict::Established { checked } => checked.into_iter(),
        Verdict::Rejected { .. } => return Err("kernel rejected settlement projection".into()),
        Verdict::Refuted { .. } => return Err("kernel refuted settlement projection".into()),
    };
    let mut read = |active| match (active, amounts.next()) {
        (true, Some(Opt::Some { value })) => Ok(Some(value)),
        (false, Some(Opt::None)) => Ok(None),
        _ => Err("guard/projection mismatch"),
    };
    for name in p.qualifications().keys() {
        let v = read(true)?.ok_or("missing predicate")?;
        if matches!(name, Qualification::Required(_)) && v.is_zero() {
            return Err(format!("unsatisfied {name:?}"));
        }
    }
    let mut active = vec![];
    for (i, clause) in p.branches().iter().enumerate() {
        let on = !read(true)?.ok_or("missing guard")?.is_zero();
        let effect = match clause.effect {
            Effect::RemainOpen => Some(Action::Wait),
            Effect::Void => Some(Action::Void),
            Effect::Review => Some(Action::Review),
            Effect::Return { .. } => read(on)?.map(Action::Return),
            Effect::Pay { no, .. } => {
                let y = read(on)?;
                let n = if no.is_some() { read(on)? } else { None };
                y.map(|v| Action::Pay(v, n))
            }
        };
        if on {
            active.push((i, effect.ok_or("empty active effect")?));
        }
    }
    if active.is_empty() || amounts.next().is_some() {
        return Err("incomplete consequence".into());
    }
    Ok(active)
}
