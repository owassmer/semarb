//! One adversary prices candidate and incumbent on the same outcome.
//! Condition only on live orders which change incumbent wealth. Other
//! fill bits are minimized in their own connected components. Two paths
//! with the same held cash and unfinished joint tests can be merged.
use super::{check_deadline, invalid, q_lt, FactoredDomain, FactoredPoint, Result, Q};
use exact::factored::{
    at_world, joint, scope_minimum, FactoredLeg, FactoredScope, FactoredTerm, ScopeMinimum,
};
use exact::logarithm::log_interval;
use exact::opt::Opt;
use std::collections::BTreeMap;

struct State {
    held: Q,
    value: Q,
    open: Vec<(usize, usize)>,
    point: FactoredPoint,
}

fn fixed_world(
    scope: &FactoredScope,
    w: usize,
    x: &[Q],
    slope: &Q,
    y: &[Q],
    hold: &[Q],
    working: &[usize],
) -> Result<Vec<(Q, ScopeMinimum)>> {
    let mut bits = vec![false; scope.legs.len()];
    let mut options = Vec::new();
    loop {
        check_deadline()?;
        let mut held = scope.base[w].clone();
        let mut base = held.clone();
        let mut legs = Vec::with_capacity(scope.legs.len());
        for (i, leg) in scope.legs.iter().enumerate() {
            let cash = &leg.cash[w];
            if bits[i] {
                held = held.add(&hold[leg.column].mul(cash));
                base = base.add(&x[leg.column].mul(cash));
            }
            let variable = hold[leg.column].is_zero() || cash.is_zero();
            legs.push(FactoredLeg {
                column: leg.column,
                cash: vec![if variable { cash.clone() } else { Q::zero() }],
            });
        }
        let mut terms = Vec::new();
        for term in scope.terms.iter().filter(|t| t.world == w) {
            let fixed = |i: &usize| working.binary_search(i).is_ok();
            if term.legs.iter().any(|i| fixed(i) && !bits[*i]) {
                continue;
            }
            terms.push(FactoredTerm {
                row: term.row,
                world: 0,
                coefficient: term.coefficient.clone(),
                legs: term.legs.iter().copied().filter(|i| !fixed(i)).collect(),
            });
        }
        let local = FactoredScope {
            worlds: 1,
            base: vec![base],
            continuation: vec![Q::zero()],
            legs,
            terms,
        };
        let mut best = at_world(&local, 0, slope, x, y);
        best.world = w;
        for &j in working {
            best.fills[j] = bits[j];
        }
        options.push((held, best));
        let mut carry = true;
        for &i in working {
            bits[i] = !bits[i];
            if bits[i] {
                carry = false;
                break;
            }
        }
        if carry {
            break;
        }
    }
    Ok(options)
}

fn choices(
    scope: &FactoredScope,
    x: &[Q],
    slope: &Q,
    y: &[Q],
    hold: Option<&[Q]>,
    coupled: bool,
) -> Result<Vec<(Q, ScopeMinimum)>> {
    let fixed = hold.is_none_or(|h| {
        scope.base.iter().all(|b| b == &scope.base[0])
            && scope.legs.iter().all(|l| h[l.column].is_zero())
    });
    let common = scope.continuation.iter().all(Q::is_zero);
    if !coupled && fixed && (hold.is_none() || common) {
        let held = if hold.is_some() {
            scope.base[0].clone()
        } else {
            Q::zero()
        };
        return Ok(vec![(held, scope_minimum(scope, slope, x, y))]);
    }
    let mut choices = Vec::new();
    for w in 0..scope.worlds {
        if let Some(h) = hold {
            let working: Vec<_> = scope
                .legs
                .iter()
                .enumerate()
                .filter(|(_, leg)| !h[leg.column].is_zero() && !leg.cash[w].is_zero())
                .map(|(j, _)| j)
                .collect();
            if !working.is_empty() {
                choices.extend(fixed_world(scope, w, x, slope, y, h, &working)?);
                continue;
            }
            let mut best = at_world(scope, w, slope, x, y);
            best.value = best.value.sub(&scope.continuation[w]);
            choices.push((scope.base[w].clone(), best));
        } else {
            choices.push((Q::zero(), at_world(scope, w, slope, x, y)));
        }
    }
    Ok(choices)
}

pub(super) fn least(
    d: &FactoredDomain,
    x: &[Q],
    y: &[Q],
    intercept: &Q,
    slope: &Q,
    against: Option<(&[Q], u64)>,
) -> Result<(Q, FactoredPoint)> {
    let mut states = vec![State {
        held: d.free_wealth.clone(),
        open: joint::root(&d.atoms, y),
        value: intercept.add(&d.free_wealth.mul(slope)),
        point: FactoredPoint {
            worlds: Vec::new(),
            fills: Vec::new(),
        },
    }];
    for (s, scope) in d.scopes.iter().enumerate() {
        check_deadline()?;
        let coupled = states
            .iter()
            .any(|st| st.open.iter().any(|&(a, t)| d.atoms[a].tests[t].scope == s));
        let options = choices(scope, x, slope, y, against.map(|(h, _)| h), coupled)?;
        // An independent, fixed scope contributes one increment to every path.
        if let [(base, local)] = options.as_slice() {
            if !coupled {
                for st in &mut states {
                    st.held = st.held.add(base);
                    st.value = st.value.add(&local.value);
                    st.point.worlds.push(local.world);
                    st.point.fills.push(local.fills.clone());
                }
                continue;
            }
        }
        let mut next: BTreeMap<_, State> = BTreeMap::new();
        for st in states {
            check_deadline()?;
            for (base, local) in &options {
                let (open, debit) = joint::advance(&d.atoms, y, &st.open, s, local.world);
                let value = st.value.add(&local.value).sub(&debit);
                let held = st.held.add(base);
                let key = (open.clone(), crate::qmath::q_to_ratio_string(&held));
                if next
                    .get(&key)
                    .is_some_and(|prior| !q_lt(&value, &prior.value))
                {
                    continue;
                }
                let mut point = st.point.clone();
                point.worlds.push(local.world);
                point.fills.push(local.fills.clone());
                next.insert(
                    key,
                    State {
                        held,
                        open,
                        value,
                        point,
                    },
                );
            }
        }
        states = next.into_values().collect();
    }
    let mut best: Option<(Q, FactoredPoint)> = None;
    for state in states {
        let value = if let Some((_, terms)) = against {
            let Opt::Some { value: log } = log_interval(&state.held, terms) else {
                return Err(invalid("nonpositive incumbent wealth"));
            };
            state.value.sub(&log.upper)
        } else {
            state.value
        };
        if best.as_ref().is_none_or(|(v, _)| q_lt(&value, v)) {
            best = Some((value, state.point));
        }
    }
    best.ok_or_else(|| invalid("empty joint support"))
}
