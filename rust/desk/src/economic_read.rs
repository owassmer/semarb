//! Fixed-price, common-horizon information acquisition. Split the existing
//! private release model by latent settlement row, not by the price, role,
//! or timing of a future execution. A signal takes the form of a partition
//! of those rows; equal labels (including no answer) force one common action.
//! This is a conditional calculation. A real acquisition additionally needs
//! evidence of price, observability before choice, surviving terms/depth,
//! intervention law and usable cash by the stated horizon.
use super::*;
use exact::{
    amount::ScalarExpr,
    conservation::check_cash_path,
    policy_certificate::{PolicyAction, PolicyCoordinates, PolicyLaw, PolicyModel},
};
use proposer::{
    growth::information::successor::{self, Charge, Prior, Schedule},
    DiscreteLaw,
};

struct Menu {
    model: PolicyModel,
    masks: Vec<Vec<bool>>,
    atoms: Vec<usize>,
    prior: Prior,
}
impl Menu {
    fn schedule(&self) -> Schedule<'_> {
        Schedule {
            model: &self.model,
            unbounded: &self.masks,
            states: &self.atoms,
        }
    }
}

fn disintegrate(p: &Valuation, grades: usize) -> Result<Menu, String> {
    let m = &p.policy.model;
    if grades == 0
        || m.actions.len() != p.programs.len()
        || m.coordinates != PolicyCoordinates::NativeBalances
        || !p.open_executions.is_empty()
    {
        return Err("incomplete native read menu".into());
    }
    let mut model = PolicyModel {
        coordinates: m.coordinates,
        states: Vec::new(),
        actions: Vec::new(),
        laws: m
            .laws
            .iter()
            .map(|h| PolicyLaw {
                law_id: h.law_id,
                probabilities: Vec::new(),
            })
            .collect(),
    };
    let mut masks = Vec::new();
    let mut atoms = Vec::new();
    let mut masses = vec![Vec::new(); m.laws.len()];
    // Every state starts at exactly the same pre-inquiry balances. An
    // unobserved grade cannot affect the pre-read choice or its menu.
    for grade in 0..grades {
        let from_state = model.states.len();
        atoms.push(from_state);
        model.states.push(m.states[0].clone());
        for (i, act) in m.actions.iter().enumerate() {
            let paths = &p.grades[i];
            if act.from_state != 0
                || paths.len() != act.outcomes.len()
                || paths.iter().any(|&g| g >= grades)
            {
                return Err("inconsistent grade population".into());
            }
            let mut indices = Vec::new();
            let mut outcomes = Vec::new();
            let mut mask = Vec::new();
            for (j, _) in paths.iter().enumerate().filter(|(_, g)| **g == grade) {
                indices.push(j);
                let mut out = act.outcomes[j].clone();
                let mut end = m.states[out.next_state].clone();
                out.next_state = model.states.len();
                // Terminal classes are never decision states.
                end.information_class = u64::try_from(out.next_state).map_err(|e| e.to_string())?;
                model.states.push(end);
                outcomes.push(out);
                mask.push(p.censored[i][j]);
            }
            if indices.is_empty() {
                return Err("missing grade/action conditional".into());
            }
            for (h, law) in m.laws.iter().enumerate() {
                let cells: Vec<_> = indices
                    .iter()
                    .map(|&j| law.probabilities[i][j].clone())
                    .collect();
                let mass = sum_postings(&cells);
                if i == 0 {
                    masses[h].push(mass.clone());
                } else if masses[h][grade] != mass {
                    return Err("action changes prior".into());
                }
                // A null grade has no identified conditional. Keep every
                // structural outcome funded; the placeholder distribution
                // is multiplied by exact zero under this same law.
                let conditional = if mass.is_zero() {
                    let mut null = vec![Q::zero(); cells.len()];
                    null[0] = Q::one();
                    null
                } else {
                    cells
                        .iter()
                        .map(|q| q_div(q, &mass).map_err(|e| e.to_string()))
                        .collect::<Result<Vec<_>, _>>()?
                };
                model.laws[h].probabilities.push(conditional);
            }
            model.actions.push(PolicyAction {
                from_state,
                decision_id: act.decision_id,
                outcomes,
            });
            masks.push(mask);
        }
    }
    let mut prior = Prior::new();
    for (law, row) in model.laws.iter().zip(masses) {
        prior.insert(law.law_id, DiscreteLaw::of(row).map_err(|e| e.to_string())?);
    }
    Ok(Menu {
        model,
        masks,
        atoms,
        prior,
    })
}

fn charged(
    before: &Menu,
    signals: &[u64],
    pool: usize,
    charge: &Charge,
) -> Result<PolicyModel, String> {
    let mut model = before.model.clone();
    for (&state, &label) in before.atoms.iter().zip(signals) {
        model.states[state].information_class = label;
    }
    let item = super::super::release::posting(
        charge.occurrence,
        vec![charge.amount.clone()],
        ScalarExpr::Neg {
            a: Box::new(ScalarExpr::Input { name: 0 }),
        },
        charge.amount.neg(),
    );
    for a in &mut model.actions {
        let opening = model.states[a.from_state].pools[pool].opening_cash.clone();
        for out in &mut a.outcomes {
            let path = &mut out.pool_paths[pool];
            path.postings.insert(0, item.clone());
            path.maintenance.insert(0, path.maintenance[0].clone());
            let amounts = path
                .postings
                .iter()
                .map(|x| x.posting.amount.clone())
                .collect::<Vec<_>>();
            model.states[out.next_state].pools[pool].opening_cash =
                checked(check_cash_path(&opening, &amounts, &path.maintenance))?;
        }
    }
    Ok(model)
}

/// The intervened and undisturbed strategies start with the same assets,
/// end on one clock and use the same laws. A debit cannot be financed out
/// of a hypothetical later credit. No order or spending token is returned.
pub(in crate::economic) fn price(
    input: &EconomicInput,
    p: &Valuation,
    signals: &[u64],
    pool_id: u64,
    amount: &Q,
) -> Result<Value, String> {
    if !amount.is_positive() {
        return Err("read needs a positive disclosed debit".into());
    }
    let initial = p
        .policy
        .model
        .states
        .first()
        .ok_or("no opening portfolio")?;
    let pool = initial
        .pools
        .iter()
        .position(|b| b.pool_id == pool_id)
        .ok_or("foreign payer")?;
    let b = input
        .pools
        .iter()
        .find(|b| b.id == pool_id)
        .ok_or("missing keeper payer")?;
    if initial.pools[pool].opening_cash != b.settlement_cash
        || p.cut != input.cut
        || p.source != crate::persistence::input_identity_digest(&input.identity)?
    {
        return Err("changed read portfolio".into());
    }
    let headroom = checked(remaining_commitment(&b.cash, &b.encumbrance))?;
    let room = checked(remaining_commitment(&headroom, amount))?;
    // This comparison holds the menu constant. If payment removes a
    // previously viable program, the same-menu claim no longer applies.
    for action in &p.programs {
        let debit = sum_postings(
            &action
                .instructions
                .iter()
                .filter(|i| i.pool_id == pool_id)
                .map(|i| i.maximum_debit.clone())
                .collect::<Vec<_>>(),
        );
        checked(remaining_commitment(&room, &debit))?;
    }
    let before = disintegrate(p, signals.len())?;
    // Native release occurrence/term IDs start at 1. Reserve 0 solely for
    // the distinct initial debit and reject even an accidental collision.
    if before
        .model
        .actions
        .iter()
        .flat_map(|a| &a.outcomes)
        .flat_map(|o| &o.pool_paths)
        .flat_map(|path| &path.postings)
        .any(|e| e.term.id == 0 || e.occurrence.id == 0)
    {
        return Err("repeated read identity".into());
    }
    let charge = Charge {
        amount: amount.clone(),
        pool: pool_id,
        term: 0,
        occurrence: 0,
        headroom,
    };
    let after = charged(&before, signals, pool, &charge)?;
    let base = before.schedule();
    let paid = Schedule {
        model: &after,
        unbounded: &before.masks,
        states: &before.atoms,
    };
    let terms = p.policy.log_terms;
    let result = successor::compare(&base, &paid, &before.prior, &Q::zero(), terms)
        .map_err(|e| e.to_string())?;
    let cash = result
        .cash
        .ok_or("requires a common uncensored native release clock")?;
    let funded =
        match successor::funded_net(&base, &paid, &before.prior, &Q::zero(), terms, &charge) {
            Ok(net) => json!({"net":qs(&net)}),
            Err(reason) => json!({"refused":reason.to_string()}),
        };
    let policy = result
        .informed
        .policy
        .iter()
        .map(|(class, weights)| {
            json!([
                class,
                weights
                    .iter()
                    .map(|(id, q)| json!([id, qs(q)]))
                    .collect::<Vec<_>>()
            ])
        })
        .collect::<Vec<_>>();
    Ok(
        json!({"price":qs(amount),"payer":pool_id,"seconds":qs(&cash.seconds),"signals":signals,"after_policy":policy,
        "net_improvement_nats":[qs(&result.improvement.lower),qs(&result.improvement.upper)],
        "best_committed_cash_change":qs(&cash.best_committed),"selected_net_cash_change":qs(&cash.selected),"conditional_funding":funded}),
    )
}
