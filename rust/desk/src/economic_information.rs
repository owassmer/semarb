//! Private economics of buying an observation. Two different questions:
//! what could perfect information possibly add to this issued menu, and
//! what would a successor policy have to earn if the probe locks its cap?
//! Neither question assumes the next menu, or even this one, will still
//! be executable after observing the intervention.
#[path = "economic_read.rs"]
pub mod read;
use super::{checked, name, opt, qs, release::Valuation, EconomicInput};
use crate::settlement::{
    arm::{Citation, PublicArm},
    response::Responses,
};
use exact::{
    certificate::{check_voi_claim, Verdict},
    conservation::{remaining_commitment, sum_postings},
    funding::Funded,
    logarithm::{log_interval, LogInterval},
    num::Q,
    policy_certificate::derive_path_gains,
};
use proposer::qmath::q_div;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use view::{scoped_key, View};

fn lock_cost(cash: &Q, cap: &Q, terms: u64) -> Result<LogInterval, String> {
    if cap.is_negative() {
        return Err("negative commitment".into());
    }
    let free = checked(remaining_commitment(cash, cap))?;
    if !free.is_positive() {
        return Err("no remaining positive cash floor".into());
    }
    if cap.is_zero() {
        return Ok(LogInterval {
            lower: Q::zero(),
            upper: Q::zero(),
        });
    }
    let ratio = q_div(cash, &free).map_err(|e| e.to_string())?;
    opt(log_interval(&ratio, terms), "log cost outside domain")
}

/// Dominates every signal-conditioned policy on the supplied path set:
/// give the chooser both the fixing and the best execution *within* that
/// fixing. Holding is available without the signal. No common random seed
/// across actions, fill probability or independence assumption required.
/// The difference of robust optima is bounded above by the largest
/// law-wise difference, NOT the smallest. Missing paths would invalidate
/// use of this ceiling beyond the supplied menu.
fn oracle(r: &Responses<'_>, p: &Valuation) -> Result<(Q, Q, Value), String> {
    let model = &p.policy.model;
    let gains = checked(derive_path_gains(model, p.policy.log_terms))?;
    if model.actions.len() != p.programs.len() || model.laws.len() != r.laws().len() {
        return Err("foreign information menu".into());
    }
    let mut best = BTreeMap::<usize, (Q, Q)>::new();
    let mut baseline = Vec::new();
    for (i, program) in p.programs.iter().enumerate() {
        let action = &model.actions[i];
        let paths = &r
            .actions()
            .get(program.action)
            .ok_or("unbound response action")?
            .outcomes;
        if paths.len() != action.outcomes.len() || action.from_state != 0 {
            return Err("misaligned response outcomes".into());
        }
        for (j, (path, outcome)) in paths.iter().zip(&action.outcomes).enumerate() {
            let cash = sum_postings(
                &model.states[outcome.next_state]
                    .pools
                    .iter()
                    .map(|x| x.opening_cash.clone())
                    .collect::<Vec<_>>(),
            );
            let gain = &gains[i][j];
            let pair = best
                .entry(path.settlement_row)
                .or_insert_with(|| (cash.clone(), gain.upper.clone()));
            pair.0 = pair.0.max(&cash);
            pair.1 = pair.1.max(&gain.upper);
            if i == p.hold {
                baseline.push((path.settlement_row, cash, gain.lower.clone()));
            }
        }
    }
    if baseline.is_empty() {
        return Err("missing undisturbed hold".into());
    }
    let mut upper = Q::zero();
    let mut log_upper = Q::zero();
    let mut rows = Vec::new();
    for (law, issued) in model.laws.iter().zip(r.laws()) {
        let masses = &law.probabilities[p.hold];
        let mut cash = Q::zero();
        let mut log = Q::zero();
        for ((grade, w, g), mass) in baseline.iter().zip(masses) {
            let (top, high) = &best[grade];
            cash = cash.add(&mass.mul(&top.sub(w)));
            log = log.add(&mass.mul(&high.sub(g)));
        }
        upper = upper.max(&cash);
        log_upper = log_upper.max(&log);
        rows.push(json!({"law":issued.id,"vertex":issued.vertex,"cash":qs(&cash),"nats":qs(&log)}));
    }
    Ok((upper, log_upper, Value::Array(rows)))
}

/// Price the difference between *seeing* the answer and choosing the
/// best fixed basket, not the difference between hindsight and inaction.
/// This uses only the public experiment, including zero-probability paths.
/// It is meaningful even on a recorder with no private cash accounts.
pub fn public_premium(r: &Responses<'_>) -> Result<Value, String> {
    let a = r.assessment();
    let domain = &a.issue().manifest.domain;
    let completion = r.hold_completion()?;
    let actions = r.actions();
    let hold = &actions[completion.hold];
    let mut marginals = Vec::new();
    for law in &completion.laws {
        let mut grade = vec![Q::zero(); domain.rows.len()];
        for (path, mass) in hold
            .outcomes
            .iter()
            .zip(&law.probabilities[completion.hold])
        {
            grade[path.settlement_row] = grade[path.settlement_row].add(mass);
        }
        marginals.push(grade);
    }
    let gross = super::release::gross_paths(a.view(), domain, actions)?;
    let mut changes = Vec::new();
    let mut unit = None;
    let mut tags = Vec::new();
    for (i, (basket, by_asset)) in actions.iter().zip(&gross).enumerate() {
        if i == completion.hold {
            continue;
        }
        if by_asset.len() != 1 {
            return Err("information requires an explicit common numeraire".into());
        }
        let (asset, paths) = by_asset.first_key_value().ok_or("missing native unit")?;
        if unit.replace(asset).is_some_and(|old| old != asset) {
            return Err("unconverted information price".into());
        }
        let mut cells = vec![Vec::new(); domain.rows.len()];
        for (o, amount) in basket.outcomes.iter().zip(paths) {
            cells[o.settlement_row].push(amount.clone());
        }
        changes.push(cells);
        tags.push(&basket.tag);
    }
    let solution = proposer::growth::clairvoyance::maximum_premium(&changes, &marginals)
        .map_err(|e| e.to_string())?;
    let winners = solution
        .winners
        .iter()
        .map(|(g, i, m)| json!([g, tags[*i], qs(m)]))
        .collect::<Vec<_>>();
    Ok(
        json!({"unit":unit,"scope":"gross terminal increments on listed fills only, free within-grade cross-action coupling, no effect on fixing, no subsidy or delay cost; not a price for later opportunities, tail fills or usable cash",
        "lower":"0","lower_witness":"simultaneous no execution with identical continuation",
        "upper":qs(&solution.upper),"best_fixed_at_upper":qs(&solution.committed),"winning_grade_tag_mass":winners,
        "law_mixture":r.laws().iter().zip(&solution.mixture).map(|(law,q)|json!([law.id,law.vertex,qs(q)])).collect::<Vec<_>>(),
        "dual":solution.dual.iter().map(qs).collect::<Vec<_>>() }),
    )
}

/// The caller supplies the private valuation compiled on this very cut.
/// The response protocol has successors by name, not an executable menu
/// with an observable signal partition, a price and a persistent law.
/// Never turn the oracle bound or the signal name into a continuation bid.
pub fn measure(
    view: &View,
    input: &EconomicInput,
    r: &Responses<'_>,
    p: &Valuation,
) -> Result<Value, String> {
    let issue = r.assessment().issue();
    if view.cut_u64() != input.cut || issue.seq >= input.cut || !input.reservation_coverage_complete
    {
        return Err("stale information measurement".into());
    }
    let asset = &issue
        .manifest
        .domain
        .factors
        .first()
        .ok_or("empty observation domain")?
        .asset;
    let pools = input
        .pools
        .iter()
        .filter(|b| &scoped_key(b.asset.id()) == asset)
        .collect::<Vec<_>>();
    let initial = &p
        .policy
        .model
        .states
        .first()
        .ok_or("missing opening pools")?
        .pools;
    if pools.is_empty()
        || initial.len() != pools.len()
        || initial.iter().zip(&pools).any(|(a, b)| {
            a.pool_id != b.id || a.opening_cash != b.settlement_cash || a.numeraire_rate != Q::one()
        })
    {
        return Err("unmatched opening portfolio".into());
    }
    let available = pools
        .iter()
        .map(|b| checked(remaining_commitment(&b.cash, &b.encumbrance)))
        .collect::<Result<Vec<_>, _>>()?;
    let free = sum_postings(&available);
    let (ceiling, log_ceiling, laws) = oracle(r, p)?;
    // Stress each distinct native payer and positive settlement quantum
    // once. A quantum is a sensitivity coordinate, NOT an offered price.
    let labels = (0..issue.manifest.domain.rows.len())
        .map(|g| u64::try_from(g).map_err(|e| e.to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let mut reads = BTreeMap::new();
    let mut programs = Vec::new();
    // Open programs have no fixed cash gain, but occupy real capital.
    // Use the selector's complete allocation order for commitments.
    for (index, program) in p.allocations().enumerate() {
        if index == p.hold {
            continue;
        }
        let basket = &r.actions()[program.action];
        let arm = PublicArm::bind(
            r,
            &Citation {
                issue_seq: issue.seq,
                issue_sha256: issue.manifest_sha256,
                tag: basket.tag.clone(),
            },
            input.cut,
            issue.tape,
        )?;
        let mut by_pool = BTreeMap::<u64, Vec<Q>>::new();
        for leg in &program.instructions {
            if leg.maximum_debit.is_negative()
                || !pools.iter().any(|b| {
                    b.id == leg.pool_id && b.origin == leg.origin && b.account == leg.account
                })
            {
                return Err("foreign observation pool".into());
            }
            let route = input
                .orders
                .iter()
                .find(|n| {
                    n.id == leg.native_id
                        && n.pool_id == leg.pool_id
                        && n.origin == leg.origin
                        && n.account == leg.account
                        && scoped_key(n.listing.id()) == leg.listing
                })
                .ok_or("unbound read route")?;
            let amount = route.terms.balance_grid.to_q();
            reads.entry((leg.pool_id, qs(&amount))).or_insert_with(|| {
                match read::price(input, p, &labels, leg.pool_id, &amount) {
                    Ok(value) => value,
                    Err(reason) => {
                        json!({"payer":leg.pool_id,"price":qs(&amount),"excluded":reason})
                    }
                }
            });
            by_pool
                .entry(leg.pool_id)
                .or_default()
                .push(leg.maximum_debit.clone());
        }
        let cap = sum_postings(
            &by_pool
                .values()
                .map(|a| sum_postings(a))
                .collect::<Vec<_>>(),
        );
        let mut checks = Vec::new();
        for (b, room) in pools.iter().zip(&available) {
            let Some(amounts) = by_pool.get(&b.id) else {
                continue;
            };
            let draw = sum_postings(amounts);
            let funded = matches!(
                view.check_funded(&b.origin, &b.account, &b.asset, &draw),
                Funded::Admits { .. }
            );
            let shared = match view.check_shared_allocation(&b.origin, &b.asset, &cap, &cap) {
                Ok(room) => json!({"remaining":qs(&room)}),
                Err(reason) => json!({"refused":reason}),
            };
            checks.push(json!({"pool":b.id,"debit":qs(&draw),"headroom":qs(room),"conserved":b.conservation_established,"production":b.evidence["capital_environment"]=="production","account_funded":funded,"shared_limit":shared}));
        }
        // Pure stress: the full debit is unavailable at the comparison
        // horizon. No mark, redemption, return of principal or informative
        // outcome is presumed. This is NOT the expected price of a probe.
        let log = match lock_cost(&free, &cap, p.policy.log_terms) {
            Ok(cost) => json!({"lower":qs(&cost.lower),"upper":qs(&cost.upper)}),
            Err(reason) => json!({"excluded":reason}),
        };
        let screen = p.open_executions.is_empty().then(|| {
            matches!(
                check_voi_claim(&Q::zero(), &ceiling, &ceiling, &cap, &free),
                Verdict::Established { .. }
            )
        });
        programs.push(json!({"program":index,"arm":arm.id(),"realization":arm.realization(),"tag":basket.tag,
            "gross_commitment":qs(&cap),"pool_checks":checks,"unrecovered_cash_hurdle_strict":qs(&cap),"unrecovered_log_hurdle_nats":log,
            "optimistic_menu_cash_exceeds_cap_and_fits_pooled_headroom":screen,
            "disposes_existing_inventory":program.instructions.iter().any(|l|l.reduce_only),
            "successors":basket.outcomes.iter().map(|o|&o.successor).collect::<std::collections::BTreeSet<_>>() }));
    }
    Ok(
        json!({"issue":issue.seq,"manifest":issue.manifest_sha256,"cut":input.cut,"unit":name(pools[0].asset.id()),"available_less_reserves":qs(&free),
        "scope":"One issued native menu only, unchanged fixing marginal. Perfect hindsight on supplied final cash paths, ignoring delay; not a bound on a future menu or on unlisted paths.",
        "paid_read_sensitivity":{"premises":"One balance quantum for pre-choice grade revelation; issued conditional executions and releases unchanged. Not a real quote, signal or license.","comparisons":reads.into_values().collect::<Vec<_>>()},
        "oracle_vs_hold":{"cash_upper":qs(&ceiling),"log_upper_nats":qs(&log_ceiling),"by_law":laws},
        "stress":"Full unrecovered gross debit vs idle liquid cash at equal time. Extra costs, liabilities, displaced claims and foregone continuation must be priced separately; the cap is neither a payment nor a release.",
        "open_execution_actions":p.open_executions,"excluded_allocations":p.excluded_allocations,"programs":programs,
        "continuation_evidence_required":"observable successor and no-answer classes, same-law funded continuation versus no probe, binding all acquisition, delay, impact and residual costs"}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unrecovered_partial_debit_is_not_a_log_return_or_a_fee() {
        let read = |s: &str| intake::forecast::number(s).unwrap();
        let balance: Value = serde_json::from_str(include_str!(
            "../../../tests/fixtures/exchange_truth/kalshi_balance.json"
        ))
        .unwrap();
        let order: Value = serde_json::from_str(include_str!(
            "../../../tests/fixtures/exchange_truth/kalshi_order_canceled_partial.json"
        ))
        .unwrap();
        let debit = read(order["order"]["maker_fill_cost_dollars"].as_str().unwrap());
        let cash = read(balance["balance_dollars"].as_str().unwrap());
        let interval = lock_cost(&cash, &debit, 12).unwrap();
        assert!(
            interval.lower.sub(&read("0.27")).is_positive()
                && read("0.28").sub(&interval.upper).is_positive()
        );
        assert!(lock_cost(&cash, &Q::zero(), 12).unwrap().upper.is_zero());
        for cost in [&cash, &cash.add(&debit), &debit.neg()] {
            assert!(lock_cost(&cash, cost, 12).is_err());
        }
    }
}
