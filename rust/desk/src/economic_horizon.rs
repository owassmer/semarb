//! A conservative spendable-wealth envelope, not a forecast of release time.
//! Compute a common clock before optimizing; a fill or a mark never substitutes
//! for a keeper credit. Every proper subset, open or failed wire and delayed
//! payment lies above the gross draw with no credit, independently of K.
use super::*;
use exact::conservation::sum_postings;
use proposer::growth::outer::{frontier::Query, Support};

pub(crate) struct Envelope {
    pub model: PolicyModel,
    pub law: Support,
    flags: Vec<Vec<bool>>,
    event: Vec<Vec<bool>>,
    draw: [Q; 2],
    terms: u64,
}
impl Envelope {
    pub fn query(&self) -> Query<'_> {
        Query {
            model: &self.model,
            support: &self.law,
            censored: &self.flags,
            open: &self.flags,
            hold: 0,
            terms: self.terms,
            policy: &self.draw,
            event: &self.event,
        }
    }
}

/// A row in the lower (or hold upper) envelope. These entries are algebraic
/// bounds, *not* postings on the actual account. Check debit before credit even
/// when an entire transfer and release occur in the same time quantum.
fn endpoint(
    states: &mut Vec<PolicyState>,
    book: &mut CashBook,
    seconds: &Q,
    debits: &[Q],
    credits: &[Q],
) -> Result<PolicyOutcome, String> {
    if debits.len() != book.flows.len() || credits.len() != debits.len() {
        return Err("pool dimensions".into());
    }
    for (i, (d, c)) in debits.iter().zip(credits).enumerate() {
        if d.is_negative() || c.is_negative() {
            return Err("negative debit or credit".into());
        }
        for (late, v) in [(false, d.neg()), (true, c.clone())] {
            if !v.is_zero() {
                let item = posting(
                    book.id()?,
                    vec![v.clone()],
                    ScalarExpr::Input { name: 0 },
                    v,
                );
                book.flows[i].push((u64::from(late), late, item));
            }
        }
    }
    let next_state = states.len();
    let (state, pool_paths) = book.release(
        &states[0],
        &vec![Q::zero(); debits.len()],
        ordinal(next_state)?,
    )?;
    states.push(state);
    Ok(PolicyOutcome {
        next_state,
        elapsed: seconds.clone(),
        pool_paths,
    })
}

/// Use the publisher-derived hold payout for each grade, not an independently
/// chosen market mark. Unsettled inventory cannot finance the proposed act.
pub(crate) fn build(
    input: &EconomicInput,
    p: &Valuation,
    domain: &NativeDomain,
    index: usize,
    seconds: Q,
    opportunity: &Q,
    marginals: Vec<Vec<Q>>,
) -> Result<Envelope, String> {
    let basis = &p.policy.model;
    let hold = &basis.actions[p.hold];
    let paths = &p.grades[p.hold];
    let mut initial = basis.states[0].clone();
    let n = initial.pools.len();
    if n == 0
        || !seconds.is_positive()
        || opportunity.is_negative()
        || hold.outcomes.len() != paths.len()
    {
        return Err("invalid spendable horizon".into());
    }
    for pool in &mut initial.pools {
        let native = input
            .pools
            .iter()
            .find(|a| a.id == pool.pool_id)
            .ok_or("unbound opening pool")?;
        pool.opening_cash = checked(remaining_commitment(
            &native.cash.min(&native.settlement_cash),
            &native.encumbrance,
        ))?;
    }
    let choice = p.program(index)?;
    let mut gross = vec![Q::zero(); n];
    let mut bindings = Vec::new();
    for i in &choice.instructions {
        let k = initial
            .pools
            .iter()
            .position(|v| v.pool_id == i.pool_id)
            .ok_or("wrong allocation")?;
        let native = input
            .orders
            .iter()
            .find(|o| {
                o.id == i.native_id
                    && o.pool_id == i.pool_id
                    && o.account == i.account
                    && o.origin == i.origin
                    && scoped_key(o.listing.id()) == i.listing
            })
            .ok_or("wrong horizon leg")?;
        let column = domain
            .claims()
            .position(|a| scoped_key(a.id()) == i.listing)
            .ok_or("missing grade")?;
        gross[k] = sum_postings(&[gross[k].clone(), i.maximum_debit.clone()]);
        bindings.push((i, k, column, &native.terms.full_payout));
    }
    if bindings.is_empty() {
        return Err("holding is not a paid alternative".into());
    }
    let mut book = CashBook {
        next: 0,
        flows: vec![Vec::new(); n],
    };
    let mut states = vec![initial];
    let mut baseline = Vec::new();
    let mut action = Vec::new();
    let empty = vec![Q::zero(); n];
    let payouts = domain.payouts()?;
    for (grade, payout) in payouts.iter().enumerate() {
        let mut upper = empty.clone();
        let mut found = false;
        for (_, o) in paths
            .iter()
            .zip(&hold.outcomes)
            .filter(|(g, _)| **g == grade)
        {
            found = true;
            for (k, terminal) in basis.states[o.next_state].pools.iter().enumerate() {
                let credit = checked(remaining_commitment(
                    &terminal.opening_cash,
                    &states[0].pools[k].opening_cash,
                ))?;
                upper[k] = upper[k].max(&credit);
            }
        }
        if !found {
            return Err("no matching hold grade".into());
        }
        upper[0] = upper[0].add(opportunity);
        baseline.push(endpoint(&mut states, &mut book, &seconds, &empty, &upper)?);
        // A failure may lock every debit indefinitely. The comparison values
        // nothing still due, and never reserves a principal a second time.
        action.push(endpoint(&mut states, &mut book, &seconds, &gross, &empty)?);
        let mut paid = empty.clone();
        for &(leg, k, column, full) in &bindings {
            let value = payout.get(column).ok_or("missing payout")?;
            let complement = checked(remaining_commitment(full, value))?;
            // A disposal's debit was conservatively priced as the complementary
            // acquisition. Credit exactly the fixed collateral, no retained right.
            let unit = if leg.reduce_only {
                full
            } else if leg.buy {
                value
            } else {
                &complement
            };
            paid[k] = paid[k].add(&leg.quantity.mul(unit));
        }
        action.push(endpoint(&mut states, &mut book, &seconds, &gross, &paid)?);
    }
    let grades: Vec<_> = (0..payouts.len()).collect();
    let expanded = grades.iter().flat_map(|g| [*g, *g]).collect();
    let laws = marginals
        .iter()
        .enumerate()
        .map(|(j, row)| {
            Ok(PolicyLaw {
                law_id: ordinal(j)?,
                probabilities: vec![
                    row.clone(),
                    row.iter().flat_map(|w| [w.clone(), Q::zero()]).collect(),
                ],
            })
        })
        .collect::<Result<_, String>>()?;
    let event = vec![
        vec![false; baseline.len()],
        (0..action.len()).map(|i| i % 2 == 1).collect(),
    ];
    let flags = vec![vec![false; baseline.len()], vec![false; action.len()]];
    Ok(Envelope {
        law: Support {
            grades: vec![grades, expanded],
            marginals,
            restrictions: vec![],
        },
        model: PolicyModel {
            coordinates: PolicyCoordinates::NativeBalances,
            states,
            actions: vec![
                PolicyAction {
                    from_state: 0,
                    decision_id: 0,
                    outcomes: baseline,
                },
                PolicyAction {
                    from_state: 0,
                    decision_id: 1,
                    outcomes: action,
                },
            ],
            laws,
        },
        event,
        flags,
        draw: [Q::zero(), Q::one()],
        terms: p.policy.log_terms,
    })
}
