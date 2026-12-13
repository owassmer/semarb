//! A conservative spendable-wealth envelope, not a forecast of release time.
//! Compute a common clock before optimizing; a fill or a mark never substitutes
//! for a keeper credit. Every proper subset, open or failed wire and delayed
//! payment lies above the gross draw with no credit, independently of K.
use super::*;
use exact::conservation::sum_postings;
use proposer::growth::outer::{frontier::Query, Restriction, Support};

pub(crate) struct Envelope {
    pub model: PolicyModel,
    pub law: Support,
    pub review: Option<Value>,
    flags: Vec<Vec<bool>>,
    event: Vec<Vec<bool>>,
    // Within every grade (including review): unresolved, full, and the
    // ordered, distinct keeper-recovered vectors. None is not a zero fill.
    quantities: Vec<Option<Vec<Q>>>,
    draw: [Q; 2],
    terms: u64,
    single_purchase: Option<Q>,
}

/// Price sensitivity of the already checked native cash paths. The same
/// prefix certificate goes to the selector and the eventual activation.
pub(crate) struct Economics {
    pub prefix: proposer::growth::prefix::Requirements,
    smallest: Q,
    largest: Q,
    action_width: Q,
    hold_width: Q,
    single_purchase: Option<Q>,
    pools: Vec<Value>,
}
impl Economics {
    /// For terminal wealth w and a signed increase x<w in gross debit,
    /// -x/(w-x) <= log(1-x/w) <= -x/w. Apply on every path, then take
    /// the law minima. For a rebate the worst wealth endpoint switches.
    /// Clip to nonnegative total cost; [0,0] allows no positive price.
    pub(crate) fn limits(
        &self,
        at: &proposer::growth::outer::frontier::At,
    ) -> Result<Value, String> {
        let d = &self.prefix.cash_draw;
        let a = at.positive_lower.mul(&at.elapsed);
        let b = at.relative_lower.mul(&at.elapsed);
        let low = a.min(&b);
        let high = a.min(&b.add(&self.hold_width)).add(&self.action_width);
        let lower = if Q::one().add(&low).is_positive() {
            let w = if low.is_negative() {
                &self.largest
            } else {
                &self.smallest
            };
            let change = proposer::qmath::q_div(&low.mul(w), &Q::one().add(&low))
                .map_err(|e| e.to_string())?;
            d.add(&change).max(&Q::zero())
        } else {
            Q::zero()
        };
        let w = if high.is_negative() {
            &self.smallest
        } else {
            &self.largest
        };
        let upper = d.add(&high.mul(w).min(&self.smallest)).max(&Q::zero());
        if lower.sub(&upper).is_positive() {
            return Err("inverted all-in debit frontier".into());
        }
        let mut result = json!({"gross_debit":qs(d),"break_even_debit":[qs(&lower),qs(&upper)],
            "net_margin_nats":[qs(&low),qs(&high)],"pools":self.pools,
            "scope":"fixed clocks, completion law, quantities and credits; all-in debit charged on every branch, not a limit price. Each pool and changed order must be checked separately."});
        if let Some(q) = &self.single_purchase {
            let unit = |x: &Q| {
                proposer::qmath::q_div(x, q)
                    .map(|v| qs(&v))
                    .map_err(|e| e.to_string())
            };
            result["break_even_cost_per_unit"] = json!([unit(&lower)?, unit(&upper)?]);
        }
        Ok(result)
    }
}
impl Envelope {
    pub(crate) fn economics(&self) -> Result<Economics, String> {
        let prefix = proposer::growth::prefix::requirements(&self.model, 1, self.terms)
            .map_err(|e| e.to_string())?;
        let gains = checked(exact::policy_certificate::derive_path_gains(
            &self.model,
            self.terms,
        ))?;
        let width = |i: usize| {
            gains[i]
                .iter()
                .map(|g| g.upper.sub(&g.lower))
                .reduce(|a, b| a.max(&b))
                .ok_or("missing gain row")
        };
        let mut levels = self.model.actions[1].outcomes.iter().map(|o| {
            sum_postings(
                &self.model.states[o.next_state]
                    .pools
                    .iter()
                    .map(|p| p.opening_cash.clone())
                    .collect::<Vec<_>>(),
            )
        });
        let first = levels.next().ok_or("missing funded path")?;
        let (smallest, largest) = levels.fold((first.clone(), first), |(lo, hi), w| {
            (lo.min(&w), hi.max(&w))
        });
        let pools = self.model.states[0]
            .pools
            .iter()
            .zip(&prefix.reserve)
            .map(|(p, held)| {
                let slack = checked(remaining_commitment(&p.opening_cash, held))?;
                Ok(json!({"pool":p.pool_id,"required":qs(held),"spare_cash":qs(&slack)}))
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(Economics {
            prefix,
            smallest,
            largest,
            action_width: width(1)?,
            hold_width: width(0)?,
            single_purchase: self.single_purchase.clone(),
            pools,
        })
    }
    pub(crate) fn released_quantities(&self, outcome: usize) -> Option<&[Q]> {
        self.quantities[outcome % self.quantities.len()].as_deref()
    }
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

/// The activation model and the relaxations bounding unexplored interventions
/// must start with the same spendable cash, not a mark or a second budget.
pub(crate) fn opening(native: &NativePool) -> Result<Q, String> {
    checked(remaining_commitment(
        &native.cash.min(&native.settlement_cash),
        &native.encumbrance,
    ))
}

/// A fixed marginal per persistent hypothesis, or its complete convex
/// support. Review is an additional adverse cash bound, not a scored row.
pub(crate) struct Settlement {
    pub marginals: Vec<Vec<Q>>,
    pub mixtures: BTreeMap<usize, Vec<Vec<Q>>>,
    pub review: Option<Value>,
}
impl From<Vec<Vec<Q>>> for Settlement {
    fn from(marginals: Vec<Vec<Q>>) -> Self {
        Self { marginals, mixtures:BTreeMap::new(), review:None }
    }
}

/// Use the publisher-derived hold payout for each grade, not an independently
/// chosen market mark. Unsettled inventory cannot finance the proposed act.
pub(crate) fn build(
    input: &EconomicInput,
    p: &Valuation,
    domain: &NativeDomain,
    index: usize,
    (seconds, opportunity): (Q, &Q),
    settlement: impl Into<Settlement>,
    recovered: &[(Vec<Q>, Q)],
) -> Result<Envelope, String> {
    let Settlement {marginals, mixtures, mut review}=settlement.into();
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
        pool.opening_cash = opening(native)?;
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
        bindings.push((i, k, column, &native.terms));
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
    // A recovered vector is a disjoint event *in addition* to the full
    // completion event, never a replacement for the unfunded tail. It says
    // nothing about the payout grade: couple it adversarially across grades.
    let mut recoveries = Vec::new();
    for (amounts, lower) in recovered {
        if amounts.len() != bindings.len()
            || lower.is_negative()
            || lower.sub(&Q::one()).is_positive()
            || amounts
                .iter()
                .zip(&bindings)
                .all(|(q, (leg, ..))| *q == leg.quantity)
            || recoveries.iter().any(|(v, _, _)| v == &amounts)
        {
            return Err("invalid recovered quantity event".into());
        }
        let mut unspent = empty.clone();
        for (qty, &(leg, k, _, terms)) in amounts.iter().zip(&bindings) {
            if qty.is_negative() || qty.sub(&leg.quantity).is_positive() {
                return Err("overfilled recovery path".into());
            }
            let draw = if qty.is_zero() {
                Q::zero()
            } else {
                let spec = OrderSpec {
                    side: if leg.buy { Side::Buy } else { Side::Sell },
                    quantity: qty.clone(),
                    limit: leg.limit.clone(),
                    least_fill: terms.least_fill.clone(),
                    price_tick: terms.price_tick.clone(),
                };
                let mut charges = vec![terms.taker_fee.clone()];
                charges.extend(terms.maker_fee.iter().cloned());
                opt(
                    binary_order_debit(&spec, &terms.full_payout, &charges, &terms.balance_grid),
                    "invalid partial order debit",
                )?
                .min(&leg.maximum_debit)
            };
            unspent[k] = unspent[k].add(&checked(remaining_commitment(&leg.maximum_debit, &draw))?);
        }
        recoveries.push((amounts, lower, unspent));
    }
    let mut quantities = vec![None, Some(bindings.iter().map(|(leg, ..)| leg.quantity.clone()).collect())];
    quantities.extend(recovered.iter().map(|(amounts, _)| Some(amounts.clone())));
    let width = quantities.len();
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
        let mut credits = vec![empty.clone()];
        credits.extend(recoveries.iter().map(|(_, _, unspent)| unspent.clone()));
        for (j, &(leg, k, column, terms)) in bindings.iter().enumerate() {
            let full = &terms.full_payout;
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
            credits[0][k] = credits[0][k].add(&leg.quantity.mul(unit));
            for (paid, (amounts, _, _)) in credits[1..].iter_mut().zip(&recoveries) {
                paid[k] = paid[k].add(&amounts[j].mul(unit));
            }
        }
        for paid in credits {
            action.push(endpoint(&mut states, &mut book, &seconds, &gross, &paid)?);
        }
    }
    if let Some(proof) = &mut review {
        // For an unlisted payout vector, give each held position its
        // greatest possible credit under hold. Never credit an unearned
        // payout to the action. These are one-sided bounds on the SAME
        // event, not a claim that the endpoints occur together.
        if p.review_hold.len()!=n || bindings.iter().any(|(i,..)| i.reduce_only) {
            return Err("review envelope requires a native acquisition".into());
        }
        let mut upper=Vec::with_capacity(n);
        for (k,pool) in basis.states[0].pools.iter().enumerate() {
            let committed=checked(remaining_commitment(&pool.opening_cash,&states[0].pools[k].opening_cash))?;
            upper.push(committed.add(&p.review_hold[k]));
        }
        upper[0]=upper[0].add(opportunity);
        proof["hold_credit_upper"]=json!(upper.iter().map(qs).collect::<Vec<_>>());
        proof["cash_bound_grade"]=json!(baseline.len());
        baseline.push(endpoint(&mut states,&mut book,&seconds,&empty,&upper)?);
        // Open and complete are distinct events even when they have the
        // same lower cash bound. A recovered partial gets only unspent
        // principal; never infer a fill, a payout or a cancellation.
        for credit in std::iter::once(&empty).chain(std::iter::once(&empty))
            .chain(recoveries.iter().map(|(_,_,unspent)|unspent)) {
            action.push(endpoint(&mut states,&mut book,&seconds,&gross,credit)?);
        }
    }
    let grades: Vec<_> = (0..baseline.len()).collect();
    let expanded = grades
        .iter()
        .flat_map(|g| std::iter::repeat_n(*g, width))
        .collect();
    let mut restrictions = Vec::new();
    for (j, (_, lower, _)) in recoveries.iter().enumerate() {
        if lower.is_zero() {
            continue;
        }
        for law in 0..marginals.len() {
            restrictions.push(Restriction {
                law,
                lower: (*lower).clone(),
                upper: Q::one(),
                terms: grades
                    .iter()
                    .map(|g| (1, g * width + 2 + j, Q::one()))
                    .collect(),
            });
        }
    }
    let laws = marginals
        .iter()
        .enumerate()
        .map(|(j, row)| {
            Ok(PolicyLaw {
                law_id: ordinal(j)?,
                probabilities: vec![
                    row.clone(),
                    row.iter()
                        .flat_map(|w| {
                            std::iter::once(w.clone())
                                .chain(std::iter::repeat_n(Q::zero(), width - 1))
                        })
                        .collect(),
                ],
            })
        })
        .collect::<Result<_, String>>()?;
    let event = vec![
        vec![false; baseline.len()],
        (0..action.len()).map(|i| i % width == 1).collect(),
    ];
    let flags = vec![vec![false; baseline.len()], vec![false; action.len()]];
    Ok(Envelope {
        law: Support {
            grades: vec![grades, expanded],
            marginals,
            mixtures,
            restrictions,
        },
        review,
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
        quantities,
        flags,
        draw: [Q::zero(), Q::one()],
        single_purchase: match choice.instructions.as_slice() {
            [leg] if !leg.reduce_only => Some(leg.quantity.clone()),
            _ => None,
        },
        terms: p.policy.log_terms,
    })
}
