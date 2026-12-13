//! The spendable-wealth rows of one act at a common clock. Each row is what
//! the venue's order rule and settlement rule leave in the pools: the whole
//! basket filled and paid at its grade, the least any smaller fill leaves,
//! and each fill the keeper has already observed. How likely each row is
//! comes from the laws and their restrictions, never from the rows.
use super::*;
use exact::conservation::sum_postings;
use proposer::growth::outer::{frontier::Query, Restriction, Support};
#[path = "economic_inverse.rs"]
mod inverse;

pub(crate) struct Envelope {
    pub model: PolicyModel,
    pub law: Support,
    pub survivors: Vec<[u8; 32]>,
    pub review: Option<Value>,
    flags: Vec<Vec<bool>>,
    event: Vec<Vec<bool>>,
    // Within every grade (including review): unresolved, full, and the
    // ordered, distinct keeper-recovered vectors. None is not a zero fill.
    quantities: Vec<Option<Vec<Q>>>,
    // What one filled unit of each leg is paid at each grade, in grade then
    // leg order, and whether the act has several legs. The inverse price
    // question rebuilds the unfilled row from these at a changed limit.
    units: Vec<Vec<Q>>,
    several: bool,
    draw: [Q; 2],
    terms: u64,
    widths: [Q; 2],
    single_purchase: Option<Q>,
    opportunity: Q,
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
    /// -x/(w-x) <= log(1-x/w) <= -x/w on every path that carries the debit.
    /// The paths where the act filled carry it, and they hold at least the
    /// completion mass and at most all of it; an unfilled order was returned
    /// its principal. So a margin moves by at most the full-mass bound and
    /// by at least the completion-mass bound. For a rebate the worst wealth
    /// endpoint switches. Clip to nonnegative total cost; [0,0] allows no
    /// positive price.
    pub(crate) fn limits(
        &self,
        at: &proposer::growth::outer::frontier::At,
    ) -> Result<Value, String> {
        let d = &self.prefix.cash_draw;
        let a = at.positive_lower.mul(&at.elapsed);
        let b = at.relative_lower.mul(&at.elapsed);
        let low = a.min(&b);
        let high = a.min(&b.add(&self.hold_width)).add(&self.action_width);
        let divide = |n: &Q, by: &Q| proposer::qmath::q_div(n, by).map_err(|e| e.to_string());
        let lower = if low.is_negative() {
            // A smaller debit helps only where the act filled.
            let room = at.mass.add(&low);
            if room.is_positive() {
                d.add(&divide(&low.mul(&self.largest), &room)?).max(&Q::zero())
            } else {
                Q::zero()
            }
        } else {
            d.add(&divide(&low.mul(&self.smallest), &Q::one().add(&low))?)
        };
        let reach = if high.is_negative() {
            high.mul(&self.smallest)
        } else if at.mass.is_positive() {
            // A larger debit is certain to hurt only where the act filled.
            divide(&high.mul(&self.largest), &at.mass)?
        } else {
            self.smallest.clone()
        };
        let upper = d.add(&reach.min(&self.smallest)).max(&Q::zero());
        if lower.sub(&upper).is_positive() {
            return Err("inverted all-in debit frontier".into());
        }
        let mut result = json!({"gross_debit":qs(d),"break_even_debit":[qs(&lower),qs(&upper)],
            "net_margin_nats":[qs(&low),qs(&high)],"pools":self.pools,
            "scope":"fixed clocks, completion law, quantities and credits; all-in debit charged where the act filled, not a limit price. Each pool and changed order must be checked separately."});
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
/// The upper witness reuses the feasible adverse weights at the opposite
/// log endpoints. Each row integrates to one, so the sum of the two
/// maximum widths controls both absolute and paired regret, for every
/// compatible completion mass. Set precision before doing any LP work.
fn precision(model: &PolicyModel, mut terms: u64, seconds: &Q, gap: &Q) -> Result<(u64, [Q; 2]), String> {
    if gap.is_negative() {
        return Err("negative comparison tolerance".into());
    }
    let allowance = gap.mul(seconds);
    loop {
        let gains = checked(exact::policy_certificate::derive_path_gains(model, terms))?;
        let width = |i: usize| {
            gains[i]
                .iter()
                .map(|g| g.upper.sub(&g.lower))
                .reduce(|a, b| a.max(&b))
                .ok_or("missing gain row")
        };
        let widths = [width(0)?, width(1)?];
        if gap.is_zero() || !widths[0].add(&widths[1]).sub(&allowance).is_positive() {
            return Ok((terms, widths));
        }
        terms = terms.max(1).checked_mul(2).ok_or("log precision exhausted")?;
    }
}

impl Envelope {
    pub(crate) fn economics(&self) -> Result<Economics, String> {
        let prefix = proposer::growth::prefix::requirements(&self.model, 1, self.terms)
            .map_err(|e| e.to_string())?;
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
            action_width: self.widths[1].clone(),
            hold_width: self.widths[0].clone(),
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

/// Each registered hypothesis licenses one convex hull. Distinct
/// hypotheses compete separately, even if some of their vertices agree.
pub(crate) struct Hypothesis {
    pub id: [u8; 32],
    pub vertices: Vec<Vec<Q>>,
}

pub(crate) struct Settlement {
    pub families: Vec<Hypothesis>,
    pub review: Option<Value>,
}

/// The least credit one leg posts against its gross debit, at a grade paying
/// `unit` per filled unit, over the quantities its order can fill: every
/// quantity when `whole` (the leg is one of several, and the others may or may
/// not have filled), every quantity short of the whole order otherwise (the
/// whole order alone is the completed basket, which has its own row).
///
/// The venue returns the principal of whatever an order does not fill: at
/// once for an immediate order, and no later than the close of its market
/// for one that rests, because no order outlives the market it rests in and
/// these rows credit a claim's payout only after that market has settled.
/// Whatever does fill is paid at its grade as the venue's settlement rule
/// states. So a fill of q credits
/// `maximum_debit - debit(q) + returned(q) + q * unit`, and the row is the
/// minimum of that over the fill grid:
/// - one fillable lot: nothing filled, which returns the whole reservation,
///   or with `whole` the smaller of that and the filled order;
/// - several lots of a claim: `debit(n lots) <= n * debit(one lot)` for the
///   upward-aligned charges of `exact::funding` (the bound `scalable_debit`
///   names), and `debit` does not fall as the fill grows. If one lot repays
///   its own debit at this grade, nothing filled is the least. Otherwise
///   the loss is at most the whole debit and at most the shortfall of every
///   lot that can have filled;
/// - several lots of a physical delivery: no credit, because neither bound
///   is stated for its settled quote return.
///
/// A resting order for physical delivery has no close to release it. Its
/// reservation lasts until a cancel, which these rows do not contain, so
/// its unfilled principal earns no credit here.
///
/// `limit` and `reserve` are the leg's price and the reservation that price
/// takes, so the same rule answers at the registered limit and at any other.
fn incomplete_credit(
    leg: &Instruction,
    native: &crate::economic::NativeOrder,
    unit: &Q,
    whole: bool,
    (limit, reserve): (&Q, &Q),
) -> Result<Q, String> {
    if !LimitMode::parse(&leg.condition)?.immediate()
        && !matches!(leg.settlement, LegSettlement::Claim(_))
    {
        return Ok(Q::zero());
    }
    let (debit, returned) = leg.partition_at(native, &leg.quantity, limit)?;
    let debit = debit.min(reserve);
    let least_fill = &native.terms.least_fill;
    let lots = opt(least_fills(&leg.quantity, least_fill), "off-grid size")?;
    if lots == Q::one() {
        if !whole {
            return Ok(reserve.clone());
        }
        let filled = checked(remaining_commitment(reserve, &debit))?
            .add(&returned)
            .add(&leg.quantity.mul(unit));
        return Ok(reserve.min(&filled));
    }
    if !matches!(leg.settlement, LegSettlement::Claim(_)) {
        return Ok(Q::zero());
    }
    let lot = least_fill.to_q();
    let (single, _) = leg.partition_at(native, &lot, limit)?;
    let shortfall = single.sub(&lot.mul(unit));
    if !shortfall.is_positive() {
        return Ok(reserve.clone());
    }
    let fillable = if whole { lots } else { lots.sub(&Q::one()) };
    checked(remaining_commitment(
        reserve,
        &debit.min(&fillable.mul(&shortfall)),
    ))
}

/// Use the publisher-derived hold payout for each grade, not an independently
/// chosen market mark. Unsettled inventory cannot finance the proposed act.
pub(crate) fn build(
    input: &EconomicInput,
    p: &Valuation,
    domain: &NativeDomain,
    index: usize,
    (seconds, opportunity): (Q, &Q),
    settlement: Settlement,
    recovered: &[(Vec<Q>, Q)],
) -> Result<Envelope, String> {
    let Settlement { families, mut review } = settlement;
    let mut survivors = Vec::new();
    let mut marginals = Vec::new();
    let mut mixtures = BTreeMap::new();
    for family in families {
        let mut vertices = family.vertices.into_iter();
        let first = vertices.next().ok_or("missing settlement vertex")?;
        if vertices.len() != 0 {
            mixtures.insert(marginals.len(), vertices.collect());
        }
        survivors.push(family.id);
        marginals.push(first);
    }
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
        let column = domain.claims().position(|a| scoped_key(a.id()) == i.listing);
        match (&i.settlement, &native.binding) {
            (LegSettlement::Claim(j), crate::economic::NativeBinding::Claim { .. })
                if column == Some(*j) => {}
            (LegSettlement::Delivery { base_pool, .. }, crate::economic::NativeBinding::Delivery(d))
                if column.is_none() && input.pools.iter().any(|p| {
                    p.id == *base_pool && p.asset == d.exchange.base
                        && p.account == i.account && p.origin == i.origin
                }) => {}
            _ => return Err("settlement basis differs from the funded leg".into()),
        }
        gross[k] = sum_postings(&[gross[k].clone(), i.maximum_debit.clone()]);
        bindings.push((i, k, native));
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
        for (qty, &(leg, k, native)) in amounts.iter().zip(&bindings) {
            if qty.is_negative() || qty.sub(&leg.quantity).is_positive() {
                return Err("overfilled recovery path".into());
            }
            let (draw, returned) = leg.partition_at(native, qty, &leg.limit)?;
            let unused = checked(remaining_commitment(&leg.maximum_debit, &draw.min(&leg.maximum_debit)))?;
            unspent[k] = unspent[k].add(&unused).add(&returned);
        }
        recoveries.push((amounts, lower, unspent));
    }
    let several = bindings.len() > 1;
    let mut units = Vec::new();
    let mut quantities = vec![None, Some(bindings.iter().map(|(leg, ..)| leg.quantity.clone()).collect())];
    quantities.extend(recovered.iter().map(|(amounts, _)| Some(amounts.clone())));
    let width = quantities.len();
    for (grade, payout) in p.payouts.iter().enumerate() {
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
        for (value, outside) in upper.iter_mut().zip(&p.external_hold) {
            *value = value.add(outside);
        }
        upper[0] = upper[0].add(opportunity);
        baseline.push(endpoint(&mut states, &mut book, &seconds, &empty, &upper)?);
        // The row for every outcome short of the whole basket is what each
        // leg's order rule leaves at this grade, summed over legs: see
        // `incomplete_credit`. A venue that breaks its own order or settlement
        // rule is outside these rows. That exposure is limited by the funded
        // maximum loss of the act, the same in every row.
        let mut incomplete = empty.clone();
        let mut paid_units = Vec::with_capacity(bindings.len());
        let mut credits = vec![empty.clone()];
        credits.extend(recoveries.iter().map(|(_, _, unspent)| unspent.clone()));
        for (j, &(leg, k, native)) in bindings.iter().enumerate() {
            let column = match &leg.settlement {
                LegSettlement::Claim(column) => *column,
                LegSettlement::Delivery { partition, .. } => {
                    incomplete[k] = incomplete[k].add(&incomplete_credit(
                        leg, native, &Q::zero(), several, (&leg.limit, &leg.maximum_debit),
                    )?);
                    paid_units.push(Q::zero());
                    credits[0][k] = credits[0][k].add(&partition.recovered_quote);
                    continue;
                }
            };
            let value = payout.get(column).ok_or("missing payout")?.adverse(native.side)?;
            // A disposal's debit was conservatively priced as the complementary
            // acquisition. Credit exactly the fixed collateral, no retained right.
            let unit = if leg.reduce_only {
                native.terms.binary_unit()?
            } else if leg.buy {
                value
            } else {
                &checked(remaining_commitment(native.terms.binary_unit()?, value))?
            };
            incomplete[k] = incomplete[k].add(&incomplete_credit(
                leg, native, unit, several, (&leg.limit, &leg.maximum_debit),
            )?);
            paid_units.push(unit.clone());
            credits[0][k] = credits[0][k].add(&leg.quantity.mul(unit));
            for (paid, (amounts, _, _)) in credits[1..].iter_mut().zip(&recoveries) {
                paid[k] = paid[k].add(&amounts[j].mul(unit));
            }
        }
        units.push(paid_units);
        action.push(endpoint(&mut states, &mut book, &seconds, &gross, &incomplete)?);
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
        // Under review nothing filled is credited a payout. The order rule
        // still returns what did not fill; a recovered partial gets only its
        // unspent principal.
        let mut incomplete = empty.clone();
        for &(leg, k, native) in &bindings {
            incomplete[k] = incomplete[k].add(&incomplete_credit(
                leg, native, &Q::zero(), several, (&leg.limit, &leg.maximum_debit),
            )?);
        }
        units.push(vec![Q::zero(); bindings.len()]);
        for credit in std::iter::once(&incomplete).chain(std::iter::once(&empty))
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
    let model = PolicyModel {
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
    };
    let (terms, widths) = precision(&model, p.policy.log_terms, &seconds, &p.policy.maximum_gap)?;
    Ok(Envelope {
        model,
        survivors,
        opportunity: opportunity.clone(),
        law: Support {
            grades: vec![grades, expanded],
            marginals,
            mixtures,
            restrictions,
        },
        review,
        event,
        quantities,
        units,
        several,
        flags,
        draw: [Q::zero(), Q::one()],
        single_purchase: match choice.instructions.as_slice() {
            [leg] if !leg.reduce_only => Some(leg.quantity.clone()),
            _ => None,
        },
        terms,
        widths,
    })
}
