//! Rank *admissible* whole interventions. An issuer's public screen is not a
//! price and an unarmed recommendation cannot cut off a funded competitor.
use super::{checked, qs, release, scoped_key, EconomicDecision, EconomicInput, Responses};
use crate::economic::opt;
use exact::{
    conservation::{claim_value, funded_binary_claim, sum_postings},
    funding::{binary_order_debit, binary_unit_outlay, OrderSpec},
    num::{Cmp, Q},
    schema::Side,
};
use intake::forecast::{number, NativeDomain, PublicMenu};
use proposer::growth::completion::Completion;
use serde_json::{json, Value};
use view::Key;

#[derive(PartialEq, Eq)]
struct Basis {
    asset: Key,
    seconds: Q,
    pools: Vec<(u64, Q)>,
}
impl Basis {
    fn at(input: &EconomicInput, domain: &NativeDomain, seconds: Q) -> Result<Self, String> {
        let asset = &domain
            .factors
            .first()
            .ok_or("empty comparison domain")?
            .asset;
        if domain.factors.iter().any(|f| &f.asset != asset) || !seconds.is_positive() {
            return Err("missing common numeraire or horizon".into());
        }
        let pools = input
            .pools
            .iter()
            .filter(|p| &scoped_key(p.asset.id()) == asset)
            .map(|p| Ok((p.id, release::horizon::opening(p)?)))
            .collect::<Result<Vec<_>, String>>()?;
        Ok(Self {
            asset: asset.clone(),
            seconds,
            pools,
        })
    }
}

/// A joint witness, not an estimate from missing keeper observations.
/// For generated sweeps, horizon::build imposes the common settlement
/// marginal, the completion floor and each disjoint partial quantity
/// floor. If ALL these floors are zero, put the entire grade mass on
/// that grade's open path in every program. Hold has the same marginal.
/// An unspent order can at best tie cash, and locking a debit cannot
/// help. The bound is on this guaranteed spendable objective only.
pub(super) fn locked_witness(
    r: &Responses<'_>,
    feedback: &crate::execution::Feedback,
    panel: &crate::settlement::response::transport::Panel,
) -> Result<Option<Value>, String> {
    let Some(t) = &r.transfer else {
        return Ok(None);
    };
    let cut = r.assessment().issue().manifest.cut;
    let discount = t.discount()?;
    let evidence = panel.zero_sweep_floor(r);
    if (discount.compare(&Q::one()) == Cmp::Less && evidence.is_none())
        || (r.recovery_drift.is_some() && feedback.has_partial_before(cut))
    {
        return Ok(None);
    }
    if r.actions().iter().any(|a| {
        a.outcomes
            .iter()
            .any(|o| o.released || o.trajectory.is_some() || o.fills.iter().any(|v| !v.is_empty()))
    }) {
        return Ok(None);
    }
    for h in r.assessment().survivors() {
        let m = &h.domain.projection;
        let n = m.first().ok_or("empty native law")?.len();
        if n == 0
            || m.iter().any(|x| x.len() != n)
            || (0..n).any(|i| {
                !exact::growth_certificate::probability_law(
                    &m.iter().map(|row| row[i].clone()).collect::<Vec<_>>(),
                )
            })
        {
            return Err("unsupported native law".into());
        }
    }
    Ok(Some(
        json!({"scope":"issued sweep: whole-action spendable lower objective only; not realized profit or a fill forecast", "evidence_cut":cut,"witness":"each joint settlement mass on its own unresolved path, identical grade for hold", "completion_floor":"0", "partial_floors":"zero", "transfer_discount":qs(&discount),"trial_bound":evidence, "upper":"0", "requires":"evidence supporting positive execution and usable recovery"}),
    ))
}

/// One common set of native columns, indexed by the original public slots.
/// A retired book prevents pricing its own branches, not disjoint branches.
pub(super) struct Ceiling {
    basis: Basis,
    relaxation: Completion,
    slots: Vec<Option<usize>>,
    debit_floor: Vec<Q>,
    opening: Q,
    partial: bool,
}
impl Ceiling {
    pub(super) fn issued(
        input: &EconomicInput,
        menu: &PublicMenu,
        domain: &NativeDomain,
        r: &Responses<'_>,
        sweep: bool,
    ) -> Result<Self, String> {
        if menu.residual_grade.is_some() || r.transfer.is_none() {
            return Err("no native completion face".into());
        }
        let mut marginals = Vec::new();
        for h in r.assessment().survivors() {
            let rows = &h.domain.projection;
            let width = rows.first().ok_or("missing settlement projection")?.len();
            if width == 0
                || rows.len() != domain.rows.len()
                || rows.iter().any(|x| x.len() != width)
            {
                return Err("misaligned growth projection".into());
            }
            for vertex in 0..width {
                let law = r.laws().get(marginals.len()).ok_or("missing common law")?;
                if law.id != h.id || law.vertex != vertex {
                    return Err("foreign growth law".into());
                }
                marginals.push(rows.iter().map(|x| x[vertex].clone()).collect());
            }
        }
        if r.laws().len() != marginals.len() {
            return Err("unmatched law".into());
        }
        Self::new(
            input,
            menu,
            domain,
            marginals,
            r.horizon_ns,
            r.recovery_drift.is_some(),
            sweep,
        )
    }

    fn new(
        input: &EconomicInput,
        menu: &PublicMenu,
        domain: &NativeDomain,
        marginals: Vec<Vec<Q>>,
        horizon_ns: u64,
        partial: bool,
        sweep: bool,
    ) -> Result<Self, String> {
        let seconds =
            proposer::q_ratio_u64(horizon_ns, 1_000_000_000).map_err(|e| e.to_string())?;
        let basis = Basis::at(input, domain, seconds)?;
        let opening = sum_postings(
            &basis
                .pools
                .iter()
                .map(|(_, q)| q.clone())
                .collect::<Vec<_>>(),
        );
        let claims = domain.claims().collect::<Vec<_>>();
        let grades = domain.payouts()?;
        let mut columns = Vec::new();
        let mut slots = Vec::new();
        let mut debit_floor = Vec::new();
        for ticket in &menu.orders {
            let id = claims.get(ticket.claim).ok_or("unbound native column")?;
            let quantity = number(&ticket.quantity)?;
            let limit = number(&ticket.limit)?;
            let side = if ticket.buy { Side::Buy } else { Side::Sell };
            let mut best: Option<Vec<Q>> = None;
            let mut cheapest: Option<Q> = None;
            for order in input.orders.iter().filter(|o| {
                o.origin == ticket.origin
                    && &o.listing == id
                    && o.side == side
                    && o.provenance.cut == ticket.book_seq
            }) {
                let t = &order.terms;
                let spec = OrderSpec {
                    side,
                    quantity: quantity.clone(),
                    limit: limit.clone(),
                    least_fill: t.least_fill.clone(),
                    price_tick: t.price_tick.clone(),
                };
                let fees = std::iter::once(t.taker_fee.clone())
                    .chain(t.maker_fee.clone())
                    .collect::<Vec<_>>();
                let cap = opt(
                    binary_order_debit(&spec, &t.full_payout, &fees, &t.balance_grid),
                    "missing native debit bound",
                )?;
                // For a single legal lot the only partial sizes are zero
                // and the full lot. For larger tickets relax all charges
                // to zero: every partition cap in the spendable envelope
                // includes at least its limit principal. Never prorate a
                // rounded, tiered or minimum ticket charge.
                let debit = if (partial || sweep) && quantity != t.least_fill.to_q() {
                    let principal = quantity.mul(&opt(
                        binary_unit_outlay(side, &limit, &t.full_payout),
                        "unbounded principal",
                    )?);
                    if cap.sub(&principal).is_negative() {
                        return Err("unsupported debit relaxation".into());
                    }
                    principal
                } else {
                    cap
                };
                cheapest = Some(match cheapest {
                    Some(cost) => cost.min(&debit),
                    None => debit.clone(),
                });
                let position = checked(funded_binary_claim(side, &quantity, &t.full_payout))?;
                let net = grades
                    .iter()
                    .map(|g| claim_value(&position, &g[ticket.claim]).sub(&debit));
                // Let each grade pick its best account. This strictly relaxes
                // private assignment, potentially *raising* the ceiling.
                match &mut best {
                    None => best = Some(net.collect()),
                    Some(prev) => {
                        for (v, x) in prev.iter_mut().zip(net) {
                            *v = Q::max(v, &x);
                        }
                    }
                }
            }
            if let Some(cost) = cheapest {
                debit_floor.push(cost);
            }
            slots.push(best.map(|column| {
                let index = columns.len();
                columns.push(column);
                index
            }));
        }
        let relaxation = Completion::new(&opening, &basis.seconds, &columns, &marginals)
            .map_err(|e| e.to_string())?;
        Ok(Self {
            basis,
            relaxation,
            slots,
            debit_floor,
            opening,
            partial,
        })
    }
    pub(super) fn exclude(
        &self,
        selected: &[usize],
        optional: &[usize],
        spans: &[super::group::Span],
        search: &Search,
    ) -> Result<Option<Value>, String> {
        let floor = search.floor(&self.basis);
        let remap = |ids: &[usize]| {
            ids.iter()
                .map(|&i| self.slots.get(i).copied().flatten())
                .collect::<Option<Vec<_>>>()
        };
        let (Some(forced), Some(free)) = (remap(selected), remap(optional)) else {
            return Ok(None);
        };
        if forced.len() != spans.len() {
            return Err("missing size coordinates".into());
        }
        // Give every grade exactly the same distribution over the
        // required disjoint recovery vectors, and put the remaining mass
        // on complete release. This is ONE feasible adverse coupling for
        // each viable law, never an assumption of independence. Partial
        // recovery may take each expected quantity all the way to zero.
        let fraction = |n: &Q, d: &Q| proposer::qmath::q_div(n, d).map_err(|e| e.to_string());
        // All immediate wires must be fundable before the first credit.
        // Relax pool isolation and price each forced leg in its cheapest
        // eligible account at the smallest quantity in the interval. A
        // shortfall here excludes every actual allocation, even if an
        // optimistic settlement would eventually repay the whole debit.
        let mut minimum = Q::zero();
        let mut bounds = Vec::new();
        for (j, span) in forced.into_iter().zip(spans) {
            let minimum_fraction = fraction(&span.lo, &span.total)?;
            minimum = minimum.add(&minimum_fraction.mul(&self.debit_floor[j]));
            let lo = if self.partial {
                Q::zero()
            } else {
                minimum_fraction
            };
            bounds.push((j, lo, fraction(&span.hi, &span.total)?));
        }
        if minimum.compare(&self.opening) == Cmp::Greater {
            return Ok(Some(
                json!({"scope":"unfundable even pooling eligible native balances", "minimum_debit":qs(&minimum), "opening":qs(&self.opening)}),
            ));
        }
        bounds.extend(free.into_iter().map(|j| (j, Q::zero(), Q::one())));
        let w = self
            .relaxation
            .bound_box(&bounds)
            .map_err(|e| e.to_string())?;
        if w.upper.compare(&floor) == Cmp::Greater {
            return Ok(None);
        }
        self.relaxation
            .verify_box(&bounds, &w)
            .map_err(|e| e.to_string())?;
        Ok(Some(
            json!({"scope":"native spendable log growth per second; relaxed account and physical capacity", "completion_witness":if self.partial {"grade-independent quantity floors then complete"} else {"complete in every grade"}, "elapsed":qs(&self.basis.seconds),"law_weights":w.weights.iter().map(qs).collect::<Vec<_>>(),"upper":qs(&w.upper),"funded_floor":qs(&floor)}),
        ))
    }
}

/// Reuse the end-to-end recorded market control. Only the second ticket's
/// sequence and the point-mass adversary are altered here. In particular the
/// real debit, commissions and registered surviving laws are not fabricated.
#[cfg(test)]
pub(crate) fn check_recorded_bounds(
    d: &EconomicDecision,
    domain: &NativeDomain,
) -> Result<(), String> {
    let a = d.activation.as_ref().ok_or("missing admission")?;
    let [o] = d.selected.as_slice() else {
        return Err("expected a single recorded order".into());
    };
    let i = domain
        .claims()
        .position(|c| c == o.listing)
        .ok_or("missing contract")?;
    let ticket = intake::forecast::PublicOrder {
        claim: i,
        origin: o.origin.clone(),
        buy: o.side == Side::Buy,
        quantity: qs(&o.quantity),
        limit: qs(&o.limit_price),
        book_seq: o.provenance.cut,
    };
    let mut stale = ticket.clone();
    stale.book_seq = a.input.cut;
    let menu = PublicMenu {
        orders: vec![stale, ticket],
        alternatives: vec![vec![0], vec![1]],
        residual_grade: None,
        refusals: vec![],
    };
    let p = &a.identified;
    let empty = Search::default();
    let box_one = [super::group::Span {
        lo: Q::one(),
        hi: Q::one(),
        total: Q::one(),
    }];
    for partial in [false, true] {
        let create = |laws| {
            Ceiling::new(
                &a.input,
                &menu,
                domain,
                laws,
                p.transport.horizon,
                partial,
                false,
            )
        };
        let live = create(p.envelope.law.marginals.clone())?;
        assert_eq!(live.slots, [None, Some(0)]);
        assert!(live.exclude(&[1], &[], &box_one, &empty)?.is_none());
        let loss = domain
            .payouts()?
            .iter()
            .position(|r| r[i].is_zero())
            .ok_or("no zero payout")?;
        let mut masses = vec![Q::zero(); domain.rows.len()];
        masses[loss] = Q::one();
        let bad = create(vec![masses])?;
        assert!(bad.exclude(&[0], &[], &box_one, &empty)?.is_none());
        let proof = bad
            .exclude(&[1], &[], &box_one, &empty)?
            .ok_or("unpriced loss")?;
        let rate = number(proof["upper"].as_str().ok_or("no upper")?)?;
        let wealth = sum_postings(
            &bad.basis
                .pools
                .iter()
                .map(|(_, v)| v.clone())
                .collect::<Vec<_>>(),
        );
        if partial {
            assert!(rate.is_zero());
        } else {
            assert!(rate.mul(&wealth).mul(&p.bound.elapsed) == o.worst_debit.neg());
        }
    }
    // Price the recorded action with an unrestricted residual. A fully
    // recovered zero-fill must return the reserved cash even on review;
    // completing the purchase on that residual must not get free credit.
    let valuation = d
        .intervention
        .as_ref()
        .ok_or("missing intervention")?
        .release
        .as_ref()
        .map_err(Clone::clone)?;
    let mut point = vec![Q::zero(); domain.rows.len()];
    point.push(Q::one());
    let settlement = release::horizon::Settlement {
        marginals: vec![point],
        mixtures: std::collections::BTreeMap::new(),
        review: Some(json!({"epsilon":"1"})),
    };
    let envelope = release::horizon::build(
        &a.input,
        valuation,
        domain,
        a.program,
        (p.bound.elapsed.clone(), &Q::zero()),
        settlement,
        &[(vec![Q::zero()], Q::one())],
    )?;
    let query = envelope.query();
    let model = query.model;
    let review = domain.rows.len();
    let outcomes = &model.actions[1].outcomes[3 * review..];
    assert!(outcomes.len() == 3);
    let cash = |state: usize| {
        sum_postings(
            &model.states[state]
                .pools
                .iter()
                .map(|b| b.opening_cash.clone())
                .collect::<Vec<_>>(),
        )
    };
    assert!(cash(outcomes[0].next_state) == cash(0).sub(&o.worst_debit));
    assert!(cash(outcomes[1].next_state) == cash(outcomes[0].next_state));
    assert!(cash(outcomes[2].next_state) == cash(0));
    let frontier = crate::settlement::support::Frontier::solve(envelope)?.receipt()?;
    assert_eq!(frontier["maximum_compatible_mass"], "0");
    assert_eq!(frontier["review_envelope"]["cash_bound_grade"], review);
    Ok(())
}

struct Incumbent {
    decision: EconomicDecision,
    lower: Q,
    upper: Q,
    gap: Q,
    basis: Basis,
}
#[derive(Default)]
pub(super) struct Search {
    best: Option<Incumbent>,
    other_upper: Option<Q>,
    count: usize,
    incompatible: bool,
}
impl Search {
    fn floor(&self, basis: &Basis) -> Q {
        match &self.best {
            Some(b) if &b.basis == basis => b.lower.clone(),
            _ => Q::zero(),
        }
    }
    pub(super) fn consider(
        &mut self,
        d: EconomicDecision,
        domain: &NativeDomain,
    ) -> Result<(), String> {
        let a = d
            .activation
            .as_ref()
            .ok_or("unfunded policy cannot be an incumbent")?;
        let m = &a.identified;
        if !d.admitted || !m.beats_hold() {
            return Err("unadmitted policy incumbent".into());
        }
        let lower = m.bound.positive_lower.clone();
        let upper = m.upper.clone();
        let basis = Basis::at(&a.input, domain, m.bound.elapsed.clone())?;
        if let Some(b) = &self.best {
            self.incompatible |= b.basis != basis;
        }
        let better = self
            .best
            .as_ref()
            .is_none_or(|b| lower.compare(&b.lower) == Cmp::Greater);
        let displaced = if better {
            let gap = d
                .intervention
                .as_ref()
                .ok_or("unbound intervention")?
                .release
                .as_ref()
                .map_err(Clone::clone)?
                .policy
                .maximum_gap
                .clone();
            self.best
                .replace(Incumbent {
                    decision: d,
                    lower,
                    upper,
                    basis,
                    gap,
                })
                .map(|b| b.upper)
        } else {
            Some(upper)
        };
        if let Some(x) = displaced {
            self.other_upper = Some(match self.other_upper.take() {
                Some(u) => u.max(&x),
                None => x,
            });
        }
        self.count += 1;
        Ok(())
    }
    pub(super) fn finish(self, cut: u64) -> (Option<EconomicDecision>, Value) {
        let Some(best) = self.best else {
            return (
                None,
                json!({"decision":"hold","cut":cut,"admitted_programs":0}),
            );
        };
        if self.incompatible {
            return (
                None,
                json!({"decision":"hold","cut":cut,"admitted_programs":self.count,"refused":"different funded bases or clocks require joint continuation"}),
            );
        }
        let rival = match self.other_upper {
            Some(x) => x,
            None => Q::zero(),
        };
        let upper = best.upper.max(&rival);
        let regret = rival.sub(&best.lower).max(&Q::zero());
        let scope = json!({"objective":"worst expected joint log growth per second, admitted native programs at one spendable horizon", "admitted_programs":self.count,"seconds":qs(&best.basis.seconds),"asset":best.basis.asset,"lower":qs(&best.lower),"upper":qs(&upper),"competing_upper":qs(&rival),"regret_upper":qs(&regret)});
        let d = best.decision;
        if regret.compare(&best.gap) == Cmp::Greater {
            return (
                None,
                json!({"decision":"hold","cut":cut,"choice":scope,"refused":"policy comparison gap exceeds verified tolerance"}),
            );
        }
        let row = json!({"decision":"intervene","cut":cut,"choice":scope,"selected":d.activation.as_ref().map(|a|&a.certificate)});
        (Some(d), row)
    }
}
