//! Minimum joint completion requirement over every registered quantity
//! vector. Reuse the selector's branch partition. The cash-only diagnostic
//! relaxes account assignment; it cannot grant custody authority.
use super::{ladder::Ticket, qs, Criterion, Face, Market, Settlement, Surface};
use crate::economic::policy::group::{Batch, Family, Span};
use exact::funding::LotRange;
use exact::num::Q;
use proposer::growth::completion::{Column, Exposure};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use view::{scoped_key, Key};

struct Axis<'a> {
    order: usize,
    book: usize,
    grid: Ticket,
    face: Face<'a>,
    unit_floor: Q,
}

impl Axis<'_> {
    fn draw(&self, quantity: &Q) -> Result<Q, String> {
        self.face.debit(quantity, &self.face.request.limit)
    }
}

impl Market<'_> {
    fn axis(
        &self,
        order: usize,
        books: &mut BTreeMap<(String, Key), usize>,
    ) -> Result<Axis<'_>, String> {
        let face = self.face(order)?;
        let request = &face.request;
        let terms = face.terms;
        let grid = if self.grades.registration.sweep {
            Ticket {
                lot: terms.least_fill.to_q(),
                lots: terms.conditions.lots(
                    &terms.least_fill,
                    &request.limit,
                    &request.quantity,
                )?,
            }
        } else {
            Ticket {
                lot: request.quantity.clone(),
                lots: LotRange {
                    first: Q::one(),
                    last: Q::one(),
                },
            }
        };
        if grid.lot.mul(&grid.lots.last) != request.quantity {
            return Err("upper quantity differs from registration".into());
        }
        let cap = face.debit(&request.quantity, &request.limit)?;
        let principal = grid.lot.mul(&face.principal);
        if cap.sub(&principal.mul(&grid.lots.last)).is_negative() {
            return Err("unsupported principal floor".into());
        }
        let unit_floor = if grid.lots.last == Q::one() {
            cap
        } else {
            let floor = crate::economic::scalable(
                terms, request.side, &request.quantity, &request.limit, face.mode, &cap,
            )?;
            proposer::qmath::q_div(&floor, &grid.lots.last).map_err(|e| e.to_string())?
        };
        let time = self.view.current_utc().ok_or("missing economic clock")?;
        let native = self
            .view
            .execution_book(&request.origin, face.id, &time)
            .ok_or("retired book")?;
        let key = (
            request.origin.clone(),
            scoped_key(native.authority.listing.id()),
        );
        let next = books.len();
        let book = crate::economic::shadow::book_choice(
            *books.entry(key).or_insert(next), self.grades.registration.passive(),
            request.side == exact::schema::Side::Buy, native.mirror.is_some(),
        )?;
        Ok(Axis {
            order,
            book,
            grid,
            face,
            unit_floor,
        })
    }
}

/// One common feasible grade law for every ticket. Paying a fraction
/// m of every grade is just an adverse witness. The leaf optimizer may
/// choose a different dependence, including a mixture inside a survivor.
struct Law {
    id: [u8; 32],
    vertex: usize,
    expected: Vec<Q>,
}

struct Menu<'a> {
    axes: Vec<Axis<'a>>,
    laws: Vec<Law>,
    settlement: &'a Settlement,
    opportunity: &'a Q,
    grades: usize,
}

struct Best {
    lower: Q,
    upper: Q,
    example: Option<Value>,
}

struct Price {
    mass: Q,
    paid: Vec<Q>,
    proof: Value,
}

/// Cache the common paid measures at the incumbent. A new incumbent
/// changes the constraint, not the menu or the grades. Store each
/// certificate once even if it bounds many disjoint boxes.
#[derive(Default)]
struct Cuts {
    current: Option<Price>,
    records: Vec<Value>,
}

impl Menu<'_> {
    fn laws(&mut self) -> Result<(), String> {
        for h in &self.settlement.families {
            for (vertex, p) in h.vertices.iter().enumerate() {
                if p.len() != self.grades + usize::from(self.settlement.review.is_some()) {
                    return Err("inconsistent number of payout grades".into());
                }
                let mut expected = Vec::new();
                for axis in &self.axes {
                    let unit = proposer::qmath::q_dot(&axis.face.unit_credit, &p[..self.grades])
                        .map_err(|e| e.to_string())?;
                    expected.push(unit.mul(&axis.grid.lot));
                }
                self.laws.push(Law {
                    id: h.id,
                    vertex,
                    expected,
                });
            }
        }
        if self.laws.is_empty() {
            return Err("missing cash hypothesis".into());
        }
        Ok(())
    }

    fn separate(&self, mass: &Q) -> Result<Price, String> {
        let columns = self
            .axes
            .iter()
            .map(|axis| {
                let quantity = axis.grid.lot.mul(&axis.grid.lots.last);
                let mut credit = axis
                    .face
                    .unit_credit
                    .iter()
                    .map(|x| x.mul(&quantity))
                    .collect::<Vec<_>>();
                if self.settlement.review.is_some() {
                    credit.push(Q::zero());
                }
                Column {
                    book: axis.book,
                    credit,
                    debit: axis.unit_floor.mul(&axis.grid.lots.last),
                }
            })
            .collect::<Vec<_>>();
        let hypotheses = self
            .settlement
            .families
            .iter()
            .map(|h| h.vertices.as_slice())
            .collect::<Vec<_>>();
        let exposure = Exposure {
            columns: &columns,
            hypotheses: &hypotheses,
        };
        let cut = exposure.separate(mass).map_err(|e| e.to_string())?;
        let mut distribution = vec![Q::zero(); self.grades];
        for row in &cut.paid {
            for (sum, amount) in distribution.iter_mut().zip(row) {
                *sum = sum.add(amount);
            }
        }
        let paid = self
            .axes
            .iter()
            .map(|axis| {
                let unit = proposer::qmath::q_dot(&distribution, &axis.face.unit_credit)
                    .map_err(|e| e.to_string())?;
                Ok::<_, String>(unit.mul(&axis.grid.lot))
            })
            .collect::<Result<_, _>>()?;
        let hypotheses = self
            .settlement
            .families
            .iter()
            .enumerate()
            .map(|(h, family)| {
                json!({"survivor":family.id,
                "weights":cut.weights[h].iter().map(qs).collect::<Vec<_>>(),
                "paid":cut.paid[h].iter().map(qs).collect::<Vec<_>>()})
            })
            .collect::<Vec<_>>();
        let proof = json!({"completion":qs(mass),"hypotheses":hypotheses,
            "upper_before_displacement":qs(&cut.upper)});
        Ok(Price {
            mass: mass.clone(),
            paid,
            proof,
        })
    }

    /// Jensen gives E log(W'/target) ≤ log(E W'/target) for any
    /// positive opening. A single feasible coupling with nonpositive
    /// expected surplus excludes the entire box at this completion.
    /// Each optional physical book contributes at most one ticket.
    fn exclude(
        &self,
        selected: &[usize],
        optional: &[usize],
        spans: &[Span],
        opening: Option<&Q>,
        mass: &Q,
        cuts: &mut Cuts,
    ) -> Result<Option<Value>, String> {
        let mut min_debit = Q::zero();
        let mut mandatory = Vec::new();
        for (&i, span) in selected.iter().zip(spans) {
            let axis = &self.axes[i];
            let amount = axis.grid.lot.mul(&span.lo);
            let minimum = axis.draw(&amount)?;
            min_debit = min_debit.add(&minimum);
            mandatory.push((i, span, minimum));
        }
        if let Some(cash) = opening {
            if !cash.sub(&min_debit).is_positive() {
                return Ok(Some(json!({"minimum_debit":qs(&min_debit),
                    "requires_positive_unresolved_cash":qs(cash)})));
            }
        }
        let price = |payment: &dyn Fn(usize) -> Q| {
            let mut gain = self.opportunity.neg();
            for &(i, span, ref minimum) in &mandatory {
                let paid = payment(i);
                let net = paid.sub(&self.axes[i].unit_floor);
                let linear = net.mul(if net.is_negative() {
                    &span.lo
                } else {
                    &span.hi
                });
                // At a fixed limit every order fold is nondecreasing in
                // the number of lots, including once-per-ticket charges.
                let independent = paid.mul(&span.hi).sub(minimum);
                gain = gain.add(&linear.min(&independent));
            }
            let mut by_book = BTreeMap::new();
            for &i in optional {
                let axis = &self.axes[i];
                let net = payment(i).sub(&axis.unit_floor);
                if net.is_positive() {
                    let best = by_book.entry(axis.book).or_insert_with(Q::zero);
                    *best = best.max(&net.mul(&axis.grid.lots.last));
                }
            }
            for value in by_book.into_values() {
                gain = gain.add(&value);
            }
            gain
        };
        for law in &self.laws {
            let gain = price(&|i| law.expected[i].mul(mass));
            if !gain.is_positive() {
                return Ok(Some(json!({"survivor":law.id,"vertex":law.vertex,
                    "paid_fraction_each_grade":qs(mass),"expected_surplus_upper":qs(&gain)})));
            }
        }
        if mass == &Q::one() && self.laws.len() == 1 {
            return Ok(None);
        }
        if cuts.current.as_ref().is_none_or(|p| p.mass != *mass) {
            cuts.current = Some(self.separate(mass)?);
        }
        if let Some(cut) = &mut cuts.current {
            let gain = price(&|i| cut.paid[i].clone());
            if !gain.is_positive() {
                if !cut.proof.is_null() {
                    cuts.records.push(cut.proof.take());
                }
                return Ok(Some(json!({"coupling":cuts.records.len()-1,
                    "expected_surplus_upper":qs(&gain)})));
            }
        }
        Ok(None)
    }

    fn consider(
        &self,
        ids: &[usize],
        quantities: &[Q],
        opening: Option<&Q>,
        best: &mut Best,
    ) -> Result<(), String> {
        let mut debit = Q::zero();
        let mut credits = vec![Q::zero(); self.grades];
        for (&i, quantity) in ids.iter().zip(quantities) {
            let axis = &self.axes[i];
            debit = debit.add(&axis.draw(quantity)?);
            for (sum, value) in credits.iter_mut().zip(&axis.face.unit_credit) {
                *sum = sum.add(&quantity.mul(value));
            }
        }
        let estimate = match opening {
            Some(cash) => {
                if !cash.sub(&debit).is_positive() {
                    return Ok(());
                }
                let surface = Surface::price(cash, &debit, self.opportunity, &credits)
                    .map_err(|e| e.to_string())?;
                Criterion::Growth(&surface).price(self.settlement, &credits)?
            }
            None => {
                Criterion::Mean(&debit.add(self.opportunity)).price(self.settlement, &credits)?
            }
        };
        best.lower = best.lower.min(&estimate.lower);
        if best.upper.sub(&estimate.upper).is_positive()
            || (best.example.is_none() && estimate.lower != Q::one())
        {
            best.upper = estimate.upper.clone();
            best.example = Some(json!({
                "orders":ids.iter().map(|&i| self.axes[i].order).collect::<Vec<_>>(),
                "quantities":quantities.iter().map(qs).collect::<Vec<_>>(),
                "debit":qs(&debit),"credits":credits.iter().map(qs).collect::<Vec<_>>(),
                "completion":estimate.receipt()
            }));
        }
        Ok(())
    }

    fn solve(&self, opening: Option<&Q>) -> Result<(Value, Q), String> {
        let mut family = Family::all(self.axes.iter().map(|a| (a.book, a.grid.clone())));
        let mut best = Best {
            lower: Q::one(),
            upper: Q::one(),
            example: None,
        };
        let mut cuts = Cuts::default();
        while let Some(batch) = family.next(|ids, optional, spans| {
            self.exclude(ids, optional, spans, opening, &best.upper, &mut cuts)
        })? {
            let Batch::Joint(ids, quantities) = batch else {
                return Err("unpriced declared cash seeds".into());
            };
            self.consider(&ids, &quantities, opening, &mut best)?;
        }
        let mut report = json!({"opening":opening.map(qs),
            "minimum_completion_strictly_above":[qs(&best.lower),qs(&best.upper)],
            "best":best.example,"couplings":cuts.records});
        family.finish(&mut report)?;
        Ok((report, best.lower))
    }
}

pub(super) fn price(market: &Market<'_>, settlement: &Settlement) -> Result<Value, String> {
    let mut units = BTreeMap::<Key, Vec<Axis<'_>>>::new();
    let mut books = BTreeMap::new();
    let mut obligations = Vec::new();
    let count = market.domain.claims().count();
    for (index, order) in market.menu.orders.iter().enumerate() {
        if order.claim >= count {
            continue;
        }
        match market.axis(index, &mut books) {
            Ok(axis) => units
                .entry(scoped_key(axis.face.asset.id()))
                .or_default()
                .push(axis),
            Err(reason) => obligations.push(json!({"order":index,"requires":reason})),
        }
    }
    let mut results = Vec::new();
    for (unit, axes) in units {
        let basis = market.bases.get(&unit).ok_or("missing settlement basis")?;
        let mut menu = Menu {
            axes,
            laws: Vec::new(),
            settlement,
            opportunity: &market.opportunity,
            grades: market.payouts.len(),
        };
        menu.laws()?;
        let (any, floor) = menu.solve(None)?;
        let columns = menu
            .axes
            .iter()
            .map(|a| {
                json!({"order":a.order,"book_group":a.book,"lot":qs(&a.grid.lot),
                "first":qs(&a.grid.lots.first),"last":qs(&a.grid.lots.last),
                "debit_floor_per_lot":qs(&a.unit_floor)})
            })
            .collect::<Vec<_>>();
        let mut result = json!({"unit":unit,"columns":columns,
            "mean_surplus_at_any_scale":any,
            "nonpositive_even_at_full_recovery":floor == Q::one()});
        if let Err(reason) = &basis.covered {
            result["funding_requirement"] = json!(reason);
        }
        if floor != Q::one() {
            if let Ok(opening) = &basis.covered {
                result["covered_cash"] = menu.solve(Some(opening))?.0;
            }
            if let Some(opening) = &basis.scenario {
                result["word_bound_as_hypothetical_opening"] = menu.solve(Some(opening))?.0;
            }
        }
        results.push(result);
    }
    Ok(json!({"units":results,"obligations":obligations,
        "scope":"Cash purchases against holding cash. Arithmetic surplus is necessary for positive growth at any scale. Finite openings use log growth. Funding assignments and execution still require admission.",
        "index":"Branch indices name the unit's columns. Each column cites an original market order."}))
}

#[cfg(test)]
pub(in crate::economic) fn check_recorded(
    original: &view::View,
    changed: &view::View,
    domain: &intake::forecast::NativeDomain,
    menu: &intake::forecast::PublicMenu,
) -> Result<(), String> {
    use crate::economic::release::horizon::Hypothesis;
    use std::collections::BTreeSet;
    // Use the recorded Atlanta ladders. Under a controlled fixing
    // below both strikes only the NO purchases receive a dollar.
    let rows = domain.payouts()?;
    let grade = rows
        .iter()
        .position(|row| {
            row.iter().zip(domain.claims()).all(|(x, id)| {
                *x == if matches!(
                    id.id().code(),
                    b"UHATL_121326_54_NO" | b"UHATL_121326_55_NO"
                ) {
                    Q::one()
                } else {
                    Q::zero()
                }
            })
        })
        .ok_or("missing shared low fixing")?;
    let mut point = vec![Q::zero(); rows.len()];
    point[grade] = Q::one();
    let ordinary = BTreeSet::from([grade]);
    let evaluate = |view, settlement: &Settlement| {
        let grades = super::Grades {
            ordinary: &ordinary,
            contamination: None,
            settlement: Some(settlement),
            registration: super::Registration::SWEEP,
        };
        super::evaluate(view, domain, menu, grades, 600_000_000_000, Some("1"), true)
    };
    let mut support = Settlement {
        families: vec![Hypothesis {
            id: [7; 32],
            vertices: vec![point],
        }],
        review: None,
    };
    for (view, count, price, n) in [
        (original, "1549", "421/1400", 2),
        (changed, "30", "58/175", 1),
    ] {
        // The minimum of (1 + .26 a + .27 b)/(a + b) over the
        // displayed counts is at 14 + 14. The replacement retires
        // the second book, leaving .26 + 1/14.
        let report = evaluate(view, &support)?;
        let family = &report["cash_families"];
        let value = &family["units"][0]["mean_surplus_at_any_scale"];
        assert_eq!(value["family"]["coverage"]["current"], count, "{family}");
        assert_eq!(
            value["minimum_completion_strictly_above"],
            json!([price, price])
        );
        assert_eq!(value["best"]["quantities"], json!(vec!["14"; n]));
    }
    let mut adverse = vec![Q::zero(); rows.len() + 1];
    adverse[rows.len()] = Q::one();
    support.families[0].vertices[0].push(Q::zero());
    support.families[0].vertices.push(adverse);
    support.review = Some(json!({"epsilon":"1"}));
    let report = evaluate(original, &support)?;
    let family = &report["cash_families"]["units"][0];
    assert_eq!(family["nonpositive_even_at_full_recovery"], true);
    let all = &family["mean_surplus_at_any_scale"]["family"];
    assert_eq!(all["coverage"]["additional_bounded"], "1549");
    assert_eq!(all["exclusions"][0]["bound"]["vertex"], 1);
    assert_eq!(
        all["exclusions"][0]["bound"]["paid_fraction_each_grade"],
        "1"
    );
    Ok(())
}
