//! A forecast's finite scoring cells and the issuer's cash award are
//! different objects. Every grade has a reachable measurement witness.
//! A nonconstant cell carries the open interval of possible cash amounts.

use super::{
    contract_sources, number, Manifest, NativeDomain, NativeFactor, PublicMenu, PublicOrder,
};
use codec::order_wire::format_ratio;
use exact::{
    num::{Cmp, Mag, PosMag, Sign, Q},
    opt::Opt,
    payout::measured::{partition, AwardCell, Mark},
    schema::{ParamValue, Side},
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Listing, View};

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Open {
    pub low: String,
    pub high: Option<String>,
    /// Change of cash per unit of the common report. Independent
    /// determinations have no report coordinate.
    pub slope: Option<String>,
}

impl Open {
    fn contains(&self, x: &Q) -> Result<bool, String> {
        Ok(number(&self.low)?.compare(x) == Cmp::Less
            && match &self.high {
                Some(hi) => x.compare(&number(hi)?) == Cmp::Less,
                None => true,
            })
    }
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Grading {
    pub contract: String,
    pub records: Vec<u64>,
    /// Aligned with NativeFactor.outcomes. None is the exact point.
    pub cells: Vec<Option<Open>>,
    /// The final slot covers this issuer's determination interval,
    /// including its endpoints, jointly outside the ordinary image.
    pub determination: bool,
}

impl Grading {
    pub(super) fn validate(&self, factor: &NativeFactor) -> Result<(), String> {
        if factor.claims.len() != 1
            || self.cells.len() != factor.outcomes.len()
            || self.contract.is_empty()
            || self.records.is_empty()
            || self.records.windows(2).any(|p| p[0] >= p[1])
        {
            return Err("invalid measurement grading coordinates".into());
        }
        let mut intervals = Vec::new();
        for (index, (range, row)) in self.cells.iter().zip(&factor.outcomes).enumerate() {
            let [value] = row.as_slice() else {
                return Err("non-scalar measurement".into());
            };
            let sample = number(value)?;
            let cash = self.bounds(index, &sample)?;
            if cash.low.is_negative() {
                return Err("negative award grade".into());
            }
            if let Some(band) = range {
                if !band.contains(&sample)? {
                    return Err("grade witness outside its payment interval".into());
                }
            }
            if self.determination && index + 1 == self.cells.len() {
                if range.as_ref().is_none_or(|r| r.slope.is_some()) || cash.high.is_none() {
                    return Err("missing determination interval".into());
                }
            } else {
                if let Some(band) = range {
                    if number(band.slope.as_deref().ok_or("missing cash slope")?)?.is_zero() {
                        return Err("constant award given an open interval".into());
                    }
                }
                intervals.push((sample, cash, range.is_none()));
            }
        }
        intervals.sort_by(|(a, ..), (b, ..)| match a.compare(b) {
            Cmp::Less => std::cmp::Ordering::Less,
            Cmp::Equal => std::cmp::Ordering::Equal,
            Cmp::Greater => std::cmp::Ordering::Greater,
        });
        for pair in intervals.windows(2) {
            let (_, left, a) = &pair[0];
            let (_, right, b) = &pair[1];
            let high = left.high.as_ref().ok_or("overlapping upper ray")?;
            if high.compare(&right.low) == Cmp::Greater || (*a && *b && high == &right.low) {
                return Err("overlapping payment grades".into());
            }
        }
        Ok(())
    }

    fn bounds(&self, i: usize, sample: &Q) -> Result<Cash, String> {
        match self.cells.get(i).ok_or("unregistered cash grade")? {
            None => Ok(Cash::point(sample)),
            Some(band) => Ok(Cash {
                low: number(&band.low)?,
                high: band.high.as_deref().map(number).transpose()?,
            }),
        }
    }
}

/// Infimum and supremum over the registered grade. The endpoint of
/// an open interval is a bound, never a substituted keeper posting.
pub struct Cash {
    pub low: Q,
    pub high: Option<Q>,
}

impl Cash {
    fn point(value: &Q) -> Self {
        Self {
            low: value.clone(),
            high: Some(value.clone()),
        }
    }

    pub fn adverse(&self, side: Side) -> Result<&Q, String> {
        match side {
            Side::Buy => Ok(&self.low),
            Side::Sell => self
                .high
                .as_ref()
                .ok_or_else(|| "uncapped short liability".into()),
        }
    }
}

struct Column {
    factor: NativeFactor,
    slots: BTreeMap<String, usize>,
    grading: Grading,
}

impl Column {
    fn push(&mut self, cell: AwardCell, slope: Option<&Q>) -> Result<usize, String> {
        let Opt::Some { value: low } = cell.low else {
            return Err("unbounded negative award".into());
        };
        if low.is_negative() {
            return Err("negative measurement award".into());
        }
        let range = match cell.high {
            Opt::Some { value } if low == value && value == cell.sample => None,
            Opt::Some { value } => Some(Open {
                low: format_ratio(&low),
                high: Some(format_ratio(&value)),
                slope: slope.map(format_ratio),
            }),
            Opt::None => Some(Open {
                low: format_ratio(&low),
                high: None,
                slope: slope.map(format_ratio),
            }),
        };
        let score = format_ratio(&cell.sample);
        if let Some(i) = self.slots.get(&score) {
            if self.grading.cells[*i] != range {
                return Err("nonunique measurement cell".into());
            }
            return Ok(*i);
        }
        let i = self.factor.outcomes.len();
        self.slots.insert(score.clone(), i);
        self.factor.outcomes.push(vec![score]);
        self.grading.cells.push(range);
        Ok(i)
    }

    fn finish(mut self) -> NativeFactor {
        self.factor.grading = Some(self.grading);
        self.factor
    }
}

fn declaration(
    view: &View,
    l: &Listing,
    index: usize,
) -> Result<(Column, Box<view::terms::MeasuredAward>, Q), String> {
    view.check_contract_listing(l)?;
    let (term, spec) = view.public_spec(l)?.ok_or("missing measurement contract")?;
    let award = spec.award(l)?.ok_or("absent measurement terms")?;
    let asset = spec
        .settlement_currency
        .as_ref()
        .ok_or("measurement currency")?;
    let mut records: BTreeSet<_> = l
        .records
        .iter()
        .map(|m| match m {
            Mag::Small { value } if *value < view.cut_u64() => Ok(*value),
            Mag::Small { .. } | Mag::Wide { .. } => Err("invalid measurement record"),
        })
        .collect::<Result<_, _>>()?;
    let authority = contract_sources(view, term)?;
    records.extend(authority.iter().map(|a| a.seq));
    let factor = NativeFactor {
        id: index.to_string(),
        asset: scoped_key(asset.id()),
        claims: vec![scoped_key(l.agreement.id())],
        outcomes: Vec::new(),
        authority,
        grading: None,
    };
    let grading = Grading {
        contract: term.id.clone(),
        records: records.into_iter().collect(),
        cells: Vec::new(),
        determination: false,
    };
    let units = spec.contract_size.clone().ok_or("measurement multiplier")?;
    Ok((
        Column {
            factor,
            slots: BTreeMap::new(),
            grading,
        },
        award,
        units,
    ))
}

/// Each report cell separates strike equality, the native price increment
/// and the premium of every registered order. This uses no account state.
pub fn project(
    view: &View,
    listings: &[Listing],
    orders: &[PublicOrder],
) -> Result<NativeDomain, String> {
    let mut columns = Vec::new();
    let mut legs = Vec::new();
    // The column each leg belongs to, aligned with `legs`.
    let mut owners: Vec<usize> = Vec::new();
    let mut units = Vec::new();
    let mut marks = Vec::new();
    let mut review = Vec::new();
    let mut basis = None;
    for (index, listing) in listings.iter().enumerate() {
        let (column, award, unit) = declaration(view, listing, index)?;
        let key = (award.pays_on, award.domain);
        if basis.get_or_insert_with(|| key.clone()) != &key {
            return Err("claims do not share a settlement variable".into());
        }
        for p in &listing.params {
            if p.quantity.id().registry() == b"term" && p.quantity.id().code() == b"price_tick" {
                let ParamValue::Scalar { value } = &p.value else {
                    return Err("invalid price tick".into());
                };
                if !value.is_positive() {
                    return Err("nonpositive price tick".into());
                }
                marks.push(Mark {
                    column: index,
                    amount: value.mul(&unit),
                });
            }
        }
        review.push(award.determination);
        units.push(unit);
        // A column pays the sum of its award's legs; every leg cuts the shared partition.
        owners.extend(std::iter::repeat_n(columns.len(), 1 + award.further.len()));
        legs.push(award.normal);
        legs.extend(award.further);
        columns.push(column);
    }
    for order in orders {
        // Physical deliveries follow the native columns.
        if let Some(unit) = units.get(order.claim) {
            marks.push(Mark {
                column: order.claim,
                amount: number(&order.limit)?.mul(unit),
            });
        }
    }
    let (_, domain) = basis.ok_or("no declared measurement")?;
    let Opt::Some { value: cells } = partition(domain, &legs, &marks) else {
        return Err("measurement partition failed".into());
    };
    let mut rows = Vec::new();
    let mut seen = BTreeSet::new();
    for cell in cells {
        let row = columns
            .iter_mut()
            .enumerate()
            .map(|(index, column)| {
                let mut award: Option<(AwardCell, Q)> = None;
                for (leg, _) in legs.iter().zip(&owners).filter(|(_, owner)| **owner == index) {
                    let slope = match cell.point.compare(&leg.piece.start_knot) {
                        Cmp::Less => leg.left_slope.clone(),
                        Cmp::Equal | Cmp::Greater => leg.piece.slope.clone(),
                    };
                    let part = cell.award(leg);
                    award = Some(match award {
                        None => (part, slope),
                        Some((sum, total)) => (
                            AwardCell {
                                sample: sum.sample.add(&part.sample),
                                low: add_ends(sum.low, part.low),
                                high: add_ends(sum.high, part.high),
                            },
                            total.add(&slope),
                        ),
                    });
                }
                let (cell_award, slope) = award.ok_or("a column without a leg")?;
                column.push(cell_award, Some(&slope))
            })
            .collect::<Result<Vec<_>, _>>()?;
        if seen.insert(row.clone()) {
            rows.push(row);
        }
    }
    if review.iter().any(Option::is_some) {
        // All independent determinations within these signed bounds
        // form one residual set after removing the ordinary rows. Keep
        // the full bounds in the cash problem, even at zero model mass.
        let mut row = Vec::new();
        for (column, interval) in columns.iter_mut().zip(review) {
            let (low, high) = interval.ok_or("inconsistent determination rights")?;
            if low.compare(&high) != Cmp::Less {
                return Err("degenerate exchange determination".into());
            }
            let half = Q::from_u64_ratio(Sign::Pos, 1, PosMag::after(&Mag::one()));
            let sample = low.add(&high).mul(&half);
            let index = column.factor.outcomes.len();
            if column.push(
                AwardCell {
                    low: Opt::Some { value: low },
                    high: Opt::Some { value: high },
                    sample,
                },
                None,
            )? != index
            {
                return Err("determination overlaps a scoring witness".into());
            }
            column.grading.determination = true;
            row.push(index);
        }
        rows.push(row);
    }
    let factors = columns.into_iter().map(Column::finish).collect();
    Ok(NativeDomain { factors, rows })
}

/// Compatible scores and the last physical receipt, if every claim has
/// resolved. Even one compatible row confers no right to release cash.
pub struct Observed {
    pub rows: Vec<usize>,
    pub release: Option<u64>,
}

impl Manifest {
    /// A composite score records the complement of the listed ordinary
    /// vectors. Seeing one favorable component never rules out a later
    /// disagreement. Only the final receipt can rule out that complement.
    pub fn observed(&self, resolved: &[Option<(u64, Q)>], cut: u64) -> Result<Observed, String> {
        let mut observed = self.domain.observed(resolved, cut)?;
        if let Some(residual) = self
            .observation
            .as_ref()
            .and_then(|o| o.menu.as_ref()?.residual_grade)
        {
            if residual.checked_add(1) != Some(self.domain.rows.len())
                || residual == 0
                || self.domain.factors.iter().any(|f| f.grading.is_some())
            {
                return Err("invalid composite scoring cell".into());
            }
            observed.rows.retain(|&i| i != residual);
            if observed.release.is_none() || observed.rows.is_empty() {
                observed.rows.push(residual);
            }
        }
        Ok(observed)
    }
}

impl NativeDomain {
    pub fn determination_row(&self) -> Option<usize> {
        if self.factors.first()?.grading.as_ref()?.determination {
            self.rows.len().checked_sub(1)
        } else {
            None
        }
    }

    pub fn cash_bounds(&self) -> Result<Vec<Vec<Cash>>, String> {
        let outcomes = self.payouts()?;
        self.rows
            .iter()
            .zip(outcomes)
            .map(|(row, values)| {
                let mut cash = Vec::with_capacity(values.len());
                for (factor, &slot) in self.factors.iter().zip(row) {
                    for _ in &factor.claims {
                        let sample = &values[cash.len()];
                        let bound = match &factor.grading {
                            Some(g) => g.bounds(slot, sample)?,
                            None => Cash::point(sample),
                        };
                        cash.push(bound);
                    }
                }
                Ok(cash)
            })
            .collect()
    }

    /// Rebuild every interval from the issuer and the committed order
    /// marks. An ungraded issue retains its exact original point scores.
    pub fn verify_grading(&self, view: &View, menu: Option<&PublicMenu>) -> Result<(), String> {
        if !self.factors.iter().any(|f| f.grading.is_some()) {
            for id in self.claims() {
                if let Some(listing) = view.listing(&id) {
                    if view
                        .public_spec(&listing)?
                        .is_some_and(|(_, spec)| spec.measured.is_some())
                    {
                        return Err("missing signed payment partition".into());
                    }
                }
            }
            return Ok(());
        }
        if menu.is_some_and(|m| m.residual_grade.is_some()) {
            return Err("overlapping measurement and composite grading".into());
        }
        let listings = self
            .claims()
            .map(|id| view.listing(&id).ok_or("retired fixing"))
            .collect::<Result<Vec<_>, _>>()?;
        let orders = match menu {
            Some(m) => m.orders.as_slice(),
            None => &[],
        };
        let mut expected = project(view, &listings, orders)?;
        if expected.factors.len() != self.factors.len() {
            return Err("foreign fixing dimensions".into());
        }
        for (expected, received) in expected.factors.iter_mut().zip(&self.factors) {
            expected.id.clone_from(&received.id);
            if expected != received {
                return Err("changed fixing or payment intervals".into());
            }
        }
        if self.rows != expected.rows {
            return Err("incomplete, foreign or reordered measurement partition".into());
        }
        Ok(())
    }

    /// Match the signed intervals to known amounts at the exclusive
    /// receipt cut. A future ruling can still occupy the review region
    /// even when every award seen so far matches an ordinary outcome.
    pub fn observed(&self, resolved: &[Option<(u64, Q)>], cut: u64) -> Result<Observed, String> {
        if self.claims().count() != resolved.len() {
            return Err("misaligned measurement evidence".into());
        }
        let review = self.determination_row();
        let mut release = (!resolved.is_empty()).then_some(0);
        let mut offset = 0;
        let mut rows = (0..self.rows.len()).collect::<Vec<_>>();
        let mut displacement = vec![None; rows.len()];
        for (i, f) in self.factors.iter().enumerate() {
            for j in 0..f.claims.len() {
                let value = &resolved[offset];
                offset += 1;
                let Some((seq, amount)) = value.as_ref().filter(|(seq, _)| *seq < cut) else {
                    release = None;
                    continue;
                };
                release = release.map(|prior| prior.max(*seq));
                let mut compatible = Vec::with_capacity(f.outcomes.len());
                for (slot, outcome) in f.outcomes.iter().enumerate() {
                    let point = outcome.get(j).ok_or("misaligned award")?;
                    let mut delta = None;
                    let matched = match &f.grading {
                        Some(g) if g.determination && slot + 1 == g.cells.len() => {
                            let cash = g.bounds(slot, &number(point)?)?;
                            let high = cash.high.as_ref().ok_or("missing ruling cap")?;
                            amount.compare(&cash.low) != Cmp::Less
                                && amount.compare(high) != Cmp::Greater
                        }
                        Some(g) => match g.cells.get(slot).ok_or("missing award interval")? {
                            Some(cell) if cell.contains(amount)? => {
                                let Q::Of { sign, size } =
                                    number(cell.slope.as_deref().ok_or("missing cash slope")?)?
                                else {
                                    return Err("zero cash slope".into());
                                };
                                delta = Some(amount.sub(&number(point)?).over(sign, &size));
                                true
                            }
                            Some(_) => false,
                            None => &number(point)? == amount,
                        },
                        None => &number(point)? == amount,
                    };
                    compatible.push((matched, delta));
                }
                rows.retain(|&r| {
                    let Some((true, delta)) = self.rows[r].get(i).and_then(|s| compatible.get(*s))
                    else {
                        return false;
                    };
                    // Every nonconstant award must invert to the same
                    // displacement from this row's registered report.
                    delta
                        .as_ref()
                        .is_none_or(|d| displacement[r].get_or_insert_with(|| d.clone()) == d)
                });
            }
        }
        if release.is_some() && rows.len() > 1 {
            rows.retain(|&r| Some(r) != review);
        }
        if self.factors.iter().any(|f| f.grading.is_some())
            && (rows.is_empty() || (release.is_some() && rows.len() != 1))
        {
            return Err("payment outside or ambiguous in signed award domain".into());
        }
        Ok(Observed { rows, release })
    }
}

/// The sum of two cell ends, unbounded where either is.
fn add_ends(a: Opt<Q>, b: Opt<Q>) -> Opt<Q> {
    match (a, b) {
        (Opt::Some { value: a }, Opt::Some { value: b }) => Opt::Some { value: a.add(&b) },
        (Opt::None, _) | (_, Opt::None) => Opt::None,
    }
}
