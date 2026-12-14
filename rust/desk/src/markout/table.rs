//! Counts over the labelled actions, as of the last item observed. A cell is
//! addressed only by coordinates the venue itself makes discrete: the route,
//! the order's side and mode, its limit on the venue's price grid, the quoted
//! spread at issue, and the delay of the label. Nothing is binned here.
//!
//! These counts are what a learned read has to beat, and what stands in for
//! one until it has been scored.
use super::{Action, ActionId, Baseline, Emitted, Key, Kind, Label, LabelId, Source};
use exact::{
    num::{PosMag, PosQ, Sign, Q},
    schema::Side,
};
use intake::order_wire::format_ratio;
use std::{collections::BTreeMap, sync::Arc};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Coordinate {
    pub origin: String,
    pub buy: bool,
    pub immediate: bool,
    pub post_only: bool,
    /// The desk's own order, labelled by the venue's fills.
    pub own: bool,
    pub limit: String,
    /// Ask less bid at issue, where both were quoted.
    pub spread: Option<String>,
    pub horizon_ns: u64,
}

#[derive(Clone)]
pub struct Cell {
    /// The order in which this cell was first counted in its table: its share of the risk
    /// any bound on it is held to is fixed when it appears and never moves.
    pub first: u64,
    /// Fill labels observed through their whole delay.
    pub labels: u64,
    /// Fill labels cut short by a gap, a close or an unobserved print stream.
    pub censored: u64,
    /// Labels with any quantity filled, and with the whole order filled.
    pub filled: u64,
    pub whole: u64,
    pub quantity: Q,
    pub filled_quantity: Q,
    /// Labels whose execution was priced, and their summed signed cash.
    pub priced: u64,
    pub cash: Q,
    /// Priced labels that could also be closed into the displayed depth at
    /// this delay, and the summed cash of opening and closing.
    pub exits: u64,
    pub round_trip: Q,
    /// Priced labels whose listing has since finally settled, the quantity
    /// they filled, and the summed cash of opening and the award.
    pub settled: u64,
    pub settled_quantity: Q,
    pub realized: Q,
    /// Listings finally determined while this cell had labels on them, each once however many
    /// labels it had, and of those the ones that paid the cell's side an award. One
    /// determination is one trial: a thousand quotes on one contract share its outcome.
    pub determinations: u64,
    pub paid: u64,
    /// The joint table of fill and outcome, summed over determinations: each determination adds
    /// the share of its labels that filled whole and the share that did not, under whether it
    /// paid the cell's side. In order: filled and paid, filled and unpaid, unfilled and paid,
    /// unfilled and unpaid. The four sum to `determinations`. Adverse selection is the gap
    /// between the filled rows' paid share and the unfilled rows'.
    pub joint: [Q; 4],
}

impl Default for Cell {
    fn default() -> Self {
        Self {
            first: 0,
            labels: 0,
            censored: 0,
            filled: 0,
            whole: 0,
            quantity: Q::zero(),
            filled_quantity: Q::zero(),
            priced: 0,
            cash: Q::zero(),
            exits: 0,
            round_trip: Q::zero(),
            settled: 0,
            settled_quantity: Q::zero(),
            realized: Q::zero(),
            determinations: 0,
            paid: 0,
            joint: [Q::zero(), Q::zero(), Q::zero(), Q::zero()],
        }
    }
}

impl Cell {
    /// A lower bound on the share of observed orders filled whole, valid at
    /// every count, at the caller's risk.
    pub fn whole_lower(&self, alpha: &Q) -> Result<Q, String> {
        super::bound::bound(self.labels, self.whole, alpha)
    }

    /// A lower bound on the chance of each joint cell of fill and outcome for an order of this
    /// kind, at the caller's risk for each, valid at every count.
    pub fn joint_lower(&self, alpha: &Q) -> Result<[Q; 4], String> {
        let mut out = [Q::zero(), Q::zero(), Q::zero(), Q::zero()];
        for (slot, hits) in out.iter_mut().zip(&self.joint) {
            *slot = super::bound::bound_q(self.determinations, hits, alpha)?;
        }
        Ok(out)
    }
}

/// What one cell's labels on a listing leave open until it settles: every label observed and
/// how many filled whole, and for the filled priced ones their quantities and cash.
#[derive(Clone)]
struct Held {
    observed: u64,
    whole: u64,
    labels: u64,
    long: Q,
    short: Q,
    cash: Q,
}
impl Default for Held {
    fn default() -> Self {
        Self {
            observed: 0,
            whole: 0,
            labels: 0,
            long: Q::zero(),
            short: Q::zero(),
            cash: Q::zero(),
        }
    }
}

struct Applied {
    outcome: Key,
    pay: Option<Q>,
    short_pay: Option<Q>,
    held: BTreeMap<Coordinate, Held>,
}

struct Open {
    action: Arc<Action>,
    at: Coordinate,
    // Registered delays still to be marked.
    left: usize,
    // The fill label awaiting the mark of the same delay.
    fill: Option<(u64, Q, Option<Q>, bool)>,
}

#[derive(Default)]
pub struct Table {
    cut: u64,
    // Cells counted so far; the next new cell's `first`.
    created: u64,
    open: BTreeMap<ActionId, Open>,
    cells: BTreeMap<Coordinate, Cell>,
    held: BTreeMap<Key, BTreeMap<Coordinate, Held>>,
    // Final awards applied, by the notice that stated them, so a later
    // retraction returns exactly what it took.
    applied: BTreeMap<LabelId, Applied>,
}

impl Table {
    fn cell_at<'a>(
        cells: &'a mut BTreeMap<Coordinate, Cell>,
        created: &mut u64,
        at: &Coordinate,
    ) -> &'a mut Cell {
        cells.entry(at.clone()).or_insert_with(|| {
            let cell = Cell {
                first: *created,
                ..Cell::default()
            };
            *created += 1;
            cell
        })
    }

    /// The last cut an observed item was issued or became usable at.
    pub fn cut(&self) -> u64 {
        self.cut
    }
    pub fn cell(&self, at: &Coordinate) -> Option<&Cell> {
        self.cells.get(at)
    }
    pub fn cells(&self) -> impl Iterator<Item = (&Coordinate, &Cell)> {
        self.cells.iter()
    }

    pub fn observe(&mut self, item: &Emitted) {
        match item {
            Emitted::Action(action, baseline) => self.issue(action, baseline),
            Emitted::Label(label) => self.label(label),
        }
    }

    /// The cell an action's label at a delay is counted in.
    pub fn coordinate(action: &Action, baseline: &Baseline, horizon_ns: u64) -> Coordinate {
        let spread = match (&baseline.bid, &baseline.ask) {
            (Some(bid), Some(ask)) => Some(format_ratio(&ask.sub(bid))),
            _ => None,
        };
        Coordinate {
            origin: action.origin.clone(),
            buy: action.side == Side::Buy,
            immediate: action.mode.immediate(),
            post_only: action.mode.post_only,
            own: matches!(action.source, Source::Own { .. }),
            limit: format_ratio(&action.limit),
            spread,
            horizon_ns,
        }
    }
    /// What has been counted so far for orders like this one at this delay.
    pub fn for_action(&self, action: &Action, baseline: &Baseline, horizon_ns: u64) -> Option<&Cell> {
        self.cells.get(&Self::coordinate(action, baseline, horizon_ns))
    }

    fn issue(&mut self, action: &Arc<Action>, baseline: &Baseline) {
        self.cut = self.cut.max(action.cut);
        let at = Self::coordinate(action, baseline, 0);
        self.open.insert(
            action.id(),
            Open {
                action: action.clone(),
                at,
                left: action.horizons.len(),
                fill: None,
            },
        );
    }

    fn label(&mut self, label: &Label) {
        self.cut = self.cut.max(label.usable);
        match &label.kind {
            // A change row repeats in the delay's own label whatever it moved.
            Kind::Fill { .. } if label.change => {}
            Kind::Fill { filled, cash, .. } => {
                if let Some(open) = self.open.get_mut(&label.action) {
                    open.fill = Some((label.horizon_ns, filled.clone(), cash.clone(), label.censored));
                }
            }
            Kind::Markout { exit, .. } => {
                let Some(open) = self.open.get_mut(&label.action) else {
                    return;
                };
                let Some((horizon, filled, cash, censored)) = open.fill.take() else {
                    return;
                };
                if horizon != label.horizon_ns {
                    return;
                }
                let at = Coordinate {
                    horizon_ns: horizon,
                    ..open.at.clone()
                };
                let action = open.action.clone();
                // One mark per registered delay: the count reaches zero with the last.
                open.left -= usize::from(open.left > 0);
                if open.left == 0 {
                    self.open.remove(&label.action);
                }
                let cell = Self::cell_at(&mut self.cells, &mut self.created, &at);
                if censored {
                    cell.censored += 1;
                    return;
                }
                cell.labels += 1;
                cell.quantity = cell.quantity.add(&action.quantity);
                cell.filled_quantity = cell.filled_quantity.add(&filled);
                if filled.is_positive() {
                    cell.filled += 1;
                }
                let whole = filled == action.quantity;
                if whole {
                    cell.whole += 1;
                }
                // Every observed label waits on its listing's determination, filled or not.
                {
                    let held = self
                        .held
                        .entry(action.listing.clone())
                        .or_default()
                        .entry(at.clone())
                        .or_default();
                    held.observed += 1;
                    held.whole += u64::from(whole);
                }
                let cell = Self::cell_at(&mut self.cells, &mut self.created, &at);
                let Some(cash) = cash else {
                    return;
                };
                cell.priced += 1;
                cell.cash = cell.cash.add(&cash);
                if let Some(exit) = exit {
                    cell.exits += 1;
                    cell.round_trip = cell.round_trip.add(&cash).add(exit);
                }
                if filled.is_positive() {
                    let held = self
                        .held
                        .entry(action.listing.clone())
                        .or_default()
                        .entry(at)
                        .or_default();
                    held.labels += 1;
                    held.cash = held.cash.add(&cash);
                    match action.side {
                        Side::Buy => held.long = held.long.add(&filled),
                        Side::Sell => held.short = held.short.add(&filled),
                    }
                }
            }
            Kind::Settled {
                outcome,
                long,
                short,
                preliminary,
                ..
            } => {
                if *preliminary {
                    return;
                }
                // One unit's award on each side, under the cited terms.
                let unit = |award: &Option<Box<reading::outcome::Award>>| {
                    award.as_ref().map(|award| award.amount.clone())
                };
                let (pay, short_pay) = (unit(long), unit(short));
                let Some(held) = self.held.remove(outcome) else {
                    return;
                };
                self.award(&held, pay.as_ref(), short_pay.as_ref(), false);
                self.applied.insert(
                    label.id,
                    Applied {
                        outcome: outcome.clone(),
                        pay,
                        short_pay,
                        held,
                    },
                );
            }
            Kind::Retracted { label: notice } => {
                let Some(Applied {
                    outcome,
                    pay,
                    short_pay,
                    held,
                }) = self.applied.remove(notice)
                else {
                    return;
                };
                self.award(&held, pay.as_ref(), short_pay.as_ref(), true);
                let open = self.held.entry(outcome).or_default();
                for (at, back) in held {
                    let slot = open.entry(at).or_default();
                    slot.observed += back.observed;
                    slot.whole += back.whole;
                    slot.labels += back.labels;
                    slot.long = slot.long.add(&back.long);
                    slot.short = slot.short.add(&back.short);
                    slot.cash = slot.cash.add(&back.cash);
                }
            }
        }
    }

    /// Credit, or take back, a final award over everything held on a listing.
    /// A side with no stated award stays unsettled in the counts.
    fn award(
        &mut self,
        held: &BTreeMap<Coordinate, Held>,
        pay: Option<&Q>,
        short_pay: Option<&Q>,
        undo: bool,
    ) {
        for (at, h) in held {
            let side = |quantity: &Q, unit: Option<&Q>| match (quantity.is_zero(), unit) {
                (true, _) => Some(Q::zero()),
                (false, Some(unit)) => Some(quantity.mul(unit)),
                (false, None) => None,
            };
            let cell = Self::cell_at(&mut self.cells, &mut self.created, at);
            if let (Some(long), Some(short)) = (side(&h.long, pay), side(&h.short, short_pay)) {
                let realized = h.cash.add(&long).add(&short);
                let quantity = h.long.add(&h.short);
                if undo {
                    cell.settled -= h.labels;
                    cell.settled_quantity = cell.settled_quantity.sub(&quantity);
                    cell.realized = cell.realized.sub(&realized);
                } else {
                    cell.settled += h.labels;
                    cell.settled_quantity = cell.settled_quantity.add(&quantity);
                    cell.realized = cell.realized.add(&realized);
                }
            }
            // The joint cell: this determination's share of labels filled whole, under whether
            // the cell's own side was paid. A side whose award is not stated is not counted.
            let Some(unit) = (if at.buy { pay } else { short_pay }) else {
                continue;
            };
            let Some(observed) = PosMag::from_u64(h.observed) else {
                continue;
            };
            let filled = Q::from_u64(h.whole).over(Sign::Pos, &PosQ::whole(observed));
            let unfilled = Q::one().sub(&filled);
            let paid = unit.is_positive();
            let shares = if paid {
                [filled, Q::zero(), unfilled, Q::zero()]
            } else {
                [Q::zero(), filled, Q::zero(), unfilled]
            };
            for (slot, share) in cell.joint.iter_mut().zip(&shares) {
                *slot = if undo { slot.sub(share) } else { slot.add(share) };
            }
            if undo {
                cell.determinations -= 1;
                cell.paid -= u64::from(paid);
            } else {
                cell.determinations += 1;
                cell.paid += u64::from(paid);
            }
        }
    }
}
