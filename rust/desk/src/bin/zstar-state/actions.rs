//! One observed path supplies all nested quantity thresholds. Private venue
//! evidence is never manufactured by an order-book experiment.
use super::*;
use exact::name::Scoped;
use exact::num::{Cmp, Q};

/// How much of an order filled, decided exactly on the quantities; only a part carries a float,
/// the fraction the model reads.
#[derive(Clone, Copy)]
enum Filled {
    Nothing,
    Part(f32),
    Whole,
}
impl Filled {
    /// `filled` of an order for `quantity`, refused when it lies outside the order.
    fn of(filled: &Q, quantity: &Q) -> Result<Filled, String> {
        if filled.is_zero() {
            return Ok(Filled::Nothing);
        }
        let Q::Of { sign, size } = quantity else {
            return Err("a fill of an order for no quantity".into());
        };
        let ratio = filled.over(*sign, size);
        match (ratio.is_positive(), ratio.compare(&Q::one())) {
            (true, Cmp::Less) => Ok(Filled::Part(value(&ratio)?)),
            (true, Cmp::Equal) => Ok(Filled::Whole),
            (true, Cmp::Greater) | (false, Cmp::Less | Cmp::Equal | Cmp::Greater) => {
                Err("a fill outside its order's quantity".into())
            }
        }
    }
    fn fraction(self) -> f32 {
        match self {
            Filled::Nothing => 0.,
            Filled::Part(fraction) => fraction,
            Filled::Whole => 1.,
        }
    }
}

pub(super) struct Experiment {
    action: Arc<Action>,
    observation: Arc<Observation>,
    /// Whether this order carries its observation's unconditional reads of the quote at each
    /// delay: one counterfactual order of each observation does, since a counterfactual order moves
    /// no market and a read "given" it is the unconditional read.
    carries: bool,
    filled: Option<Filled>,
    reference: BTreeMap<u64, f32>,
    // Only evaluation retains predictions; no autodiff graphs across cuts.
    predictions: BTreeMap<u64, Vec<Estimate>>,
}
impl Experiment {
    fn query(&self, horizon_ns: u64, measure: Measure) -> Query {
        let a = &self.action;
        if matches!(measure, Measure::Bid | Measure::Ask)
            && matches!(a.source, super::super::observed::Source::Counterfactual)
        {
            return Query {
                observation: self.observation.clone(),
                horizon_ns,
                measure,
                action: None,
            };
        }
        let basis = match a.source {
            super::super::observed::Source::Own { .. } => Basis::Venue,
            super::super::observed::Source::Counterfactual if a.mode.immediate() => {
                Basis::Displayed
            }
            super::super::observed::Source::Counterfactual => Basis::TradedThrough,
        };
        Query {
            observation: self.observation.clone(),
            horizon_ns,
            measure,
            action: Some(Intervention {
                side: a.side,
                price: a.limit.clone(),
                quantity: a.quantity.clone(),
                arrival_ns: a.arrival_ns,
                immediate: a.mode.immediate(),
                post_only: a.mode.post_only,
                basis,
                one_in: a.one_in,
            }),
        }
    }
    fn pending(&self, h: u64, measure: Measure, slot: usize) -> Pending {
        Pending {
            query: self.query(h, measure),
            estimate: self.predictions.get(&h).map(|v| v[slot]),
            table: if measure == Measure::Fill {
                self.reference.get(&h).copied()
            } else {
                None
            },
        }
    }
}
impl Run {
    pub(super) fn actions(&mut self, folded: &view::Folded, t: &Transition) -> Result<(), String> {
        let started = std::time::Instant::now();
        let rows = self.panel.step(folded, t)?;
        self.report.panel_ns += started.elapsed().as_nanos();
        self.absorb(folded, t, rows)
    }
    /// The panel's orders and labels of this cut: each order registered with the observation it
    /// reads, each label taken to what it labels.
    pub(super) fn absorb(
        &mut self,
        folded: &view::Folded,
        t: &Transition,
        rows: Vec<Emitted>,
    ) -> Result<(), String> {
        let mut observations = BTreeMap::new();
        for row in rows {
            self.table.observe(&row);
            if let Emitted::Action(action, baseline) = row {
                let key = (
                    action.origin.clone(),
                    action.listing.clone(),
                    action.book_seq,
                );
                // The first order of its observation in this batch carries the observation's
                // unconditional reads: a panel issues all of an observation's orders at once.
                let carries = !observations.contains_key(&key);
                if let std::collections::btree_map::Entry::Vacant(entry) =
                    observations.entry(key.clone())
                {
                    let a = Agreement::of(Scoped::of(&action.listing.0, &action.listing.1));
                    let o = self.observation(folded, t, &action.origin, &a, Some(action.book_seq))?;
                    if baseline.bid.as_ref().map(value).transpose()? != o.bid
                        || baseline.ask.as_ref().map(value).transpose()? != o.ask
                    {
                        return Err("action baseline changed".into());
                    }
                    entry.insert(o);
                }
                let id = action.id();
                let mut case = Experiment {
                    action,
                    observation: observations[&key].clone(),
                    carries,
                    filled: None,
                    reference: BTreeMap::new(),
                    predictions: BTreeMap::new(),
                };
                // The count table's read of this order at issue, before any of its own labels:
                // what a learned read of the same order is scored against.
                let scored = self.report.trained_through.is_some_and(|c| t.cut > c);
                if scored || self.rows.is_some() {
                    for h in case.action.horizons.iter() {
                        if let Some(cell) = self.table.for_action(&case.action, &baseline, *h) {
                            if cell.quantity.is_positive() {
                                let ratio =
                                    proposer::qmath::q_div(&cell.filled_quantity, &cell.quantity)
                                        .map_err(|e| e.to_string())?;
                                case.reference.insert(*h, value(&ratio)?);
                            }
                        }
                    }
                }
                if scored {
                    let mut qs = Vec::new();
                    for h in case.action.horizons.iter() {
                        for m in [
                            Measure::Fill,
                            Measure::Bid,
                            Measure::Ask,
                            Measure::BidGiven { fraction: 0. },
                            Measure::BidGiven { fraction: 1. },
                            Measure::AskGiven { fraction: 0. },
                            Measure::AskGiven { fraction: 1. },
                            Measure::Entry,
                            Measure::Exit,
                        ] {
                            qs.push(case.query(*h, m));
                        }
                    }
                    let predictions = self.trainer()?.predict(&qs)?;
                    for (q, p) in qs.iter().zip(predictions) {
                        let reference = if q.measure == Measure::Fill {
                            case.reference.get(&q.horizon_ns).copied()
                        } else {
                            None
                        };
                        self.spool(q, p, reference, Some(id))?;
                        case.predictions.entry(q.horizon_ns).or_default().push(p);
                    }
                }
                if self.active.insert(id, case).is_some() {
                    return Err("duplicate action identity".into());
                }
                self.report.actions += 1;
                self.report.peak_active = self.report.peak_active.max(self.active.len());
            } else {
                self.apply_label(row)?;
            }
        }
        Ok(())
    }
    pub(super) fn apply_label(&mut self, item: Emitted) -> Result<(), String> {
        let Emitted::Label(row) = item else {
            return Err("expected label".into());
        };
        let h = row.horizon_ns;
        let seq = row.usable;
        if row.observed_through > seq {
            return Err("label observed after use".into());
        }
        if row.change {
            self.report.changes += 1;
            return Ok(());
        }
        match row.kind {
            Kind::Settled { .. } => {
                self.report.public_grade_labels += 1; /* The fixing is scored once at its scope, outside the order loop. */
            }
            Kind::Retracted { .. } => {
                self.report.retracted += 1;
            }
            Kind::Fill { filled, cash, .. } => {
                let case = self
                    .active
                    .get_mut(&row.action)
                    .ok_or("unregistered fill observation")?;
                if row.censored {
                    case.filled = None;
                    self.report.censored_paths += 1;
                    return Ok(());
                }
                if case.action.horizons.binary_search(&h).is_err() {
                    return Err("non-registered delay on scheduled observation".into());
                }
                let debit = case.pending(h, Measure::Entry, 7);
                let p = case.pending(h, Measure::Fill, 0);
                let of_order = Filled::of(&filled, &case.action.quantity)?;
                let fraction = of_order.fraction();
                case.filled = Some(of_order);
                self.reveal(debit, seq, cash.as_ref().map(value).transpose()?)?;
                if self.previous.is_some_and(|c| seq <= c) {
                    return Ok(());
                }
                *self.report.targets.entry(label(&p.query)).or_default() += 1;
                if let Some(rows) = &mut self.rows {
                    let example = Example {
                        usable: seq,
                        target: Target::Fill {
                            query: p.query,
                            filled,
                        },
                    };
                    rows.write(&example, p.table)?;
                } else if self.options.through.is_some_and(|c| seq <= c) {
                    self.queue.push(Example {
                        usable: seq,
                        target: Target::Fill {
                            query: p.query,
                            filled,
                        },
                    });
                    // All sibling actions from this cut share one graph.
                } else if let Some(prediction) = p.estimate {
                    self.report.score(&p.query, prediction, fraction, p.table)?;
                } else {
                    self.report.overlap_with_training += 1;
                }
            }
            Kind::Markout { bid, ask, exit, .. } => {
                let case = self.active.get(&row.action).ok_or("unregistered markout")?;
                let b = case.pending(h, Measure::Bid, 1);
                let a = case.pending(h, Measure::Ask, 2);
                let conditional = case.filled.map(|of_order| {
                    let fraction = of_order.fraction();
                    let slots = match of_order {
                        Filled::Nothing => [3, 5],
                        Filled::Part(_) | Filled::Whole => [4, 6],
                    };
                    let mut given_bid = case.pending(h, Measure::BidGiven { fraction }, slots[0]);
                    let mut given_ask = case.pending(h, Measure::AskGiven { fraction }, slots[1]);
                    // The response at an intermediate realized fraction was not separately
                    // published. It can supervise training but is not a prospective score.
                    if let Filled::Part(_) = of_order {
                        given_bid.estimate = None;
                        given_ask.estimate = None;
                    }
                    [given_bid, given_ask]
                });
                let closure = case.pending(h, Measure::Exit, 8);
                let unconditional = case.carries
                    || matches!(case.action.source, super::super::observed::Source::Own { .. });
                if case.action.horizons.last() == Some(&h) {
                    self.active.remove(&row.action);
                }
                if row.censored {
                    self.report.censored_paths += 1;
                    return Ok(());
                }
                self.reveal(closure, seq, exit.as_ref().map(value).transpose()?)?;
                let bid = bid.as_ref().map(value).transpose()?;
                let ask = ask.as_ref().map(value).transpose()?;
                if unconditional {
                    self.reveal(b, seq, bid)?;
                    self.reveal(a, seq, ask)?;
                }
                // Each side of the quote after the fill is its own label, as observed.
                if let Some([given_bid, given_ask]) = conditional {
                    if given_bid.estimate.is_none()
                        && self
                            .report
                            .trained_through
                            .is_some_and(|c| given_bid.query.observation.cut > c)
                    {
                        self.report.conditional_partial += 1;
                    } else {
                        self.reveal(given_bid, seq, bid)?;
                        self.reveal(given_ask, seq, ask)?;
                    }
                }
            }
        }
        Ok(())
    }
}
