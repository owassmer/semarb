//! One observed path supplies all nested quantity thresholds. Private venue
//! evidence is never manufactured by an order-book experiment.
use super::*;
use super::super::joint::AtIssue;
use desk::outcome::forecast::{self, Model, Publication};

pub(super) fn publish(
    writer: &mut Option<BufWriter<File>>,
    report: &mut Report,
    row: &Publication,
) -> Result<(), String> {
    if matches!(row, Publication::Issue(_)) {
        report.predictions += 1;
    }
    if let Some(output) = writer {
        forecast::append(output, row)?;
        report.issued_to_file += 1;
    }
    Ok(())
}
use desk::markout::{Baseline, CensorCause};
use exact::name::Scoped;
use latent::world::{FillObservation, OrderBookSnapshot, OrderContext};

// Each entry is a question the desk can ask at issue. A partial fill's realized
// fraction is not one of these questions.
const QUESTIONS: [Measure; 7] = [
    Measure::Fill,
    Measure::Bid,
    Measure::Ask,
    Measure::BidGiven { fraction: 0. },
    Measure::BidGiven { fraction: 1. },
    Measure::AskGiven { fraction: 0. },
    Measure::AskGiven { fraction: 1. },
];

pub(super) struct Experiment {
    action: Arc<Action>,
    observation: Arc<Observation>,
    /// Whether this order carries its observation's unconditional reads of the quote at each
    /// delay: one counterfactual order of each observation does, since a counterfactual order moves
    /// no market and a read "given" it is the unconditional read.
    carries: bool,
    /// The grid the order's listing is priced on, as of its issue: its reads of a price are cells
    /// of it.
    grid: Option<Arc<super::super::observed::Grid>>,
    filled: Option<Filled>,
    baseline: Arc<Baseline>,
    // An order may have no quoted comparison at all. Only the forecasts made
    // at issue occupy space while the order is open.
    reference: Vec<(u64, Measure, Reference)>,
    // Only evaluation retains predictions; no autodiff graphs across cuts.
    predictions: BTreeMap<u64, Vec<Estimate>>,
    /// Exact order-relative execution coordinates frozen from the book at issue (Pillar 3).
    context: OrderContext,
    /// Last monotonic elapsed ns at which an own-order `change: true` fill fired (Pillar 4 interval).
    last_change_ns: u64,
}
impl Experiment {
    fn query(&self, horizon_ns: u64, measure: Measure) -> Query {
        let a = &self.action;
        if matches!(measure, Measure::Bid | Measure::Ask)
            && matches!(
                a.source,
                super::super::observed::Source::Counterfactual
                    | super::super::observed::Source::CounterfactualJoint { .. }
            )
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
            super::super::observed::Source::Counterfactual
            | super::super::observed::Source::CounterfactualJoint { .. }
                if a.mode.immediate() =>
            {
                Basis::Displayed
            }
            super::super::observed::Source::Counterfactual
            | super::super::observed::Source::CounterfactualJoint { .. } => Basis::TradedThrough,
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
                context: self.context,
            }),
        }
    }
    fn reference(&self, h: u64, measure: Measure) -> Option<Reference> {
        self.reference
            .iter()
            .find(|(delay, m, _)| *delay == h && *m == measure)
            .map(|(_, _, reference)| *reference)
    }
    fn pending(&self, h: u64, measure: Measure) -> Pending {
        // Only a query made at issue can have a prediction. Interior fractions
        // are training observations, never issued conditional forecasts.
        let estimate = self.predictions.get(&h).and_then(|values| {
            QUESTIONS
                .iter()
                .position(|m| *m == measure)
                .map(|slot| values[slot])
        });
        Pending {
            query: self.query(h, measure),
            estimate,
            table: self.reference(h, measure),
            grid: self.grid.clone(),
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
                    let o =
                        self.observation(folded, t, &action.origin, &a, Some(action.book_seq))?;
                    if baseline.bid.as_ref().map(value).transpose()? != o.bid
                        || baseline.ask.as_ref().map(value).transpose()? != o.ask
                    {
                        return Err("action baseline changed".into());
                    }
                    entry.insert(o);
                }
                let id = action.id();
                let a = Agreement::of(Scoped::of(&action.listing.0, &action.listing.1));
                let grid = self.grids.of(&folded.view, &action.origin, &a);
                let (bids, asks, is_full) = if let Some(b) = folded
                    .market
                    .book(&action.origin, &a)
                    .filter(|b| b.cut == action.book_seq)
                {
                    (Some(&b.bids), Some(&b.asks), true)
                } else if let Some(top) = folded
                    .market
                    .top(&action.origin, &a)
                    .filter(|t| t.cut == action.book_seq)
                {
                    (Some(&top.bids), Some(&top.asks), false)
                } else {
                    (None, None, false)
                };
                let order_ctx = OrderContext::from_book(
                    action.side,
                    &action.limit,
                    &action.quantity,
                    &OrderBookSnapshot {
                        bids,
                        asks,
                        is_full,
                        tick_step: self.history.tick_step_f64(&a),
                        recent_flow_rate: self.history.recent_flow_rate(&a),
                    },
                );
                let mut case = Experiment {
                    action,
                    observation: observations[&key].clone(),
                    carries,
                    grid,
                    filled: None,
                    baseline,
                    reference: Vec::new(),
                    predictions: BTreeMap::new(),
                    context: order_ctx,
                    last_change_ns: 0,
                };
                // The count table's read of this order at issue, before any of its own labels:
                // what a learned read of the same order is scored against.
                let scored = self.report.model_invalidated_at.is_none()
                    && self.report.trained_through.is_some_and(|c| t.cut > c);
                if folded.view.payout_fix(&a).is_none() {
                    let model = if scored {
                        let Engine::Direct(trainer) = &self.engine else {
                            return Err("joint forecast during training".into());
                        };
                        Some((trainer.as_ref(), Model {
                            tape: self.tape,
                            trained_through: self.report.trained_through.ok_or("missing training cut")?,
                            weights_sha256: self.report.checkpoint_sha256.ok_or("missing joint model")?,
                            prior_sha256: self.report.prior_sha256,
                            max_maturity_wall_ns: trainer.lineage().max_maturity_wall_ns,
                        }))
                    } else {
                        None
                    };
                    self.joint_orders.register(AtIssue {
                        action: &case.action, observation: &case.observation,
                        baseline: &case.baseline, table: &self.table, model, chain: self.chain,
                        training: self.rows.is_some() || self.options.through.is_some_and(|end| t.cut < end),
                        context: Some(case.context),
                        ex_ante_tte_ns: self.history.ex_ante_tte_ns(&a, t.stamp.wall_ns),
                    }, |row| publish(&mut self.writer, &mut self.report, row))?;
                }
                if scored || self.rows.is_some() {
                    for h in case.action.horizons.iter() {
                        if let Some(cell) = self.table.for_action(&case.action, &case.baseline, *h)
                        {
                            for m in QUESTIONS {
                                // A price change needs that side's quote at issue. A frame
                                // anchored to the opposite side is a different variable.
                                let quoted = match m {
                                    Measure::BidGiven { .. } => {
                                        case.observation.quotes[0].is_some()
                                    }
                                    Measure::AskGiven { .. } => {
                                        case.observation.quotes[1].is_some()
                                    }
                                    Measure::Fill => true,
                                    Measure::Bid
                                    | Measure::Ask
                                    | Measure::Print
                                    | Measure::Entry
                                    | Measure::Exit
                                    | Measure::Settlement => false,
                                };
                                if quoted {
                                    if let Some(r) = self.benchmarks.at(cell, m)? {
                                        case.reference.push((*h, m, r));
                                    }
                                }
                            }
                        }
                    }
                }
                if scored {
                    let mut qs = Vec::new();
                    for h in case.action.horizons.iter() {
                        for m in QUESTIONS {
                            qs.push(case.query(*h, m));
                        }
                    }
                    let predictions = self.trainer()?.predict(&qs)?;
                    if predictions.len() != qs.len() {
                        return Err("prediction count differs from the issued queries".into());
                    }
                    for (q, p) in qs.iter().zip(predictions) {
                        let reference = case.reference(q.horizon_ns, q.measure);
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
            // Pillar 4 bonus: supervise exact fill-time intervals from `change: true` fill events.
            if let Kind::Fill { filled, .. } = &row.kind {
                if filled.is_positive() && self.previous.is_none_or(|c| seq > c) {
                    if let Some(case) = self.active.get_mut(&row.action) {
                        let lo_ns = case.last_change_ns;
                        let hi_ns = match row.elapsed_ns {
                            Some(e) => e.max(lo_ns),
                            None => h.max(lo_ns),
                        };
                        case.last_change_ns = hi_ns;
                        let whole = filled == &case.action.quantity;
                        let q = case.query(hi_ns.max(1), Measure::Fill);
                        let example = Example {
                            usable: seq,
                            target: Target::Fill {
                                query: q,
                                outcome: FillObservation::Interval {
                                    lo_ns,
                                    hi_ns,
                                    whole,
                                },
                            },
                        };
                        if let Some(rows) = &mut self.rows {
                            rows.write(&example, None)?;
                        } else if self.options.through.is_some_and(|c| seq <= c) {
                            self.queue.push(example);
                        }
                    }
                }
            }
            return Ok(());
        }
        let examples = self.joint_orders.observe(&row, |item| publish(&mut self.writer, &mut self.report, item))?;
        if self.previous.is_none_or(|from| seq > from) {
            for (example, table_ref) in examples {
                let Kind::Settled { outcome, .. } = &row.kind else {
                    return Err("joint example without an award".into());
                };
                self.award(
                    std::slice::from_ref(outcome),
                    Series::Target("joint fill and payment".to_owned()),
                    example,
                    table_ref,
                    None,
                )?;
            }
        }
        let censor_cause = row.censor_cause;
        let elapsed_ns = row.elapsed_ns;
        let censored = row.censored;
        let action_id = row.action;
        match row.kind {
            Kind::Settled { .. } => {
                self.report.public_grade_labels += 1; /* The fixing is scored once at its scope, outside the order loop. */
            }
            Kind::Retracted { .. } => {
                self.report.retracted += 1;
            }
            Kind::Fill { filled, .. } => {
                let case = self
                    .active
                    .get_mut(&action_id)
                    .ok_or("unregistered fill observation")?;
                if censored {
                    self.report.censored_paths += 1;
                    // Pillar 4 exact right-censoring & terminal world-state handling:
                    // - UnobservedPrints: excluded (genuinely unobserved, never faked as zero fill).
                    // - Already completely filled before gap: uncensored Whole!
                    // - MarketEnded with filled == 0 (covered): uncensored Empty!
                    // - ExogenousGap at t_c > 0 with filled == 0: exact RightCensoredEmpty (-log S_any(t_c)).
                    // - ExogenousGap at t_c > 0 with 0 < filled < qty: exact RightCensoredPartial.
                    if censor_cause == CensorCause::UnobservedPrints
                        || seq <= case.observation.cut
                    {
                        case.filled = None;
                        return Ok(());
                    }
                    let resting = !case.action.mode.immediate();
                    let outcome = if resting && filled == case.action.quantity {
                        let of_order = Filled::of(&filled, &case.action.quantity)?;
                        case.filled = Some(of_order);
                        Some(FillObservation::Observed { filled })
                    } else if censor_cause == CensorCause::MarketEnded && filled.is_zero() {
                        case.filled = Some(Filled::Nothing);
                        Some(FillObservation::Observed { filled })
                    } else if resting && censor_cause == CensorCause::ExogenousGap {
                        case.filled = None;
                        match elapsed_ns {
                            Some(t_c) if t_c > 0 => {
                                if filled.is_zero() {
                                    Some(FillObservation::RightCensoredEmpty { elapsed_ns: t_c })
                                } else if filled.is_positive() {
                                    Some(FillObservation::RightCensoredPartial {
                                        elapsed_ns: t_c,
                                        filled,
                                    })
                                } else {
                                    None
                                }
                            }
                            Some(_) | None => None,
                        }
                    } else {
                        case.filled = None;
                        None
                    };
                    if let Some(outcome) = outcome {
                        if self.previous.is_none_or(|c| seq > c) {
                            let p = case.pending(h, Measure::Fill);
                            if let Some(rows) = &mut self.rows {
                                let example = Example {
                                    usable: seq,
                                    target: Target::Fill {
                                        query: p.query,
                                        outcome,
                                    },
                                };
                                rows.write(&example, None)?;
                            } else if self.options.through.is_some_and(|c| seq <= c) {
                                self.queue.push(Example {
                                    usable: seq,
                                    target: Target::Fill {
                                        query: p.query,
                                        outcome,
                                    },
                                });
                            }
                        }
                    }
                    return Ok(());
                }
                if case.action.horizons.binary_search(&h).is_err() {
                    return Err("non-registered delay on scheduled observation".into());
                }
                let p = case.pending(h, Measure::Fill);
                let of_order = Filled::of(&filled, &case.action.quantity)?;
                case.filled = Some(of_order);
                if self.previous.is_some_and(|c| seq <= c) {
                    return Ok(());
                }
                *self.report.targets.entry(label(&p.query)).or_default() += 1;
                if let Some(rows) = &mut self.rows {
                    let example = Example {
                        usable: seq,
                        target: Target::Fill {
                            query: p.query,
                            outcome: FillObservation::Observed { filled },
                        },
                    };
                    rows.write(&example, p.table)?;
                } else if self.options.through.is_some_and(|c| seq <= c) {
                    self.queue.push(Example {
                        usable: seq,
                        target: Target::Fill {
                            query: p.query,
                            outcome: FillObservation::Observed { filled },
                        },
                    });
                    // All sibling actions from this cut share one graph.
                } else if let Some(prediction) = p.estimate {
                    self.report
                        .score(&p.query, prediction, Outcome::Fill(of_order), p.table)?;
                } else {
                    self.report.overlap_with_training += 1;
                }
            }
            Kind::Markout { bid, ask, .. } => {
                let case = self.active.get(&row.action).ok_or("unregistered markout")?;
                let b = case.pending(h, Measure::Bid);
                let a = case.pending(h, Measure::Ask);
                let conditional = case.filled.map(|of_order| {
                    let fraction = of_order.fraction();
                    [
                        case.pending(h, Measure::BidGiven { fraction }),
                        case.pending(h, Measure::AskGiven { fraction }),
                    ]
                });
                let unconditional = case.carries
                    || matches!(
                        case.action.source,
                        super::super::observed::Source::Own { .. }
                    );
                // Table::observe has already registered this delay. Only its stable
                // identity is read here. The forecasts were frozen before the fill.
                let history = match case.filled {
                    Some(Filled::Nothing | Filled::Whole) if !row.censored => Some(
                        self.table
                            .for_action(&case.action, &case.baseline, h)
                            .ok_or("an observed mark without its count cell")?
                            .first,
                    ),
                    None | Some(Filled::Nothing | Filled::Whole | Filled::Part { .. }) => None,
                };
                if case.action.horizons.last() == Some(&h) {
                    self.active.remove(&row.action);
                }
                if row.censored {
                    self.report.censored_paths += 1;
                    return Ok(());
                }
                if unconditional {
                    self.reveal(b, seq, bid.as_ref())?;
                    self.reveal(a, seq, ask.as_ref())?;
                }
                // Each side of the quote after the fill is its own label, as observed.
                if let Some([given_bid, given_ask]) = conditional {
                    self.reveal_mark(given_bid, seq, bid.as_ref(), history)?;
                    self.reveal_mark(given_ask, seq, ask.as_ref(), history)?;
                }
            }
        }
        Ok(())
    }
}
