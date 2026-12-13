//! Reprice a committed policy at the next observable decision. The
//! journal retains the verified opening, never a bearer wire or a cash
//! credit. Each successor gets its own identity and its own custody check.
use super::*;
use crate::economic::release::continuation::{Route, Signal};
use crate::settlement::response::Transition;
use exact::schema::BookExtent;
use intake::admission::cancel::Target;
use intake::forecast::number;
use std::collections::BTreeMap;
use view::ReserveKey;

pub(crate) struct Standing {
    decision: DecisionKey,
    arm: PublicArm,
    treatment: [u8; 32],
    prefix: String,
    certificate: Certificate,
    orders: Vec<SelectedOrder>,
    instructions: Vec<String>,
    routes: Vec<Route>,
    proof: Arc<support::Identified>,
    funding: Vec<Vec<Value>>,
    gap: Q,
}

pub(in crate::economic::policy) struct Price {
    pub lower: Q,
    pub upper: Q,
    pub elapsed: Q,
    pub gap: Q,
}

#[derive(Default)]
pub(crate) struct Book {
    policies: BTreeMap<u64, Arc<Standing>>,
    // A recorded decision alone is not a sent request. Only the matching
    // WAL can advance the physical command history.
    requests: BTreeMap<u64, Vec<Request>>,
}

struct Request {
    submitted: ReserveKey,
    decision: u64,
    original: usize,
}

impl Book {
    pub(crate) fn record(
        &mut self,
        standing: &Option<Arc<Standing>>,
        key: &DecisionKey,
        m: &Manifest,
        commands: &[ImmediateCommand],
    ) {
        if let Some(policy) = standing {
            self.policies.insert(key.seq, Arc::clone(policy));
        }
        for (i, command) in commands.iter().enumerate() {
            if let ImmediateCommand::Cancel(c) = command {
                let leg = &m.legs[i];
                self.requests
                    .entry(c.predecessor.decision.seq)
                    .or_default()
                    .push(Request {
                        decision: key.seq,
                        original: c.predecessor.leg,
                        submitted: (
                            leg.origin.clone(),
                            leg.account.clone(),
                            format!("{}-{i}", m.prefix),
                        ),
                    });
            }
        }
    }

    fn sent(&self, view: &View, policy: u64) -> Vec<usize> {
        let cut = view.cut_u64();
        let mut sent = Vec::new();
        for request in self.requests.get(&policy).into_iter().flatten() {
            if request.decision < cut {
                if let Some(seq) = view.submission_cut(&request.submitted) {
                    if seq < cut {
                        sent.push((seq, request.original));
                    }
                }
            }
        }
        sent.sort_unstable();
        sent.into_iter().map(|(_, i)| i).collect()
    }
}

impl Activation {
    pub(crate) fn standing(
        &self,
        key: &DecisionKey,
        source: &release::Valuation,
        orders: &[SelectedOrder],
    ) -> Result<Option<Arc<Standing>>, String> {
        let Some(selection) = &self.continuation else {
            return Ok(None);
        };
        let routes = selection.routes(self.identified.transport.horizon)?;
        if routes.iter().all(|r| r.commands.is_empty()) {
            return Ok(None);
        }
        let instructions = source
            .program(self.program)?
            .instructions
            .iter()
            .map(|i| i.receipt().to_string())
            .collect::<Vec<_>>();
        if instructions.len() != orders.len() {
            return Err("unbound continuation opening".into());
        }
        Ok(Some(Arc::new(Standing {
            decision: key.clone(),
            arm: self.arm.recorded(key)?,
            treatment: self.treatment,
            prefix: self.manifest.prefix.clone(),
            certificate: self.certificate.clone(),
            orders: orders.to_vec(),
            instructions,
            routes,
            proof: Arc::clone(&self.identified),
            funding: self.funding_passages.clone(),
            gap: source.policy.maximum_gap.clone(),
        })))
    }

    pub(crate) fn successor(&self) -> bool {
        self.commands
            .iter()
            .any(|c| matches!(c, ImmediateCommand::Cancel(_)))
    }
}

struct Observed<'a> {
    wal: u64,
    key: ReserveKey,
    state: &'a view::OrderRecord,
    fills: Vec<&'a view::FillRecord>,
    canceled: bool,
}

impl<'a> Observed<'a> {
    fn read(
        view: &'a View,
        feedback: &Feedback,
        policy: &Standing,
        leg: usize,
    ) -> Result<Self, String> {
        let expected = &policy.orders[leg];
        let key = (
            expected.origin.clone(),
            expected.account.clone(),
            format!("{}-{leg}", policy.prefix),
        );
        let (wal, entry) = view
            .entry_intent(&key)
            .ok_or("opening instruction has no WAL")?;
        let (decision, ordinal) = feedback.predecessor(&key, view.cut_u64())?;
        if decision != policy.decision || ordinal != leg || wal >= view.cut_u64() {
            return Err("different economic predecessor".into());
        }
        let ledger = view
            .account(&key.0, &key.1, &entry.asset)
            .ok_or("missing predecessor ledger")?;
        let mut linked = ledger
            .orders
            .values()
            .filter(|o| o.client_order_id == key.2);
        let state = linked.next().ok_or("missing order acknowledgement")?;
        if linked.next().is_some()
            || state.listing != expected.listing
            || state.side != expected.side
            || state.limit != expected.limit_price
            || state.qty != expected.quantity
            || Some(state.intent) != entry.order_intent
            || entry.original_debit != expected.worst_debit
        {
            return Err("changed original commitment".into());
        }
        let mut fills = ledger
            .fills
            .values()
            .filter(|f| f.order_id == state.order_id)
            .collect::<Vec<_>>();
        fills.sort_by_key(|f| f.cut);
        let executed = sum_postings(&fills.iter().map(|f| f.qty.clone()).collect::<Vec<_>>());
        if state
            .filled
            .as_ref()
            .is_some_and(|q| q.compare(&executed) == Cmp::Greater)
            || state
                .stated_filled_lower_bound
                .as_ref()
                .is_some_and(|(q, _)| q.compare(&executed) == Cmp::Greater)
            || executed.compare(&state.qty) == Cmp::Greater
        {
            return Err("reported execution count lacks matching fills".into());
        }
        Ok(Self {
            wal,
            key,
            state,
            fills,
            canceled: ledger.order_cancellations.contains_key(&state.order_id),
        })
    }

    fn depth(&self, view: &View, buy: bool, price: &str, quantity: &str) -> Result<bool, String> {
        let Some(book) = view.book(&self.key.0, &self.state.listing) else {
            return Ok(false);
        };
        if book.cut <= self.wal || book.cut >= view.cut_u64() {
            return Ok(false);
        }
        let side = if buy { &book.bids } else { &book.asks };
        let price = number(price)?;
        let qty = number(quantity)?;
        Ok(match side.iter().find(|l| l.price == price) {
            Some(level) => level.qty == qty,
            None => book.extent == BookExtent::Full && qty.is_zero(),
        })
    }

    fn compatible(&self, signal: &Signal) -> Result<bool, String> {
        match &signal.event {
            Transition::Execution { index } => {
                let (q, price, _) = signal
                    .fill
                    .as_ref()
                    .ok_or("missing execution observation")?;
                let Some(fill) = self.fills.get(*index) else {
                    return Ok(false);
                };
                // Unobserved fee roles cannot distinguish policies. Keep
                // every compatible role and require a common instruction.
                Ok(fill.qty == number(q)? && fill.price == number(price)?)
            }
            Transition::Acknowledged => Ok(true),
            Transition::CancelAcknowledged | Transition::Canceled => Ok(self.canceled),
            Transition::FinalCount { quantity } => {
                Ok(self.state.terminal && self.state.filled.as_ref() == Some(&number(quantity)?))
            }
            Transition::Expired | Transition::Rejected => Ok(false),
            Transition::Submit | Transition::CancelRequested | Transition::Depth { .. } => {
                Err("invalid private observation".into())
            }
        }
    }
}

impl Standing {
    fn ordinal(&self, id: &str) -> Result<usize, String> {
        self.instructions
            .iter()
            .position(|s| s == id)
            .ok_or_else(|| "successor needs a new native instruction".into())
    }

    fn compatible(
        &self,
        view: &View,
        legs: &[Observed<'_>],
        route: &Route,
        sent: &[usize],
    ) -> Result<bool, String> {
        let mut prior = Vec::new();
        for (_, commands) in &route.prior {
            for (wire, event) in commands {
                if *event != Transition::CancelRequested {
                    return Ok(false);
                }
                prior.push(self.ordinal(wire)?);
            }
        }
        if prior != sent {
            return Ok(false);
        }
        let mut counts = vec![0; legs.len()];
        for (_, signals) in &route.signals {
            for signal in signals {
                if let Transition::Depth {
                    buy,
                    price,
                    quantity,
                } = &signal.event
                {
                    let mut seen = false;
                    for row in legs {
                        let subject =
                            json!([row.key.0, scoped_key(row.state.listing.id())]).to_string();
                        if subject == signal.subject && row.depth(view, *buy, price, quantity)? {
                            seen = true;
                        }
                    }
                    if !seen {
                        return Ok(false);
                    }
                } else {
                    let leg = self.ordinal(&signal.subject)?;
                    if !legs[leg].compatible(signal)? {
                        return Ok(false);
                    }
                    if matches!(signal.event, Transition::Execution { .. }) {
                        counts[leg] += 1;
                    }
                }
            }
        }
        Ok(counts.iter().zip(legs).all(|(n, l)| *n == l.fills.len()))
    }

    fn current<'a>(
        &'a self,
        view: &View,
        feedback: &Feedback,
        elapsed: u64,
        legs: &[Observed<'_>],
    ) -> Result<Vec<&'a Route>, String> {
        let sent = feedback.policies.sent(view, self.decision.seq);
        let mut matches: Vec<&Route> = Vec::new();
        for route in &self.routes {
            if route.at.0 <= elapsed
                && elapsed < route.before
                && self.compatible(view, legs, route, &sent)?
            {
                if matches
                    .first()
                    .is_some_and(|r| r.commands != route.commands)
                {
                    return Err("unidentified command under indistinguishable replies".into());
                }
                matches.push(route);
            }
        }
        Ok(matches)
    }

    fn sources(&self, indices: &[usize]) -> Result<admission::Sources, String> {
        let mut sources = self.certificate.sources.clone();
        for issue in &mut sources.issues {
            let mut tickets = Vec::new();
            for (leg, &i) in indices.iter().enumerate() {
                if let Some(original) = issue.tickets.iter().find(|ticket| ticket.leg == i) {
                    let mut t = original.clone();
                    t.leg = leg;
                    t.condition = "cancel".into();
                    tickets.push(t);
                }
            }
            issue.tickets = tickets;
        }
        sources.issues.retain(|issue| !issue.tickets.is_empty());
        if sources.law()?.seq != self.certificate.sources.law()?.seq
            || sources.law()?.tickets.len() != indices.len()
        {
            return Err("missing original command citation".into());
        }
        Ok(sources)
    }

    fn activation(
        &self,
        view: &View,
        input: &Arc<EconomicInput>,
        feedback: &Feedback,
        epoch: Epoch,
    ) -> Result<Option<(Activation, Vec<SelectedOrder>)>, String> {
        let cut = view.cut_u64();
        if self.decision.seq >= cut
            || self.certificate.run_seq != epoch.run_seq
            || self.certificate.run_id != epoch.run_id
            || self.certificate.word_seq != epoch.word_seq
        {
            return Ok(None);
        }
        let stamp = view.last_stamp().ok_or("no physical successor clock")?;
        let transfer = &self.proof.transport;
        let elapsed = stamp
            .monotonic_ns
            .checked_sub(transfer.start)
            .ok_or("noncausal successor clock")?;
        if elapsed >= transfer.horizon
            || !self
                .routes
                .iter()
                .any(|r| r.at.0 <= elapsed && elapsed < r.before && !r.commands.is_empty())
        {
            return Ok(None);
        }
        let legs = (0..self.orders.len())
            .map(|i| Observed::read(view, feedback, self, i))
            .collect::<Result<Vec<_>, _>>()?;
        let matches = self.current(view, feedback, elapsed, &legs)?;
        let Some(&route) = matches.first() else {
            return Err("observed path needs a new response law".into());
        };
        if route.commands.is_empty() {
            return Ok(None);
        }
        let mut indices = Vec::new();
        for (wire, event) in &route.commands {
            if *event != Transition::CancelRequested {
                return Err("new exposure requires a current whole-action authorization".into());
            }
            indices.push(self.ordinal(wire)?);
        }
        let sources = self.sources(&indices)?;
        let prefix = sources.prefix(Some(epoch.run_seq), Some(epoch.word_seq), cut)?;
        let wall_end = sources
            .issues
            .iter()
            .map(|i| i.before_ns)
            .min()
            .ok_or("unregistered successor")?;
        let now = stamp
            .wall_ns
            .checked_add(
                view.clock_uncertainty_ns()
                    .ok_or("missing clock uncertainty")?,
            )
            .ok_or("wall clock overflow")?;
        let lifetime = wall_end
            .checked_sub(now)
            .filter(|&t| t > 0)
            .ok_or("successor registration elapsed")?;
        let deadline = stamp
            .monotonic_ns
            .checked_add(lifetime.min(route.before - elapsed))
            .ok_or("successor lease overflow")?;
        let price = Price::at(&matches, transfer.horizon - elapsed, &self.gap)?;
        let mut manifest = Manifest {
            schema: 1,
            prefix,
            deadline_monotonic_ns: deadline,
            legs: Vec::new(),
        };
        let mut certificate = Certificate {
            schema: 2,
            run_seq: epoch.run_seq,
            run_id: epoch.run_id,
            word_seq: epoch.word_seq,
            sources,
            lower: self.certificate.lower.clone(),
            relative_lower: qs(&price.lower),
            wires: Vec::new(),
            books: Vec::new(),
            term_ids: Vec::new(),
            valid_before_wall_ns: wall_end,
        };
        let mut commands = Vec::new();
        let mut funding_passages = Vec::new();
        let mut orders = Vec::new();
        let mut retained = Vec::new();
        for (j, &i) in indices.iter().enumerate() {
            let key = &legs[i].key;
            let prior = Predecessor::at(feedback, &self.decision, i, cut)?;
            let target = Target::at(view, key, prior.0)?;
            let wire = target.encode(view, &format!("{}-{j}", manifest.prefix), deadline)?;
            let mut order = self.orders[i].clone();
            order.id = format!("cancel/{}/{}", self.decision.seq, i);
            order.worst_debit = Q::zero();
            order.gross_fee = Q::zero();
            order.rebate = Q::zero();
            order.fee_and_slippage_bound = Q::zero();
            order.route_uses.clear();
            manifest.legs.push(Leg {
                id: order.id.clone(),
                origin: key.0.clone(),
                account: key.1.clone(),
                wire_sha256: sha256_bytes(&serde_json::to_vec(&wire).map_err(|e| e.to_string())?),
            });
            retained.push(json!({"leg":i,"prior_debit":qs(&target.reserve.worst_debit),
                "prior_loss":qs(&target.reserve.worst_loss),"after_removal":qs(&target.post_cancel_encumbrance),
                "credited_now":"0"}));
            orders.push(order);
            certificate.wires.push(wire);
            certificate.books.push(self.certificate.books[i]);
            certificate
                .term_ids
                .push(self.certificate.term_ids[i].clone());
            funding_passages.push(self.funding[i].clone());
            commands.push(ImmediateCommand::Cancel(Box::new(target.command)));
        }
        admission::check_choice(view, &manifest, &json!(certificate))?;
        let prefix = json!({"original":self.decision,"elapsed_ns":elapsed,
            "states":matches.iter().map(|r|r.state).collect::<Vec<_>>(),"retained":retained,
            "scope":"change from leaving the original commitment in place under the registered response laws"});
        Ok(Some((
            Activation {
                input: Arc::clone(input),
                arm: self.arm.clone(),
                treatment: self.treatment,
                program: self.certificate.sources.program,
                manifest,
                certificate,
                commands,
                identified: Arc::clone(&self.proof),
                continuation: None,
                recourse: Some(price),
                prefix,
                funding_passages,
            },
            orders,
        )))
    }
}

impl Price {
    fn at(routes: &[&Route], ns: u64, gap: &Q) -> Result<Self, String> {
        let elapsed = proposer::q_ratio_u64(ns, 1_000_000_000).map_err(|e| e.to_string())?;
        let mut bounds: Option<(Q, Q)> = None;
        for route in routes {
            let change = route
                .change
                .as_ref()
                .ok_or("no reaching law for this history")?;
            let a = &change.lower_nats;
            let b = &change.upper_nats;
            bounds = Some(match bounds {
                Some((lo, hi)) => (lo.min(a), hi.min(b)),
                None => (a.clone(), b.clone()),
            });
        }
        let (lo, hi) = bounds.ok_or("no compatible continuation")?;
        if !lo.is_positive() {
            return Err("keeping the existing commitment can match this command".into());
        }
        let rate = |x: &Q| proposer::qmath::q_div(x, &elapsed).map_err(|e| e.to_string());
        Ok(Self {
            lower: rate(&lo)?,
            upper: rate(&hi)?,
            elapsed,
            gap: gap.clone(),
        })
    }
}

pub(super) fn consider(
    view: &View,
    input: &Arc<EconomicInput>,
    e: &Evidence<'_>,
    search: &mut choice::Search,
    report: &mut Vec<Value>,
) {
    let Some(epoch) = e.epoch else { return };
    let Some(asset) = &input.authorized_loss_asset else {
        return;
    };
    let unit = scoped_key(asset.id());
    for (&seq, policy) in e.feedback.policies.policies.range(..input.cut) {
        let choice=policy.activation(view,input,e.feedback,epoch).and_then(|action|{
            let Some((a,orders))=action else {return Ok(None)};
            let mut decision=scoped_decision(input,false,Some(&unit));
            if !decision.admission_reasons.is_empty() {
                return Err(decision.admission_reasons.join(", "));
            }
            decision.input_identity=json!({"economic_source":crate::persistence::input_identity_digest(&input.identity)?,
                "physical_cut":input.cut,"original":policy.decision,"sources":a.certificate.sources});
            let receipt=a.receipt();
            decision.selected=orders;
            decision.activation=Some(Arc::new(a));
            decision.admitted=true;
            decision.partial_fill_floor=Some(Q::zero());
            search.consider(decision,&unit)?;
            Ok(Some(receipt))
        });
        match choice {
            Ok(Some(row)) => report.push(json!({"predecessor":seq,"continuation":row})),
            Ok(None) => {}
            Err(reason) => report.push(json!({"predecessor":seq,"refused":reason})),
        }
    }
}

pub(crate) fn verify(
    view: &View,
    feedback: &Feedback,
    decision: &EconomicDecision,
    active: &Activation,
    key: &DecisionKey,
) -> Result<(), String> {
    let Some(ImmediateCommand::Cancel(command)) = active.commands.first() else {
        return Err("missing cancellation command".into());
    };
    let prior = &command.predecessor.decision;
    let policy = feedback
        .policies
        .policies
        .get(&prior.seq)
        .ok_or("missing verified predecessor")?;
    let c = &active.certificate;
    let epoch = Epoch {
        run_id: c.run_id,
        run_seq: c.run_seq,
        word_seq: c.word_seq,
    };
    let (expected, orders) = policy
        .activation(view, &active.input, feedback, epoch)?
        .ok_or("no current selected successor")?;
    if prior != &policy.decision
        || key.tape != prior.tape
        || key.cut != view.cut_u64()
        || c != &expected.certificate
        || active.manifest != expected.manifest
        || active.commands != expected.commands
        || active.receipt() != expected.receipt()
        || decision.selected != orders
        || !decision.resource_used.is_empty()
        || !decision.funding.is_empty()
    {
        return Err("successor differs from the verified policy".into());
    }
    Ok(())
}
