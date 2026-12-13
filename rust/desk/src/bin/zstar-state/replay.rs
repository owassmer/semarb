use super::observed::{latency::Routes, Action, ActionId, Emitted, Fold, Kind, Table};
use super::{
    score::{label, Report},
    Options,
};
use desk::Desk;
use latent::world::{Basis, Intervention};
#[path = "actions.rs"]
mod actions;
use exact::name::Agreement;
use latent::world::{
    device, value, Estimate, Example, History, Measure, Observation, Query, Target, Trainer,
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::{BufWriter, Write},
    sync::Arc,
};
use tape::{
    record::{encode_envelope, Record},
    store::TapeReader,
};
use view::{scoped_key, Event, Key, Transition, View};

// Label arrival and read origin are distinct. The latter fixes all features,
// weights and baselines, even for a determination received days later.
struct Pending {
    query: Query,
    estimate: Option<Estimate>,
    table: Option<f32>,
}
type Market = (String, Key);
struct Run {
    options: Options,
    model: Trainer,
    history: History,
    report: Report,
    queue: Vec<Example>,
    writer: Option<BufWriter<File>>,
    previous: Option<u64>,
    next_book: BTreeMap<(String, Key, u64), [Pending; 2]>,
    next_print: BTreeMap<Market, Pending>,
    fixing: BTreeMap<Key, Pending>,
    listing_read: BTreeMap<Key, Pending>,
    fixed: BTreeSet<Key>,
    panel: Fold,
    table: Table,
    active: BTreeMap<ActionId, actions::Experiment>,
}
fn create(path: &std::path::Path) -> Result<File, String> {
    File::options()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|e| format!("{}: {e}", path.display()))
}
impl Run {
    fn flush(&mut self, through: u64) -> Result<(), String> {
        if !self.queue.is_empty() {
            let stats = self.model.fit(through, &self.queue, self.options.rate)?;
            self.report.parameters = stats.parameters;
            self.report.steps = stats.steps;
            self.report.reader_steps += u64::from(stats.reader_updated);
            self.report.training_examples +=
                u64::try_from(stats.examples).map_err(|_| "batch count")?;
            self.report.training_loss_last = Some(stats.loss);
            self.queue.clear();
        }
        Ok(())
    }
    fn freeze(&mut self, seq: u64, prefix: [u8; 32]) -> Result<(), String> {
        self.flush(seq)?;
        if self.report.training_examples == 0 {
            return Err("no eligible observations by training cut".into());
        }
        let digest = self.model.save(&self.options.checkpoint, seq, prefix)?;
        self.report.checkpoint_sha256 = Some(digest);
        self.report.trained_through = Some(seq);
        self.report.prefix_sha256 = Some(prefix);
        Ok(())
    }
    fn spool(
        &mut self,
        query: &Query,
        p: Estimate,
        table: Option<f32>,
        id: Option<ActionId>,
    ) -> Result<(), String> {
        self.report.predictions += 1;
        if let Some(w) = &mut self.writer {
            let o = &query.observation;
            let lineage: Vec<_> = o
                .sources
                .iter()
                .map(|s| json!([scoped_key(s.version.source.id()), s.version.digest.bytes()]))
                .collect();
            let order=query.action.as_ref().map(|a|json!({"buy":a.side==exact::schema::Side::Buy,"limit":intake::order_wire::format_ratio(&a.price),"quantity":intake::order_wire::format_ratio(&a.quantity),"arrival_ns":a.arrival_ns,"immediate":a.immediate,"post_only":a.post_only,"basis":format!("{:?}",a.basis)}));
            let conditional = if let Measure::ConditionalMid { fraction } = query.measure {
                Some(fraction)
            } else {
                None
            };
            let body = json!({"mean":p.mean,"deviation":p.deviation,"fill":p.fill,"market":query.center(),"table":table,"horizon_ns":query.horizon_ns,"action":order,"action_id":id,"conditional_fraction":conditional});
            // This is a spool, never a receipt. Only a sequencer acknowledgment
            // can turn it into a prospective live read.
            let row = json!({"scope":[o.listing],"kind":label(query),"evidence":o.cut,"book":o.book_seq,"trained_through":self.report.trained_through,"weights_sha256":self.report.checkpoint_sha256,"lineage":lineage,"missing_sources":o.missing_sources,"body":body});
            let data = serde_json::to_vec(&row).map_err(|e| e.to_string())?;
            let len = u64::try_from(data.len()).map_err(|_| "oversized read")?;
            w.write_all(&len.to_le_bytes())
                .and_then(|_| w.write_all(&data))
                .map_err(|e| e.to_string())?;
            self.report.issued_to_file += 1;
        }
        Ok(())
    }
    fn issue(&mut self, query: Query, table: Option<f32>) -> Result<Pending, String> {
        let test = self
            .report
            .trained_through
            .is_some_and(|c| query.observation.cut > c);
        let estimate = if test {
            let p = self.model.predict(std::slice::from_ref(&query))?[0];
            self.spool(&query, p, table, None)?;
            Some(p)
        } else {
            None
        };
        Ok(Pending {
            query,
            estimate,
            table,
        })
    }
    fn reveal(&mut self, p: Pending, usable: u64, y: Option<f32>) -> Result<(), String> {
        let Some(y) = y else {
            self.report.censored += 1;
            return Ok(());
        };
        if p.query.observation.cut >= usable {
            return Err("label at or before evidence".into());
        }
        if self.previous.is_some_and(|c| usable <= c) {
            return Ok(());
        }
        *self.report.targets.entry(label(&p.query)).or_default() += 1;
        if self.options.through.is_some_and(|c| usable <= c) {
            self.queue.push(Example {
                usable,
                target: Target::Scalar {
                    query: p.query,
                    value: y,
                },
            });
            if self.queue.len() >= self.options.batch {
                self.flush(usable)?;
            }
        } else if let Some(prediction) = p.estimate {
            self.report.score(&p.query, prediction, y, p.table)?;
        } else {
            self.report.overlap_with_training += 1;
        }
        Ok(())
    }
    fn interrupt(&mut self, seq: u64) -> Result<(), String> {
        self.report.censored += u64::try_from(2 * self.next_book.len() + self.next_print.len())
            .map_err(|_| "pending count")?;
        self.next_book.clear();
        for item in self.panel.interrupt(seq) {
            self.table.observe(&item);
            self.apply_label(item)?;
        }
        if !self.active.is_empty() {
            return Err("unclosed action paths after gap".into());
        }
        self.next_print.clear();
        self.history.reset(seq);
        // The official fixing can still be independently established by a later
        // authoritative publication. Never bridge a path-dependent price or fill.
        Ok(())
    }
    fn retire(&mut self, t: &Transition) -> Result<(), String> {
        use view::Op;
        for op in &t.ops {
            if let Op::RetireStreamBooks { origin, stream_id } = op {
                let before = self.next_book.len();
                self.next_book
                    .retain(|(o, _, s), _| o != origin || s != stream_id);
                self.report.censored += u64::try_from((before - self.next_book.len()) * 2)
                    .map_err(|_| "retirement count")?;
            }
            if let Op::RetireSubscription {
                origin,
                stream_id,
                listing,
                ..
            } = op
            {
                if self
                    .next_book
                    .remove(&(origin.clone(), scoped_key(listing.id()), *stream_id))
                    .is_some()
                {
                    self.report.censored += 2;
                }
            }
        }
        Ok(())
    }
    fn observation(
        &mut self,
        view: &View,
        t: &Transition,
        origin: &str,
        a: &Agreement,
        seq: Option<u64>,
    ) -> Result<Arc<Observation>, String> {
        let mut o = self
            .history
            .observe(view, &self.model.processor, t.stamp, origin, a, seq)?;
        if let Some(listing) = view.listing(a) {
            // The listing's cited settlement terms, compiled once per term.
            thread_local! {
                static COMPILER: std::cell::RefCell<reading::outcome::Compiler> =
                    std::cell::RefCell::default();
            }
            match COMPILER.with_borrow_mut(|c| c.compile(view, &listing)) {
                Ok(terms) => match &terms.law {
                    reading::outcome::Law::Complement {
                        full,
                        measured: None,
                    } => {
                        o.payout_limit = Some(value(full)?);
                    }
                    reading::outcome::Law::Complement {
                        measured: Some(_), ..
                    }
                    | reading::outcome::Law::Premium { .. }
                    | reading::outcome::Law::Exchange(_) => (),
                },
                Err(reason) => {
                    *self.report.support_errors.entry(reason).or_default() += 1;
                }
            }
        }
        self.report.observations += 1;
        self.report.incomplete_sources += u64::from(o.missing_sources > 0);
        Ok(Arc::new(o))
    }
    fn transition(
        &mut self,
        view: &View,
        t: &Transition,
        origin: Option<&str>,
    ) -> Result<(), String> {
        self.history.advance(view, t)?;
        self.actions(view, t)?;
        let mut books = BTreeMap::new();
        let mut fixes = BTreeMap::new();
        let mut prints = BTreeMap::new();
        self.retire(t)?;
        for e in t.events() {
            if let Event::ListingDeclared { listing, .. } = e {
                let key = scoped_key(listing.id());
                if !self.listing_read.contains_key(&key) && view.payout_fix(listing).is_none() {
                    let origin = origin.ok_or("declaration without publisher")?;
                    let observation = self.observation(view, t, origin, listing, None)?;
                    let pending = self.issue(
                        Query {
                            observation,
                            measure: Measure::Settlement,
                            horizon_ns: 0,
                            action: None,
                        },
                        None,
                    )?;
                    self.listing_read.insert(key, pending);
                }
            }
            if let Event::BookSnapshot {
                origin,
                listing,
                stream_id,
                ..
            }
            | Event::BookUpdates {
                origin,
                listing,
                stream_id,
                ..
            } = e
            {
                books.insert(
                    (origin.clone(), scoped_key(listing.id()), *stream_id),
                    listing,
                );
            }
            if let Event::TradePrint {
                origin,
                listing,
                price,
                ..
            } = e
            {
                let key = (origin.clone(), scoped_key(listing.id()));
                if let Some(p) = self.next_print.remove(&key) {
                    self.reveal(p, t.cut, Some(value(price)?))?;
                }
                prints.insert(key, listing);
            }
            if let Event::Determination { listing, .. } | Event::SettlementFinalized { listing } = e
            {
                fixes.insert(scoped_key(listing.id()), listing);
            }
        }
        for (key, listing) in fixes {
            if let Some(f) = view.payout_fix(listing) {
                if f.disputed && self.fixed.contains(&key) {
                    return Err(format!(
                        "retracted fixing at {}; invalidate dependent run",
                        t.cut
                    ));
                }
                if f.preliminary || f.disputed {
                    continue;
                }
                for p in [self.listing_read.remove(&key), self.fixing.remove(&key)]
                    .into_iter()
                    .flatten()
                {
                    self.reveal(p, t.cut, Some(value(&f.unit.quantity(&f.value))?))?;
                    self.fixed.insert(key.clone());
                }
            }
        }
        for (key, listing) in books {
            let (origin, id, stream) = &key;
            if view
                .book(origin, listing)
                .is_none_or(|b| b.cut != t.cut || b.stream_id != *stream)
                && view
                    .top_quote(origin, listing)
                    .is_none_or(|b| b.cut != t.cut || b.stream_id != *stream)
            {
                self.report.stale_book_updates += 1;
                if self.next_book.remove(&key).is_some() {
                    self.report.censored += 2;
                }
                continue;
            }
            let o = self.observation(view, t, origin, listing, Some(t.cut))?;
            if let Some([bid, ask]) = self.next_book.remove(&key) {
                self.reveal(bid, t.cut, o.bid)?;
                self.reveal(ask, t.cut, o.ask)?;
            }
            let q = |measure| Query {
                observation: o.clone(),
                measure,
                horizon_ns: 0,
                action: None,
            };
            // First touch, not the last pre-settlement touch chosen in hindsight.
            if !self.fixing.contains_key(id) && view.payout_fix(listing).is_none() {
                let p = self.issue(q(Measure::Settlement), None)?;
                self.fixing.insert(id.clone(), p);
            }
            let pending = [
                self.issue(q(Measure::Bid), None)?,
                self.issue(q(Measure::Ask), None)?,
            ];
            self.next_book.insert(key, pending);
        }
        for (key, listing) in prints {
            let seq = view.book(&key.0, listing).map(|b| b.cut);
            let observation = self.observation(view, t, &key.0, listing, seq)?;
            let p = self.issue(
                Query {
                    observation,
                    measure: Measure::Print,
                    horizon_ns: 0,
                    action: None,
                },
                None,
            )?;
            self.next_print.insert(key, p);
        }
        Ok(())
    }
}

pub(super) fn run(options: Options) -> Result<(), String> {
    let device = device(&options.device)?;
    let mut report = Report::default();
    let resume = if options.through.is_some() {
        options.resume.as_ref()
    } else {
        Some(&options.checkpoint)
    };
    let model = if let Some(checkpoint) = resume {
        let (trainer, digest) = Trainer::resume(&options.reader, device, checkpoint)?;
        let c = trainer.lineage().through.ok_or("checkpoint without cut")?;
        if c >= options.end || options.through.is_some_and(|t| t <= c) {
            return Err("checkpoint is not before requested cut".into());
        }
        if options.through.is_none() {
            report.checkpoint_sha256 = Some(digest);
            report.trained_through = Some(c);
            report.prefix_sha256 = Some(trainer.lineage().prefix);
            report.steps = trainer.lineage().steps;
        }
        trainer
    } else {
        Trainer::new(&options.reader, device, options.architecture)?
    };
    let previous = model.lineage().through;
    let mut reader = TapeReader::open(&options.tape).map_err(|e| e.to_string())?;
    let mut desk = Desk::open(&options.tape).map_err(|e| e.to_string())?;
    // Venue terms are themselves recorded publications. Never inject the
    // checkout's current source bundle into the past (it also advances cut 0).
    let writer = options
        .reads
        .as_deref()
        .map(create)
        .transpose()?
        .map(BufWriter::new);
    let blobs = desk.blob_store();
    let panel = Fold::new(options.horizons.clone(), Routes::default())?;
    report.horizons = options.horizons.clone();
    let mut run = Run {
        panel,
        table: Table::default(),
        active: BTreeMap::new(),
        options,
        model,
        history: History::with_blobs(move |digest| {
            blobs.get_verified(digest).map_err(|e| e.to_string())
        }),
        report,
        queue: Vec::new(),
        writer,
        previous,
        next_book: BTreeMap::new(),
        next_print: BTreeMap::new(),
        fixing: BTreeMap::new(),
        listing_read: BTreeMap::new(),
        fixed: BTreeSet::new(),
    };
    let mut prefix = Sha256::new();
    loop {
        let env = reader
            .read_next()
            .map_err(|e| e.to_string())?
            .ok_or("end of recording before requested cut")?;
        let seq = env.seq.0;
        run.report.first_seq.get_or_insert(seq);
        run.report.last_seq = Some(seq);
        if run.report.trained_through.is_none_or(|c| seq <= c) {
            prefix.update(encode_envelope(&env).map_err(|e| e.to_string())?);
        }
        if previous == Some(seq) && prefix.clone().finalize()[..] != run.model.lineage().prefix {
            return Err("checkpoint belongs to another evidence prefix".into());
        }
        let out = desk.step_live(&env).map_err(|e| e.to_string())?;
        if matches!(env.record, Record::Began { .. } | Record::Stopped { .. })
            || out.decode_error.is_some()
        {
            if seq > 0 {
                run.report.gaps += 1;
            }
            run.interrupt(seq)?;
            if out.decode_error.is_some() {
                run.report.decode_errors += 1;
            }
        }
        let origin = if let Record::Frame { origin, .. } = &env.record {
            Some(origin.as_str())
        } else {
            None
        };
        run.panel.routes_mut().observe(&env, &out)?;
        run.transition(desk.view(), &out.transition, origin)?;
        if run.options.through == Some(seq) {
            run.freeze(seq, prefix.clone().finalize().into())?;
        }
        if seq == run.options.end {
            break;
        }
    }
    run.interrupt(run.options.end)?;
    run.report.timing = run.panel.routes_mut().report();
    run.report.action_refusals = run.panel.refusals;
    run.report.censored +=
        u64::try_from(run.fixing.len() + run.listing_read.len()).map_err(|_| "unresolved count")?;
    if let Some(mut writer) = run.writer {
        writer.flush().map_err(|e| e.to_string())?;
    }
    let file = create(&run.options.report)?;
    serde_json::to_writer_pretty(file, &run.report).map_err(|e| e.to_string())?;
    println!(
        "{}",
        serde_json::to_string(&run.report).map_err(|e| e.to_string())?
    );
    Ok(())
}
