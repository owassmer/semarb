//! Incremental pricing on immutable decision cuts. Only the decision worker
//! touches this state. Intake records source revisions without acquiring it.
use super::{
    delta::{Block, Publisher, SegmentId},
    drivers::{Market, Surfaces},
    plans::{Changes, Plan, Revision, Snapshot},
    region_resolution_bounds, regions, Calibrated, CredalLaw, Fixings, Forecast, Head, Joint, Key,
    LoweredJointRelation, Program, Refusal, Scoped, Series, PUBLISHER,
};
use crate::outcome::upstream::conditional::{deadline, Template};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{Arc, Mutex},
};
use view::{scoped_key, Stamp};

mod links;
type Name = (String, Key);
type Pair = (String, String);
type Updates = BTreeMap<SegmentId, Option<Block>>;

#[derive(Clone)]
pub(super) struct Signals<T = Series> {
    revision: u64,
    latest: BTreeMap<T, u64>,
    order: BTreeMap<u64, T>,
}

impl<T> Default for Signals<T> {
    fn default() -> Self {
        Self {
            revision: 0,
            latest: BTreeMap::new(),
            order: BTreeMap::new(),
        }
    }
}

impl<T: Clone + Ord> Signals<T> {
    pub fn record(&mut self, series: &T) {
        self.revision += 1;
        if let Some(old) = self.latest.insert(series.clone(), self.revision) {
            self.order.remove(&old);
        }
        self.order.insert(self.revision, series.clone());
    }
}

pub(super) struct Cut<'a> {
    pub lowered: &'a LoweredJointRelation,
    pub scoped: &'a Scoped,
    pub issued: Stamp,
    pub view: &'a dyn super::Source,
    pub changes: Option<&'a Changes<'a>>,
}

#[derive(Clone, Default)]
pub(super) struct Engine(Arc<Mutex<State>>);

#[derive(Default)]
struct State {
    visited: usize,
    evaluated: usize,
    previous: Option<Revision>,
    wall_ms: Option<i64>,
    signals: u64,
    discontinuity: u64,
    aliases: BTreeMap<Vec<u8>, BTreeSet<Series>>,
    alias_revision: u64,
    lead_revision: u64,
    prices: BTreeMap<Name, Price>,
    streams: BTreeMap<Series, Stream>,
    books: BTreeMap<Name, BTreeSet<Series>>,
    pairs: BTreeMap<Pair, BTreeSet<Series>>,
    timers: BTreeSet<(i64, Name)>,
    surfaces: Arc<Surfaces>,
    links: links::Links,
    publisher: Publisher,
    kinds: BTreeMap<String, usize>,
    scheduled: BTreeSet<Series>,
    expirations: BTreeSet<(u64, Series)>,
    offset: Option<i128>,
}

#[derive(Default)]
struct Stream {
    members: BTreeSet<Name>,
    books: BTreeSet<Name>,
    pair: Option<Pair>,
    joint: Joint,
    programs: BTreeMap<Program, BTreeSet<Name>>,
    changed: BTreeSet<Program>,
    templates: Vec<Template>,
    expires: Option<u64>,
    refusals: BTreeMap<String, u64>,
}

struct Price {
    plan: Arc<Plan>,
    series: Series,
    calibrated: Option<Calibrated>,
    next: Option<i64>,
}

fn unlink<K: Ord, V: Ord>(map: &mut BTreeMap<K, BTreeSet<V>>, key: &K, value: &V) {
    if let Some(set) = map.get_mut(key) {
        set.remove(value);
        if set.is_empty() {
            map.remove(key);
        }
    }
}

fn block<'a>(prior: &'a Publisher, updates: &'a Updates, id: &SegmentId) -> Option<&'a Block> {
    match updates.get(id) {
        Some(next) => next.as_ref(),
        None => prior.block(id),
    }
}

fn laws<'a>(prior: &'a Publisher, updates: &'a Updates, id: &SegmentId) -> &'a [CredalLaw] {
    match updates.get(id) {
        Some(Some(next)) => &next.laws,
        Some(None) => &[],
        None => prior.laws(id),
    }
}

impl Engine {
    pub fn issue(
        &self,
        head: &Head,
        cut: Cut<'_>,
        live_series: &[Series],
        kinds: &mut BTreeMap<String, u64>,
    ) -> Result<Forecast, String> {
        let mut state = self.0.lock().map_err(|_| "forecast graph interrupted")?;
        let at_ms =
            i64::try_from(cut.issued.wall_ns / 1_000_000).map_err(|_| "decision clock overflow")?;
        // Taking the parent before mutation makes an interrupted transaction
        // force reconstruction on the next issue, including its plan index.
        let previous = state.previous.take();
        let reset_follows = !matches!((cut.changes, previous), (Some(change), Some(old)) if change.follows(old));
        let reset_wall = state.wall_ms.is_some_and(|last| at_ms < last);
        let reset_signals = head.signals.revision < state.signals;
        let reset_alias = head.public.aliases.revision < state.alias_revision;
        let reset_lead = head.public.leads.revision < state.lead_revision;
        let reset = reset_follows || reset_wall || reset_signals || reset_alias || reset_lead;
        let previous_prices = state.prices.len();
        if reset {
            if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
                eprintln!(
                    "forecast_reset {}",
                    serde_json::json!({
                        "cut": cut.scoped.cut,
                        "follows": reset_follows,
                        "wall": reset_wall,
                        "signals": reset_signals,
                        "alias": reset_alias,
                        "lead": reset_lead,
                        "prev_menu": previous.map(|r| (r.cut, r.menu)),
                        "cur_menu": cut.changes.map(|c| (c.current.cut, c.current.menu, c.parent_cut)),
                        "prev_sem": previous.map(|r| r.semantics),
                        "cur_sem": cut.changes.map(|c| (c.current.semantics, c.parent_semantics)),
                    })
                );
            }
            state.publisher.reset();
            let publisher = std::mem::take(&mut state.publisher);
            *state = State {
                publisher,
                ..State::default()
            };
        }
        let t_plans = std::time::Instant::now();
        let snapshot = head.plans.resolve(
            cut.lowered,
            cut.scoped,
            cut.changes,
            reset,
        )?;
        let plans_s = t_plans.elapsed().as_secs_f64();
        let forecast = state.update(head, &cut, snapshot, live_series, at_ms, reset, kinds, plans_s)?;
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            let unchanged = state.prices.len() - state.evaluated;
            eprintln!("forecast_marginals {}", serde_json::json!({
                "cut": cut.scoped.cut, "reset": reset, "visited": state.visited,
                "invalidated": previous_prices - unchanged, "recomputed": state.evaluated,
                "unchanged": unchanged,
            }));
        }
        state.previous = cut.changes.map(|c| c.current);
        state.wall_ms = Some(at_ms);
        Ok(forecast)
    }
}

impl State {
    #[allow(clippy::too_many_arguments)]
    fn update(
        &mut self,
        head: &Head,
        cut: &Cut<'_>,
        snapshot: Snapshot,
        live_series: &[Series],
        at_ms: i64,
        reset: bool,
        kinds: &mut BTreeMap<String, u64>,
        plans_s: f64,
    ) -> Result<Forecast, String> {
        let t_update_start = std::time::Instant::now();
        let mut affected: BTreeSet<Series> = live_series.iter().cloned().collect();
        for series in live_series {
            affected.extend(head.public.publisher_users(series).cloned());
        }
        let mut dirty = BTreeSet::new();
        let mut updates = Updates::new();
        let mut market_keys = BTreeSet::new();
        let mut sources = BTreeSet::new();
        let mut declarations = BTreeSet::new();
        if reset {
            sources.extend(
                cut.view
                    .stream_ticks()
                    .keys()
                    .map(|(p, q, _)| (p.clone(), q.clone())),
            );
        } else if let Some(change) = cut.changes.filter(|_| snapshot.menu_changed) {
            sources.clone_from(change.streams);
            declarations.clone_from(change.declarations);
            market_keys.extend(declarations.iter().cloned());
            for slot in change.slots {
                if let Some(cell) = cut.view.cell_at(*slot) {
                    let key = scoped_key(cell.listing.id());
                    let name = (cell.origin.clone(), key.clone());
                    if let Some(users) = self.books.get(&name) {
                        affected.extend(users.iter().cloned());
                    }
                    market_keys.insert(key);
                } else if let Some(name) = change.menu.changed_slot_names.get(slot) {
                    if let Some(users) = self.books.get(name) {
                        affected.extend(users.iter().cloned());
                    }
                    market_keys.insert(name.1.clone());
                } else {
                    return Err("changed slot outside frozen market".into());
                }
            }
            for name in &change.menu.changed_drivers {
                if let Some(users) = self.books.get(name) {
                    affected.extend(users.iter().cloned());
                }
                market_keys.insert(name.1.clone());
            }
            for name in change.names {
                if let Some(users) = self.books.get(name) {
                    affected.extend(users.iter().cloned());
                }
                market_keys.insert(name.1.clone());
            }
            for (party, q) in &sources {
                if party.0 == PUBLISHER {
                    let series = Series {
                        publisher: party.clone(),
                        id: q.1.clone(),
                    };
                    affected.extend(head.public.publisher_users(&series).cloned());
                    affected.insert(series);
                }
            }
        }
        let (pairs, labels) = if sources.is_empty() && declarations.is_empty() {
            (BTreeSet::new(), BTreeSet::new())
        } else {
            Arc::get_mut(&mut self.surfaces)
                .ok_or("snapshot still holds prior surface")?
                .update(cut.view, &sources, &declarations)
        };
        for pair in pairs {
            if let Some(users) = self.pairs.get(&pair) {
                affected.extend(users.iter().cloned());
            }
        }
        let market = head
            .public
            .indexed_market(cut.view, &head.units, self.surfaces.clone());
        if self.discontinuity != head.public.discontinuity {
            affected.extend(self.streams.keys().cloned());
            self.discontinuity = head.public.discontinuity;
        }
        for (_, alias) in head.public.aliases.order.range((self.alias_revision + 1)..) {
            if let Some(users) = self.aliases.get(alias) {
                affected.extend(users.iter().cloned());
            }
        }
        self.alias_revision = head.public.aliases.revision;
        affected.extend(
            head.public
                .leads
                .order
                .range((self.lead_revision + 1)..)
                .map(|(_, s)| s.clone()),
        );
        self.lead_revision = head.public.leads.revision;
        if self.signals < head.signals.revision {
            affected.extend(
                head.signals
                    .order
                    .range((self.signals + 1)..)
                    .map(|(_, s)| s.clone()),
            );
        }
        self.signals = head.signals.revision;
        let mut groups = BTreeSet::new();
        for name in &snapshot.touched {
            if let Some(old) = self.prices.get(name) {
                if snapshot
                    .active
                    .get(name)
                    .is_some_and(|new| old.plan == *new)
                {
                    continue;
                }
                let old = self.prices.remove(name).expect("indexed claim");
                if let Some(next) = old.next {
                    self.timers.remove(&(next, name.clone()));
                }
                if let Some(stream) = self.streams.get_mut(&old.series) {
                    stream.members.remove(name);
                    if let Some(prior) = &old.calibrated {
                        let program = prior.law.program.measurement();
                        stream.changed.insert(program.clone());
                        unlink(&mut stream.programs, &program, name);
                    }
                }
                for kind in &old.plan.kinds {
                    if let Some(n) = self.kinds.get_mut(kind) {
                        *n -= 1;
                        if *n == 0 {
                            self.kinds.remove(kind);
                        }
                    }
                }
                groups.insert(old.series);
                updates.insert(SegmentId::Marginal(name.clone()), None);
            }
            if let Some(plan) = snapshot.active.get(name) {
                let series = Series::of_fixing(&plan.fixing);
                self.streams
                    .entry(series.clone())
                    .or_default()
                    .members
                    .insert(name.clone());
                for kind in &plan.kinds {
                    *self.kinds.entry(kind.clone()).or_default() += 1;
                }
                self.prices.insert(
                    name.clone(),
                    Price {
                        plan: plan.clone(),
                        series: series.clone(),
                        calibrated: None,
                        next: None,
                    },
                );
                dirty.insert(name.clone());
                groups.insert(series);
            }
        }
        for kind in self.kinds.keys() {
            let next = u64::try_from(kinds.len()).map_err(|_| "kinds")?;
            kinds.entry(kind.clone()).or_insert(next);
        }
        while self.timers.first().is_some_and(|(t, _)| *t <= at_ms) {
            let (_, name) = self.timers.pop_first().expect("due forecast timer");
            dirty.insert(name);
        }
        for series in affected {
            if let Some(stream) = self.streams.get(&series) {
                dirty.extend(stream.members.iter().cloned());
            }
        }
        let mut triggers = groups.clone();
        let at = view::terms::utc_from_wall_ns(cut.issued.wall_ns);
        self.evaluated = dirty.len();
        if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
            self.visited = snapshot.touched.union(&dirty).count();
        }
        let dirty_names: Vec<Name> = dirty.into_iter().collect();
        let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
        let t_eval_start = profile.then(std::time::Instant::now);
        // Pre-resolve unique `(series, program)` graph nodes once before spawning worker slices so
        // parallel evaluators never contend on `path.graph`'s mutex while computing `Law::at`,
        // `Statistic::at`, and `Stratum::advance`.
        {
            let mut warmed = BTreeSet::new();
            for name in &dirty_names {
                let Some(price) = self.prices.get(name) else { continue };
                let Ok(program) = super::Program::of(&price.plan.fixing) else { continue };
                if warmed.insert((price.series.clone(), program.clone())) {
                    if let Some(path) = head.paths.get(&price.series) {
                        let _ = path.graph.node(path, &program, at_ms);
                    }
                }
            }
        }
        let state = super::LawState {
            paths: &head.paths,
            agreements: &head.agreement,
            units: &head.units,
            incompatible: &head.incompatible,
            risk: head.risk,
        };
        type EvaluatedRow = (Option<Calibrated>, Option<i64>, Block);
        let eval_slice = |slice: &[Name]| -> Result<Vec<EvaluatedRow>, String> {
            let local_market =
                head.public
                    .indexed_market(cut.view, &head.units, self.surfaces.clone());
            let mut strata = BTreeMap::new();
            let mut out = Vec::with_capacity(slice.len());
            for name in slice {
                let price = self.prices.get(name).ok_or("orphan forecast timer")?;
                let mut output = Block::default();
                let result = Head::law_inner(&state, &mut strata, &price.plan.fixing, &at);
                let (calibrated, next) = match result {
                    Ok(mut calibrated) => {
                        let priced =
                            price.price(name, &local_market, &mut calibrated, head, at_ms, &mut output);
                        let next = next_time(head, price, &calibrated, at_ms);
                        match priced {
                            Ok(()) => (Some(calibrated), next),
                            Err(why) => {
                                output.refuse(why);
                                (None, next)
                            }
                        }
                    }
                    Err(why) => {
                        output.refuse(why);
                        (None, upcoming(head, &price.series, at_ms))
                    }
                };
                out.push((calibrated, next, output));
            }
            Ok(out)
        };
        let workers = match std::thread::available_parallelism() {
            Ok(n) => n.get(),
            Err(_) => 1,
        };
        // classified(measured_machine): parallelize dirty forecast evaluations when enough listings
        // changed to amortize scoped worker dispatch.
        let parallel_threshold = 32usize;
        let evaluated_rows: Vec<(Option<Calibrated>, Option<i64>, Block)> =
            if workers > 1 && dirty_names.len() >= parallel_threshold {
                let chunk_size = dirty_names.len().div_ceil(workers);
                let chunks: Vec<&[Name]> = dirty_names.chunks(chunk_size).collect();
                let results: Vec<Result<Vec<_>, String>> = std::thread::scope(|scope| {
                    let handles: Vec<_> = chunks[1..]
                        .iter()
                        .map(|&chunk| scope.spawn(move || eval_slice(chunk)))
                        .collect();
                    let first = eval_slice(chunks[0]);
                    std::iter::once(first)
                        .chain(handles.into_iter().map(|h| h.join().expect("forecast worker")))
                        .collect()
                });
                let mut flat = Vec::with_capacity(dirty_names.len());
                for chunk in results {
                    flat.extend(chunk?);
                }
                flat
            } else {
                eval_slice(&dirty_names)?
            };
        for (name, (new_calibrated, new_next, output)) in
            dirty_names.into_iter().zip(evaluated_rows)
        {
            let price = self.prices.get_mut(&name).ok_or("orphan forecast timer")?;
            if let Some(t) = price.next.take() {
                self.timers.remove(&(t, name.clone()));
            }
            let previous = price.calibrated.take();
            price.calibrated = new_calibrated;
            price.next = new_next;
            if let Some(t) = price.next {
                self.timers.insert((t, name.clone()));
            }
            let id = SegmentId::Marginal(name.clone());
            // A conditional exercise replaces the entire live smile. A book
            // update alone cannot change its law or its precomputed bounds.
            let same_fixing = match (&previous, &price.calibrated) {
                (Some(old), Some(new)) => {
                    Arc::ptr_eq(&old.node, &new.node)
                        && old.agreement.trials == new.agreement.trials
                        && old.agreement.misses == new.agreement.misses
                        && old.risk.to_bits() == new.risk.to_bits()
                }
                (None, None) => true,
                _ => false,
            };
            if !same_fixing
                || self
                    .publisher
                    .block(&id)
                    .is_none_or(|old| old.regions != output.regions)
            {
                triggers.insert(price.series.clone());
            }
            let same_market = match (&previous, &price.calibrated) {
                (Some(old), Some(new)) => old.market == new.market,
                (None, None) => true,
                _ => false,
            };
            if !same_fixing || !same_market {
                let stream = self
                    .streams
                    .get_mut(&price.series)
                    .expect("retained stream");
                if let Some(old) = &previous {
                    let program = old.law.program.measurement();
                    stream.changed.insert(program.clone());
                    unlink(&mut stream.programs, &program, &name);
                }
                if let Some(new) = &price.calibrated {
                    let program = new.law.program.measurement();
                    stream.changed.insert(program.clone());
                    stream
                        .programs
                        .entry(program)
                        .or_default()
                        .insert(name.clone());
                }
            }
            groups.insert(price.series.clone());
            updates.insert(id, Some(output));
        }
        let t_rebuild_start = std::time::Instant::now();
        for series in groups {
            self.rebuild(&series, &market, &mut updates)?;
        }
        let rebuild_s = t_rebuild_start.elapsed().as_secs_f64();
        let (projections, links_timing) = self.links.advance(
            cut,
            &snapshot,
            &market,
            (&market_keys, &labels),
            reset,
            (&self.publisher, &mut updates),
        );
        for name in projections {
            if let Some(price) = self.prices.get(&name) {
                triggers.insert(price.series.clone());
            }
        }
        // Complete each conditional distribution once per evidence or
        // settlement revision. Clock-only updates reissue its deadline.
        let eval_secs = t_eval_start.map(|t| t.elapsed().as_secs_f64());
        let eval_only_s = t_eval_start
            .and_then(|t| t_rebuild_start.checked_duration_since(t))
            .map(|d| d.as_secs_f64());
        let t_templates_start = profile.then(std::time::Instant::now);
        let mut templates_count = 0usize;
        for series in &triggers {
            let Some(stream) = self.streams.get_mut(series) else {
                continue;
            };
            self.scheduled.remove(series);
            if let Some(t) = stream.expires.take() {
                self.expirations.remove(&(t, series.clone()));
            }
            let mut fixings = Fixings::new();
            for name in &stream.members {
                if let Some(output) = block(
                    &self.publisher,
                    &updates,
                    &SegmentId::Marginal(name.clone()),
                ) {
                    fixings.extend(output.regions.clone());
                }
            }
            stream.refusals.clear();
            stream.templates = stream.joint.templates(&fixings, |why| {
                *stream.refusals.entry(why.to_owned()).or_default() += 1;
            });
            templates_count += stream.templates.len();
            self.links
                .cover_batch(&mut stream.templates, &mut stream.refusals);
            if !stream.templates.is_empty() {
                self.scheduled.insert(series.clone());
            }
        }
        let templates_s = t_templates_start.map(|t| t.elapsed().as_secs_f64());
        let triggers_count = triggers.len();
        let bound = cut.view.clock_bound_ns();
        let offset = bound.map(|b| {
            i128::from(cut.issued.monotonic_ns) - i128::from(cut.issued.wall_ns) - i128::from(b)
        });
        if self.offset != offset {
            triggers.extend(self.scheduled.iter().cloned());
            self.offset = offset;
        }
        while self
            .expirations
            .first()
            .is_some_and(|(t, _)| *t <= cut.issued.monotonic_ns)
        {
            let (_, series) = self.expirations.pop_first().expect("due branch deadline");
            triggers.insert(series);
        }
        for series in triggers {
            let id = SegmentId::Triggers(series.clone());
            let Some(stream) = self
                .streams
                .get_mut(&series)
                .filter(|s| !s.templates.is_empty() || !s.refusals.is_empty())
            else {
                updates.insert(id, None);
                continue;
            };
            let mut output = Block::default();
            output.refusals.clone_from(&stream.refusals);
            if let Some(t) = stream.expires.take() {
                self.expirations.remove(&(t, series.clone()));
            }
            if let Some(bound) = bound {
                for template in &stream.templates {
                    let Some(t) = deadline(template.next, cut.issued, bound) else {
                        output.refuse("conditional fixing overlaps the next sample");
                        break;
                    };
                    stream.expires = Some(t);
                    output.branches.push(template.issue(t));
                }
            } else {
                output.refuse("conditional fixing lacks a measured clock bound");
            }
            if let Some(t) = stream.expires {
                self.expirations.insert((t, series));
            }
            updates.insert(id, Some(output));
        }
        let monotonic = self.expirations.first().map(|(ns, _)| *ns);
        // Timers are strictly later than the issuing wall millisecond.
        // A boundary beyond the representable UTC clock cannot fire.
        let wall = self.timers.first().and_then(|(ms, _)| {
            u64::try_from(*ms)
                .expect("future wall timer")
                .checked_mul(1_000_000)
        });
        let t_pub = std::time::Instant::now();
        let published = self
            .publisher
            .publish(updates, reset, snapshot.refusals, (monotonic, wall))?;
        if profile {
            eprintln!("forecast_stage {}", serde_json::json!({
                "cut": cut.scoped.cut,
                "plans_s": plans_s,
                "prep_s": t_eval_start.and_then(|e| e.checked_duration_since(t_update_start)).map(|d| d.as_secs_f64()),
                "eval_only_s": eval_only_s,
                "rebuild_s": rebuild_s,
                "links_factors_s": links_timing.factors_s,
                "links_domains_s": links_timing.domains_s,
                "links_transport_s": links_timing.transport_s,
                "links_project_s": links_timing.project_s,
                "links_targets": links_timing.targets,
                "links_dirty_domains": links_timing.dirty_domains,
                "eval_s": eval_secs,
                "templates_and_cover_s": templates_s,
                "publish_s": t_pub.elapsed().as_secs_f64(),
                "triggers": triggers_count,
                "templates": templates_count,
            }));
        }
        Ok(published)
    }
}

impl Price {
    fn price(
        &self,
        name: &Name,
        market: &Market<'_>,
        calibrated: &mut Calibrated,
        head: &Head,
        at_ms: i64,
        out: &mut Block,
    ) -> Result<(), Refusal> {
        let regions = &self.plan.regions;
        let (engines, mut guards) = market.condition(&self.series, calibrated, &regions.knots)?;
        let mut linear_laws = Vec::new();
        let mut linear_cache = std::collections::HashMap::new();
        let (has_informative, bounds) = if let Some(linear) = &regions.linear {
            let emitted = crate::outcome::upstream::push_linear_laws(
                linear,
                std::slice::from_ref(name),
                calibrated,
                self.plan.error,
                &mut linear_laws,
                &mut linear_cache,
            )?;
            (emitted, Vec::new())
        } else {
            let bounds = region_resolution_bounds(regions, calibrated, self.plan.error)?;
            let informative = bounds
                .iter()
                .any(|(_, (lo, hi))| lo.is_positive() || *hi != exact::num::Q::one());
            (informative, bounds)
        };
        if !has_informative {
            return Ok(());
        }
        let law = &calibrated.law;
        if law.n_observed < law.n_window {
            let path = &head.paths[&self.series];
            let guard = regions::publication(market.view, &self.series, path, law)?;
            let cells = if calibrated.statistic.arithmetic() {
                match regions::compile(path, &self.series, law, regions, at_ms) {
                    Ok(cells) => cells,
                    Err(why) => {
                        out.refuse(why);
                        Vec::new()
                    }
                }
            } else {
                Vec::new()
            };
            if cells.is_empty() {
                guards.push(guard);
            } else {
                out.regions.insert(name.clone(), cells);
            }
        }
        let engine = String::from_utf8_lossy(&self.series.publisher.1).into_owned();
        *out.engines.entry(engine).or_default() += 1;
        for engine in engines {
            *out.engines.entry(engine).or_default() += 1;
        }
        if !guards.is_empty() {
            out.guards.insert(name.clone(), guards);
        }
        out.laws.extend(linear_laws);
        for (resolution, (lower, upper)) in bounds {
            if lower.is_positive() || upper != exact::num::Q::one() {
                out.laws.push(CredalLaw::World {
                    at: Arc::from([(name.0.clone(), name.1.clone(), resolution)]),
                    lower,
                    upper,
                });
            }
        }
        Ok(())
    }
}

fn upcoming(head: &Head, series: &Series, at: i64) -> Option<i64> {
    let path = head.paths.get(series)?;
    let after = at.checked_add(1)?;
    path.values
        .range(after..)
        .next()
        .map(|(&t, _)| t)
        .into_iter()
        .chain(path.intermediate.range(after..).next().map(|(&t, _)| t))
        .min()
}

// An IV/realized-variance mixture has continuously changing weights.
// Other forecasts only change when a sample enters, a return leaves an
// octave's left edge, or a previously received publication becomes valid.
fn next_time(head: &Head, price: &Price, c: &Calibrated, at: i64) -> Option<i64> {
    let law = &c.law;
    if law.n_observed == law.n_window {
        return None;
    }
    // This input changes even when the preceding probability envelope
    // was vacuous and emitted no laws or engine counts.
    if c.time_weighted {
        return at.checked_add(1);
    }
    let path = &head.paths[&price.series];
    let mut next = upcoming(head, &price.series, at);
    let mut schedule = |t: i64| {
        if t > at && next.is_none_or(|current| t < current) {
            next = Some(t);
        }
    };
    let first = law.program.window_bounds().0;
    if let Ok(n) = i64::try_from(law.n_observed) {
        schedule(first + n * 1000);
    }
    if let Some(first) = path.first_ms() {
        let mut span = super::Path::variance_lookback(law.program.seconds * 1000);
        loop {
            // variance_band excludes t < at-span+1000. The first
            // retained sample ceases to count at t+span-1000+1.
            let start = at - span + 1000;
            if let Some((&t, _)) = path.values.range(start..).next() {
                schedule(t + span - 1000 + 1);
            }
            if at - span <= first {
                schedule(first + span + 1);
                break;
            }
            let Some(longer) = span.checked_mul(2) else {
                break;
            };
            span = longer;
        }
    }
    next
}

impl State {
    fn rebuild(
        &mut self,
        series: &Series,
        market: &Market<'_>,
        updates: &mut Updates,
    ) -> Result<(), Refusal> {
        let Some(stream) = self.streams.get_mut(series) else {
            return Ok(());
        };
        for book in &stream.books {
            unlink(&mut self.books, book, series);
        }
        if let Some(pair) = &stream.pair {
            unlink(&mut self.pairs, pair, series);
        }
        let programs = std::mem::take(&mut stream.changed);
        if stream.members.is_empty() {
            self.scheduled.remove(series);
            if let Some(t) = stream.expires.take() {
                self.expirations.remove(&(t, series.clone()));
            }
            for program in programs {
                updates.insert(SegmentId::Joint(series.clone(), program), None);
            }
            unlink(&mut self.aliases, &series.id.to_ascii_lowercase(), series);
            self.streams.remove(series);
            return Ok(());
        }
        self.aliases
            .entry(series.id.to_ascii_lowercase())
            .or_default()
            .insert(series.clone());
        stream.books = market.lead_inputs(series);
        for book in &stream.books {
            self.books
                .entry(book.clone())
                .or_default()
                .insert(series.clone());
        }
        stream.pair = market.resolve_surface_pair(series);
        if let Some(pair) = &stream.pair {
            self.pairs
                .entry(pair.clone())
                .or_default()
                .insert(series.clone());
        }
        let mut edits = Joint::default();
        for program in &programs {
            for name in stream.programs.get(program).into_iter().flatten() {
                let price = &self.prices[name];
                let calibrated = price.calibrated.as_ref().ok_or("missing joint marginal")?;
                edits.add(
                    series.clone(),
                    calibrated.clone(),
                    std::slice::from_ref(&name.0),
                    name.1.clone(),
                    price.plan.regions.clone(),
                    price.plan.error,
                )?;
            }
        }
        stream.joint.replace(series, &programs, edits);
        let mut q_cache = std::collections::HashMap::new();
        for program in programs {
            let id = SegmentId::Joint(series.clone(), program.clone());
            if !stream.programs.contains_key(&program) {
                updates.insert(id, None);
                continue;
            }
            let mut output = Block::default();
            if let Err(why) = stream
                .joint
                .group_laws(&program, series, &mut output.laws, &mut q_cache)
            {
                output.refuse(why);
            }
            updates.insert(id, Some(output));
        }
        Ok(())
    }
}

#[cfg(test)]
pub(super) fn check_replay(
    head: &Head,
    view: &view::Folded,
    issued: Stamp,
    fixing: view::terms::Fixing,
    claims: [(Key, super::ClaimRegions); 2],
) {
    let lowered = LoweredJointRelation::default();
    let scoped = Scoped {
        cut: view.cut_u64(),
        chain: [0; 32],
        menus: Vec::new(),
        refusals: BTreeMap::new(),
        timing: BTreeMap::new(),
    };
    let plans: BTreeMap<_, _> = claims
        .into_iter()
        .map(|(key, regions)| {
            (
                (String::from("recorded"), key),
                Arc::new(Plan {
                    fixing: fixing.clone(),
                    regions,
                    kinds: Vec::new(),
                    error: 0.0,
                }),
            )
        })
        .collect();
    let mut retained = State::default();
    let mut prior = None;
    let mut last_size: usize = 0;
    let mut delivered = BTreeMap::new();
    let mut first_deadline = None;
    for (step, (elapsed, size)) in [
        (0, 2),
        (0, 2),
        (1_000_000, 2),
        (2_000_000, 2),
        (2_000_000, 1),
        (2_000_000, 2),
        (999_999_875, 2),
        (999_999_876, 2),
        (1_000_000_000, 2),
    ]
    .into_iter()
    .enumerate()
    {
        let stamp = Stamp {
            wall_ns: issued.wall_ns + elapsed,
            monotonic_ns: issued.monotonic_ns + elapsed,
        };
        let cut = Cut {
            lowered: &lowered,
            scoped: &scoped,
            view,
            issued: stamp,
            changes: None,
        };
        let at = i64::try_from(stamp.wall_ns / 1_000_000).unwrap();
        let issue = |state: &mut State, reset: bool| {
            let active: BTreeMap<_, _> = plans
                .iter()
                .take(size)
                .map(|(n, p)| (n.clone(), p.clone()))
                .collect();
            let touched = if reset {
                active.keys().cloned().collect()
            } else {
                plans
                    .keys()
                    .skip(last_size.min(size))
                    .take(last_size.abs_diff(size))
                    .cloned()
                    .collect()
            };
            state
                .update(
                    head,
                    &cut,
                    Snapshot {
                        menu_changed: reset,
                        listings: Default::default(),
                        active: Arc::new(active),
                        touched,
                        projection: Default::default(),
                        refusals: BTreeMap::new(),
                    },
                    &[],
                    at,
                    reset,
                    &mut BTreeMap::new(),
                    0.0,
                )
                .unwrap()
        };
        let digest = head.digest();
        let live = issue(&mut retained, step == 0);
        assert_eq!(digest, head.digest());
        let cold = issue(&mut State::default(), true);
        // Consume only the published edits. A stale surviving joint row
        // would constrain the portfolio even after its member disappeared.
        for key in &live.delta.removed {
            assert!(delivered.remove(key).is_some());
        }
        delivered.extend(live.delta.replacements.clone());
        use crate::outcome::joint::LawBook;
        let active =
            LawBook::with_fills(delivered.values().flat_map(|rows| rows.iter()), None, &[]);
        let reference = LawBook::with_fills(
            cold.delta.segments().values().flat_map(|rows| rows.iter()),
            None,
            &[],
        );
        let compare = |a: &LawBook<'_>, b: &LawBook<'_>| {
            assert_eq!(a.settlement().count(), b.settlement().count());
            assert!(a
                .settlement()
                .zip(b.settlement())
                .all(|(left, right)| super::delta::same_world(left, right)));
        };
        compare(&active, &reference);
        for (branch, expected) in live.conditional.iter().zip(&cold.conditional) {
            let price = active.replace(branch).unwrap();
            compare(&price, &reference.replace(expected).unwrap());
            assert!(branch.valid_until_ns > stamp.monotonic_ns);
            assert!(price.settlement().count() > 0);
        }
        let joint = active
            .settlement()
            .any(|law| matches!(law, CredalLaw::World { at, .. } if at.len() > 1));
        if step <= 5 {
            assert_eq!(joint, size == 2);
        }
        assert_eq!(live.delta.parent, prior);
        assert_eq!(live.delta.next_deadline(), cold.delta.next_deadline());
        let (withdraw_at, change_at) = live.delta.next_deadline();
        assert_eq!(
            withdraw_at,
            live.conditional.iter().map(|b| b.valid_until_ns).min()
        );
        assert!(change_at.is_none_or(|wall| wall > stamp.wall_ns));
        assert_eq!(live.delta.law_count(), cold.delta.law_count());
        assert!(live.delta.incidence() == cold.delta.incidence());
        assert!(live.regions == cold.regions && live.dependencies == cold.dependencies);
        assert_eq!(live.refusals, cold.refusals);
        assert_eq!(live.by_engine, cold.by_engine);
        assert!(live
            .delta
            .segments()
            .keys()
            .eq(cold.delta.segments().keys()));
        for (key, rows) in live.delta.segments() {
            let other = &cold.delta.segments()[key];
            assert_eq!(rows.len(), other.len());
            assert!(rows
                .iter()
                .zip(other.iter())
                .all(|(a, b)| super::delta::same_world(a, b)));
        }
        assert_eq!(live.conditional.len(), cold.conditional.len());
        assert!(live
            .conditional
            .iter()
            .zip(&cold.conditional)
            .all(|(a, b)| super::delta::same_branch(a, b)));
        if step == 0 {
            assert!(
                live.delta.law_count() > 0 && !live.conditional.is_empty(),
                "{:?}",
                live.refusals
            );
        }
        if step == 0 {
            first_deadline = live.conditional.iter().map(|b| b.valid_until_ns).min();
        }
        if matches!(step, 1 | 3 | 4 | 6 | 7) {
            assert_eq!(retained.evaluated, 0);
        }
        if matches!(step, 1 | 3) {
            assert!(live.delta.changed.is_empty());
        }
        if step == 4 {
            assert_eq!(live.delta.withdrawn.len(), 1);
        }
        if step == 5 {
            assert_eq!(retained.evaluated, 1);
        }
        if step == 6 {
            assert_eq!(first_deadline, stamp.monotonic_ns.checked_add(1));
            assert!(!live.conditional.is_empty());
        }
        if step == 7 {
            assert_eq!(first_deadline, Some(stamp.monotonic_ns));
            assert_eq!(live.delta.changed.len(), size);
            assert!(live
                .delta
                .changed
                .values()
                .all(|row| row.conditional.is_empty()));
            assert!(live.conditional.is_empty());
        }
        prior = Some(live.delta.revision);
        last_size = size;
    }
}

#[test]
fn removed_changed_slot_retires_via_delta_name_while_unknown_slot_errors() {
    use crate::outcome::menu::{MenuDelta, PricingSnapshot};
    use crate::outcome::observation::plans::{Changes, Revision};
    use reading::semantic::publication;
    let empty_fold = view::Folded::default();
    let snapshot = PricingSnapshot::of_market(&empty_fold).unwrap();
    let head = Head::new(&exact::num::Q::zero());
    let lowered = LoweredJointRelation::default();
    let scoped = Scoped {
        cut: 0,
        chain: [0u8; 32],
        menus: Vec::new(),
        refusals: BTreeMap::new(),
        timing: BTreeMap::new(),
    };
    let issued = Stamp {
        wall_ns: 1_000_000_000,
        monotonic_ns: 1_000_000_000,
    };
    let name: Name = ("kalshi".into(), (b"kalshi market".to_vec(), b"EMPTY-BOOK".to_vec()));
    let removed_slot: usize = 42;
    let empty_streams = BTreeSet::new();
    let empty_decls = BTreeSet::new();
    let empty_names = BTreeSet::new();
    let semantic = publication::Delta::default();
    let mut delta = MenuDelta::default();
    delta.changed_slots.insert(removed_slot);
    delta.changed_slot_names.insert(removed_slot, name);
    let changes = Changes {
        menu: &delta,
        semantic: &semantic,
        current: Revision {
            cut: 1,
            menu: 2,
            semantics: 0,
        },
        parent_cut: Some(0),
        parent_semantics: Some(0),
        names: &empty_names,
        slots: &delta.changed_slots,
        streams: &empty_streams,
        declarations: &empty_decls,
    };
    let cut = Cut {
        lowered: &lowered,
        scoped: &scoped,
        view: &snapshot,
        issued,
        changes: Some(&changes),
    };
    let mut state = State::default();
    let ok = state.update(
        &head,
        &cut,
        Snapshot {
            menu_changed: true,
            listings: Default::default(),
            active: Arc::default(),
            touched: BTreeSet::new(),
            projection: Default::default(),
            refusals: BTreeMap::new(),
        },
        &[],
        1_000,
        false,
        &mut BTreeMap::new(),
        0.0,
    );
    if let Err(why) = ok {
        panic!("removed projected slot named by MenuDelta must not fail: {why}");
    }

    // Adversarial control: an unmapped slot absent from both snapshot and MenuDelta still errors.
    let mut bad_delta = MenuDelta::default();
    bad_delta.changed_slots.insert(removed_slot);
    let bad_changes = Changes {
        menu: &bad_delta,
        semantic: &semantic,
        current: Revision {
            cut: 2,
            menu: 3,
            semantics: 0,
        },
        parent_cut: Some(1),
        parent_semantics: Some(0),
        names: &empty_names,
        slots: &bad_delta.changed_slots,
        streams: &empty_streams,
        declarations: &empty_decls,
    };
    let bad_cut = Cut {
        lowered: &lowered,
        scoped: &scoped,
        view: &snapshot,
        issued,
        changes: Some(&bad_changes),
    };
    let err = state.update(
        &head,
        &bad_cut,
        Snapshot {
            menu_changed: true,
            listings: Default::default(),
            active: Arc::default(),
            touched: BTreeSet::new(),
            projection: Default::default(),
            refusals: BTreeMap::new(),
        },
        &[],
        1_000,
        false,
        &mut BTreeMap::new(),
        0.0,
    );
    match err {
        Err(why) => assert_eq!(why, "changed slot outside frozen market"),
        Ok(_) => panic!("unmapped removed slot must still fail"),
    }
}
