//! Public conditional effects carried beside a native problem. Never serialized
//! into the authenticated exact decision, used to suppress a funding world,
//! multiplied by an assumed probability, or mistaken for spendable funds.
#[path = "economic_valuation/discovery.rs"]
mod discovery;
pub use discovery::Frontier;
#[path = "economic_valuation/portfolio.rs"]
mod portfolio;
#[path = "economic_valuation/publication.rs"]
mod published;
use exact::name::Agreement;
use exact::{num::Q, schema::SourceVersion};
pub use published::{publication, Joint, Ordinary, Publication, Publications};
use reading::{
    corpus::Corpus,
    formula::{Awards, Bindings, Graph},
    governing::{
        disagreement::Effects,
        revision::{
            grade::{Feedback, Panel},
            Change, Index,
        },
        Basis, Conditional, Delta, Public,
    },
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use view::{release::Series, scoped_key, Event, Key, View};

/// An exploratory implication carries the specific reason it needs more
/// evidence. It cannot be consumed as the filed reading of a claim.
pub struct Inquiry<'a> {
    pub reason: &'a str,
    pub effects: Awards,
}
/// One simultaneous measurement intervention. An empty award set means
/// that no cited consequence activated, distinct from a zero award.
pub struct Projection<'a> {
    pub cut: u64,
    pub inferred: BTreeMap<Key, Awards>,
    pub exploratory: BTreeMap<Key, Inquiry<'a>>,
}
#[derive(Clone, Default)]
pub struct Valuation {
    cut: u64,
    public: Public,
    faults: BTreeMap<Key, String>,
    candidates: BTreeMap<Key, Conditional>,
    ports: BTreeMap<String, BTreeSet<Key>>,
    bases: BTreeMap<Key, Basis>,
}
impl Valuation {
    pub fn cut(&self) -> u64 {
        self.cut
    }
    pub fn filed(&self) -> &Public {
        &self.public
    }
    pub fn faults(&self) -> &BTreeMap<Key, String> {
        &self.faults
    }
    pub fn inquiry(&self, key: &Key) -> Option<(&Graph, &str)> {
        Some((
            &self.candidates.get(key)?.graph,
            self.faults.get(key)?.as_str(),
        ))
    }
    fn remove(&mut self, key: &Key) {
        self.faults.remove(key);
        self.bases.remove(key);
        if let Some(candidate) = self.candidates.remove(key) {
            for port in candidate.graph.ports() {
                if let Some(group) = self.ports.get_mut(port) {
                    group.remove(key);
                    if group.is_empty() {
                        self.ports.remove(port);
                    }
                }
            }
        }
    }
    fn apply(&mut self, delta: Delta) {
        for k in delta
            .updated
            .iter()
            .chain(&delta.retired)
            .chain(delta.faults.keys())
        {
            self.remove(k);
        }
        self.bases.extend(delta.bases);
        self.faults.extend(delta.faults);
        for (k, candidate) in delta.conditional {
            for port in candidate.graph.ports() {
                self.ports
                    .entry(port.to_owned())
                    .or_default()
                    .insert(k.clone());
            }
            self.candidates.insert(k, candidate);
        }
    }
    /// Advance a uniquely held working projection from the changed public
    /// agreements and the affected sources returned by the corpus operation.
    /// An immutable issued decision always retains its own evidence cut.
    pub fn refresh(
        &mut self,
        view: &View,
        corpus: &Corpus,
        changed: &[Agreement],
        sources: &[Key],
    ) -> Result<(), String> {
        if view.cut_u64() < self.cut {
            return Err("valuation cut regressed".into());
        }
        let delta = self.public.refresh(view, corpus, changed, sources)?;
        self.apply(delta);
        self.cut = view.cut_u64();
        Ok(())
    }
    /// Only claims incident to changed ports are evaluated. All operands of
    /// those claims must be supplied together at the valuation cut.
    pub fn reprice<'a>(
        &self,
        cut: u64,
        changed: impl IntoIterator<Item = &'a str>,
        world: &Bindings,
    ) -> Result<Projection<'_>, String> {
        if cut != self.cut {
            return Err("valuation and evidence cuts disagree".into());
        }
        let changed = changed.into_iter().collect::<BTreeSet<_>>();
        let inferred = self.public.project(changed.iter().copied(), world)?;
        let keys = changed
            .into_iter()
            .flat_map(|port| self.ports.get(port).into_iter().flatten())
            .collect::<BTreeSet<_>>();
        let mut exploratory = BTreeMap::new();
        for key in keys {
            let (graph, reason) = self.inquiry(key).ok_or("missing exploratory dependency")?;
            let effects = graph.evaluate(world)?;
            exploratory.insert(key.clone(), Inquiry { reason, effects });
        }
        Ok(Projection {
            cut,
            inferred,
            exploratory,
        })
    }
    pub fn basis(&self, key: &Key) -> Option<&Basis> {
        self.bases.get(key)
    }
    pub fn graph(&self, key: &Key) -> Option<&Graph> {
        self.public
            .get(key)
            .map(|r| &r.graph)
            .or_else(|| self.candidates.get(key).map(|c| &c.graph))
    }
    fn affected(&self, port: &str) -> impl Iterator<Item = &Key> {
        self.public
            .affected(port)
            .chain(self.ports.get(port).into_iter().flatten())
    }
}

/// Immutable, public-only incidence at one update. The signed orientation is
/// in the graph; no scalar sign can encode a general dated program.
#[derive(Clone, PartialEq, Eq)]
pub struct State {
    pub graph: Arc<Graph>,
    pub basis: Basis,
    pub sources: Vec<SourceVersion>,
    pub receipts: BTreeSet<u64>,
    pub exploratory: Option<String>,
    /// One projection per distinct simultaneous reading. No award is
    /// represented by an empty Awards map, not an invented cash zero.
    pub effects: Vec<Awards>,
    /// Whole alternative assessments, including evidence that changed a
    /// measurement without changing this particular claim's effect.
    pub challenges: Vec<Change>,
    pub errors: BTreeSet<String>,
}
pub struct Revision {
    pub cut: u64,
    pub claim: Key,
    pub before: Option<Arc<State>>,
    pub after: Option<Arc<State>>,
}
impl Revision {
    pub fn added(&self) -> impl Iterator<Item = &str> {
        self.after
            .iter()
            .flat_map(|s| s.basis.inputs.keys())
            .filter(|p| {
                self.before
                    .as_ref()
                    .is_none_or(|s| !s.basis.inputs.contains_key(*p))
            })
            .map(String::as_str)
    }
    pub fn removed(&self) -> impl Iterator<Item = &str> {
        self.before
            .iter()
            .flat_map(|s| s.basis.inputs.keys())
            .filter(|p| {
                self.after
                    .as_ref()
                    .is_none_or(|s| !s.basis.inputs.contains_key(*p))
            })
            .map(String::as_str)
    }
}
/// One writer, immutable retained states. These reports are conditional
/// hypotheses about the measured quantity; no payment label is a binding.
#[derive(Default)]
pub struct Cursor {
    corpus: Corpus,
    valuation: Arc<Valuation>,
    by_series: BTreeMap<Series, BTreeSet<Key>>,
    reports: BTreeMap<String, BTreeMap<Key, (u64, Q)>>,
    states: BTreeMap<Key, Arc<State>>,
    revisions: Vec<Revision>,
    publications: Index,
    feedback: Feedback,
    active_sources: BTreeMap<Key, SourceVersion>,
    challenged: BTreeSet<Key>,
    repriced: bool,
}
impl Cursor {
    pub fn cut(&self) -> u64 {
        self.valuation.cut()
    }
    /// The public stream is independent of the authenticated economic
    /// payload. A withdrawn challenge is a revision too. No balances,
    /// accounts, orders or assumed complement prices are serialized here.
    pub fn write_corrections(
        &self,
        writer: &mut impl std::io::Write,
        bootstrap: bool,
    ) -> Result<(), String> {
        use serde_json::json;
        let amounts = |alternatives: &[Awards]| {
            alternatives.iter().map(|awards|awards.iter().map(|(k,q)|json!({"obligation":k.obligation,"asset":k.asset,"amount":proposer::q_to_ratio_string(q)})).collect::<Vec<_>>()).collect::<Vec<_>>()
        };
        let mut rows = vec![];
        let mut emit = |key: &Key, state: Option<&State>, prior: bool| {
            let changes=state.into_iter().flat_map(|s|s.challenges.iter()).filter(|c|c.material()).map(|c|{
                let b=&c.basis;let s=&b.series;
                let evidence=b.evidence.iter().map(|p|json!({"seq":p.seq,"digest":p.site.version.digest.bytes(),"source":scoped_key(p.site.version.source.id())})).collect::<Vec<_>>();
                json!({"measurement":[s.party,s.subject,s.quantity,s.period,s.unit],"editions":b.editions,"original":proposer::q_to_ratio_string(&b.original),"replacement":proposer::q_to_ratio_string(&b.replacement),"reported_effects":amounts(&c.original),"revised_effects":amounts(&c.revised),"notice_cut":b.notice_at,"available_at":b.available_at,"evidence":evidence})
            }).collect::<Vec<_>>();
            if prior || !changes.is_empty() {
                rows.push(json!({"claim":key,"alternatives":changes}));
            }
        };
        if bootstrap {
            for (key, state) in &self.states {
                emit(key, Some(state), false);
            }
        } else {
            for delta in &self.revisions {
                emit(
                    &delta.claim,
                    delta.after.as_deref(),
                    delta
                        .before
                        .as_ref()
                        .is_some_and(|s| s.challenges.iter().any(Change::material)),
                );
            }
        }
        let score = |panel: &Panel| {
            let s = &panel.series;
            let g = panel.grade();
            let joint = panel
                .predictions()
                .iter()
                .map(|(k, c)| {
                    let b = &c.basis;
                    let s = &b.series;
                    json!([
                        k,
                        [s.party, s.subject, s.quantity, s.period, s.unit],
                        proposer::q_to_ratio_string(&b.original),
                        proposer::q_to_ratio_string(&b.replacement)
                    ])
                })
                .collect::<Vec<_>>();
            json!({"editions":panel.editions,"joint":joint,"measurement":[s.party,s.subject,s.quantity,s.period,s.unit],"before":panel.before,
              "original":proposer::q_to_ratio_string(&panel.original),"replacement":proposer::q_to_ratio_string(&panel.replacement),
              "claims":panel.predictions().len(),"determinations":g.labels.len(),"separating":g.affected,"disputed":g.disputed,
              "reported_fit":format!("{:?}",g.original),"revised_fit":format!("{:?}",g.revised)})
        };
        let grades: Vec<_> = if bootstrap {
            self.feedback.panels().iter().map(score).collect()
        } else {
            self.feedback.updates().map(score).collect()
        };
        if bootstrap || !rows.is_empty() || !grades.is_empty() {
            let record = json!({"kind":"public_corrections","bootstrap":bootstrap,"exclusive_cut":self.cut(),"claims":rows,"feedback":grades});
            writeln!(writer, "{record}").map_err(|e| e.to_string())?;
        }
        Ok(())
    }
    pub(crate) fn repriced(&self, bootstrap: bool) -> bool {
        if bootstrap {
            !self.challenged.is_empty()
        } else {
            self.repriced
        }
    }
    pub fn feedback(&self) -> &Feedback {
        &self.feedback
    }
    pub fn publications(&self) -> &Index {
        &self.publications
    }
    pub fn revisions(&self) -> &[Revision] {
        &self.revisions
    }
    pub fn get(&self, k: &Key) -> Option<&Arc<State>> {
        self.states.get(k)
    }
    pub fn valuation(&self) -> &Valuation {
        &self.valuation
    }
    pub(crate) fn compile(&self, view: &View) -> Result<super::EconomicInput, String> {
        if self.cut() != view.cut_u64() {
            return Err("stale public valuation".into());
        }
        let at = view.current_utc().ok_or("missing evaluation clock")?;
        let mut input = super::compile_view(view, &self.corpus, &at);
        input.public_valuation = Some(self.valuation.clone());
        Ok(input)
    }
    pub(crate) fn mark(&self, view: &View, input: &super::EconomicInput) -> Result<Marks, String> {
        if input.cut != self.cut()
            || !input
                .public_valuation
                .as_ref()
                .is_some_and(|v| Arc::ptr_eq(&self.valuation, v))
        {
            return Err("unrelated evidence cut".into());
        }
        let mut result = Marks {
            portfolios: self.compare(view, input),
            ..Marks::default()
        };
        for order in &input.orders {
            let key = scoped_key(order.listing.id());
            let Some(state) = self.states.get(&key) else {
                result.no_graph += 1;
                continue;
            };
            if state.effects.is_empty() {
                result.no_observation += 1;
                continue;
            }
            let (factor_index, claim) = order.claim_index()?;
            let factor = input
                .factors
                .get(factor_index)
                .ok_or("unbound payoff factor")?;
            if factor.claims.get(claim) != Some(&order.listing) {
                return Err("inconsistent claim incidence".into());
            }
            for change in state.challenges.iter().filter(|c| c.material()) {
                let mark = |cell: &[Awards]| award_impact(order, &factor.asset, state, cell);
                result.revisions.push(OrderChange {
                    order: order.id.clone(),
                    change: change.clone(),
                    original: mark(&change.original),
                    revised: mark(&change.revised),
                });
            }
            match award_impact(order, &factor.asset, state, &state.effects) {
                Ok(v) => result.conditional.push(v),
                Err(why) => *result.excluded.entry(why).or_default() += 1,
            }
        }
        Ok(result)
    }
    fn project(&self, k: &Key, view: &View, recompiled: bool) -> Option<State> {
        let basis = self.valuation.basis(k)?.clone();
        let graph = if recompiled {
            Arc::new(self.valuation.graph(k)?.clone())
        } else {
            self.states.get(k)?.graph.clone()
        };
        let mut sources = if let Some(r) = self.valuation.filed().get(k) {
            r.sources.clone()
        } else {
            self.valuation.candidates.get(k)?.sources.clone()
        };
        let mut receipts = BTreeSet::new();
        let mut effects = vec![];
        let mut errors = BTreeSet::new();
        let mut add = |a| {
            if !effects.contains(&a) {
                effects.push(a)
            }
        };
        let mut evaluate =
            |world: Result<Bindings, String>| match world.and_then(|w| basis.project(&graph, &w)) {
                Ok(Effects::Identified(v)) => add(v),
                Ok(Effects::Disputed(d)) => {
                    add(d.left);
                    add(d.right);
                }
                Err(e) => {
                    errors.insert(e);
                }
            };
        if let Some(series) = &basis.series {
            // Keep the entire publication lineage, never pick a vintage by
            // fetch order. Multiple versions are not independent votes.
            for row in view.observations(series) {
                if !sources.contains(&row.value.version) {
                    sources.push(row.value.version.clone());
                }
                receipts.insert(row.seq);
                evaluate(basis.report(row));
            }
        } else {
            let mut facts = Bindings::new();
            let mut conflict = false;
            for port in basis.inputs.keys() {
                if let Some(group) = self.reports.get(port) {
                    for (seq, q) in group.values() {
                        receipts.insert(*seq);
                        if facts
                            .insert(port.clone(), q.clone())
                            .is_some_and(|x| x != *q)
                        {
                            conflict = true;
                        }
                    }
                }
            }
            if conflict {
                evaluate(Err("incompatible observations of one measurement".into()));
            } else if !facts.is_empty() || basis.inputs.is_empty() {
                evaluate(Ok(facts));
            }
        }
        let mut challenges = vec![];
        if let Some(series) = &basis.series {
            for row in view.observations(series) {
                for challenge in self
                    .publications
                    .challenges(row, basis.latest_expiration.as_ref())
                {
                    for entry in &challenge.evidence {
                        receipts.insert(entry.seq);
                        if !sources.contains(&entry.site.version) {
                            sources.push(entry.site.version.clone());
                        }
                    }
                    match challenge.project(&basis, &graph, row) {
                        Ok(change) => {
                            for a in &change.revised {
                                if !effects.contains(a) {
                                    effects.push(a.clone());
                                }
                            }
                            if !challenges.contains(&change) {
                                challenges.push(change);
                            }
                        }
                        Err(reason) => {
                            errors.insert(reason);
                        }
                    }
                }
            }
        }
        Some(State {
            graph,
            challenges,
            basis,
            sources,
            receipts,
            exploratory: self.valuation.faults.get(k).cloned(),
            effects,
            errors,
        })
    }
    pub(crate) fn advance(
        &mut self,
        view: &View,
        step: &intake::FoldOutcome,
    ) -> Result<(), String> {
        if self.cut() != step.cut
            || step.cut.checked_add(1) != Some(view.cut_u64())
            || step.decode_error.is_some()
        {
            return Err("discontinuous valuation prefix".into());
        }
        self.revisions.clear();
        self.repriced = false;
        let mut roots = vec![];
        let mut term_origins = BTreeSet::new();
        let mut sources = BTreeSet::new();
        let mut fixes = BTreeSet::new();
        for event in &step.events {
            match event {
                Event::ListingDeclared { listing, .. }
                | Event::AgreementTerms {
                    agreement: listing, ..
                } => roots.push(listing.clone()),
                Event::SourceServed { source, .. } | Event::SourceUnavailable { source, .. } => {
                    let k = scoped_key(source.id());
                    sources.insert(k.clone());
                    let current = view.source_lineage(source).and_then(|l| l.active());
                    // Revoke the old file *and* invalidate its reverse push
                    // edges even if the replacement is disputed or unavailable.
                    if let Some(old) = self.active_sources.remove(&k) {
                        if current.is_none_or(|r| r.version != old || r.body.is_none()) {
                            sources.extend(
                                self.corpus
                                    .withdraw(&old)
                                    .into_iter()
                                    .map(|s| scoped_key(s.id())),
                            );
                        }
                    }
                    if let Some(rev) = current {
                        if let Some(d) = &rev.body {
                            self.active_sources.insert(k, rev.version.clone());
                            let doc = reading::corpus::Document::of(
                                rev.version.clone(),
                                Arc::from(d.bytes()),
                            )
                            .map_err(|e| e.to_string())?;
                            sources.extend(
                                self.corpus
                                    .receive(doc)
                                    .into_iter()
                                    .map(|s| scoped_key(s.id())),
                            );
                        }
                    }
                }
                Event::Determination { listing, .. } | Event::SettlementFinalized { listing } => {
                    self.repriced |= self.challenged.contains(&scoped_key(listing.id()));
                    fixes.insert(scoped_key(listing.id()));
                }
                Event::VenueTermDeclared(term) => {
                    term_origins.insert(term.origin.as_str());
                    self.repriced |= !self.challenged.is_empty();
                }
                Event::BookSnapshot { listing, .. } | Event::BookUpdates { listing, .. } => {
                    self.repriced |= self.challenged.contains(&scoped_key(listing.id()));
                }
                Event::AccountTerms { .. }
                | Event::AccountLifecycle { .. }
                | Event::TradePrint { .. }
                | Event::RfqSignal { .. }
                | Event::StreamTick { .. }
                | Event::OfficialRelease { .. }
                | Event::LifecycleSignal { .. }
                | Event::ClockReading { .. }
                | Event::BalanceAttested { .. }
                | Event::PositionAttested { .. }
                | Event::CashPosting { .. }
                | Event::AccountEvidence { .. }
                | Event::PositionEvidence { .. }
                | Event::HistoryWindow { .. }
                | Event::Fill { .. }
                | Event::OrderState { .. }
                | Event::AccountSourceServed { .. }
                | Event::Maintenance { .. }
                | Event::WordStated { .. }
                | Event::OrderSubmitted { .. }
                | Event::OrderDispatched { .. }
                | Event::ForecastIssued { .. } => {
                    self.repriced |= !self.challenged.is_empty() && event.is_permanent();
                }
            }
        }
        // A replacement can change the scope itself, including removing a
        // rule from an existing member. Revisit the affected origins once
        // per declaration receipt, even when no document bytes changed.
        if !term_origins.is_empty() {
            roots.extend(
                view.resolved_listings()
                    .filter(|l| term_origins.iter().any(|origin| l.belongs_to(origin)))
                    .map(|l| l.agreement),
            );
        }
        // Freeze the full previous panel before installing *any* graph,
        // observation or changed term from the determining receipt.
        self.feedback
            .advance(view, step.cut, &fixes, &step.events, &self.by_series, |k| {
                let s = self.states.get(k)?;
                Some((s.basis.series.as_ref()?, s.challenges.as_slice()))
            });
        let mut changed = BTreeSet::new();
        let valuation = Arc::make_mut(&mut self.valuation);
        if !roots.is_empty() || !sources.is_empty() {
            let delta = valuation.public.refresh(
                view,
                &self.corpus,
                &roots,
                &sources.into_iter().collect::<Vec<_>>(),
            )?;
            changed.extend(
                delta
                    .updated
                    .iter()
                    .chain(&delta.retired)
                    .chain(delta.faults.keys())
                    .cloned(),
            );
            valuation.apply(delta);
        }
        valuation.cut = view.cut_u64();
        let mut touched = changed.clone();
        let mut ports = BTreeSet::new();
        for k in &changed {
            if let Some(s) = self.states.get(k).and_then(|s| s.basis.series.as_ref()) {
                if let Some(keys) = self.by_series.get_mut(s) {
                    keys.remove(k);
                    if keys.is_empty() {
                        self.by_series.remove(s);
                    }
                }
            }
            if let Some(s) = self.valuation.basis(k).and_then(|b| b.series.as_ref()) {
                self.by_series
                    .entry(s.clone())
                    .or_default()
                    .insert(k.clone());
            }
        }
        for bulletin in &step.bulletins {
            for series in self.publications.observe(bulletin) {
                // Resolve the reverse relation too: the primary row may
                // have arrived before a notice using its other identifier.
                for row in view.observations(&series) {
                    for name in row.series_keys() {
                        touched.extend(self.by_series.get(name).into_iter().flatten().cloned());
                    }
                }
            }
        }
        for o in &step.observations {
            for key in o.series_keys() {
                touched.extend(self.by_series.get(key).into_iter().flatten().cloned());
            }
        }
        for k in changed.union(&fixes) {
            let old = self.states.get(k).and_then(|s| s.basis.reported.as_ref());
            let new = self
                .valuation
                .basis(k)
                .filter(|b| b.series.is_none())
                .and_then(|b| b.reported.as_ref());
            if old != new || fixes.contains(k) {
                if let Some(p) = old {
                    if let Some(rows) = self.reports.get_mut(p) {
                        if rows.remove(k).is_some() {
                            ports.insert(p.clone());
                        }
                        if rows.is_empty() {
                            self.reports.remove(p);
                        }
                    }
                }
            }
            if let (Some(port), Some(fix)) = (new, view.payout_fixes().get(k)) {
                if fixes.contains(k) && !fix.disputed && !fix.preliminary {
                    if let Some(q) = fix
                        .stated_underlying
                        .as_ref()
                        .and_then(|v| v.value.as_ref())
                    {
                        self.reports
                            .entry(port.clone())
                            .or_default()
                            .insert(k.clone(), (step.cut, q.clone()));
                        ports.insert(port.clone());
                    }
                }
            }
        }
        for port in ports {
            touched.extend(self.valuation.affected(&port).cloned());
        }
        for k in touched {
            let after = self.project(&k, view, changed.contains(&k)).map(Arc::new);
            let before = self.states.get(&k);
            if before == after.as_ref() {
                continue;
            }
            self.repriced |= self.challenged.remove(&k);
            if after
                .as_ref()
                .is_some_and(|s| s.challenges.iter().any(Change::material))
            {
                self.challenged.insert(k.clone());
                self.repriced = true;
            }
            self.feedback.replace(
                &k,
                match before {
                    Some(s) => &s.challenges,
                    None => &[],
                },
                match &after {
                    Some(s) => &s.challenges,
                    None => &[],
                },
            );
            let before = match &after {
                Some(s) => self.states.insert(k.clone(), s.clone()),
                None => self.states.remove(&k),
            };
            self.revisions.push(Revision {
                cut: self.cut(),
                claim: k,
                before,
                after,
            });
        }
        Ok(())
    }
}

/// Alternative marks for the same proposed order. These are neither
/// additive across shared depth nor a certificate of execution or release.
#[derive(Default)]
pub struct Marks {
    pub portfolios: Vec<serde_json::Value>,
    pub no_graph: usize,
    pub no_observation: usize,
    pub excluded: BTreeMap<String, usize>,
    pub conditional: Vec<Impact>,
    pub revisions: Vec<OrderChange>,
}
/// Re-evaluate the same complete order in each alternative. An inactive
/// antecedent removes a mark. It never implies a free or losing claim.
pub struct OrderChange {
    pub order: String,
    pub change: Change,
    pub original: Result<Impact, String>,
    pub revised: Result<Impact, String>,
}
pub struct Impact {
    pub proposal: super::SelectedOrder,
    pub conditional_award: reading::formula::FlowKey,
    pub after_debit: Q,
    pub state: Arc<State>,
}
fn award_impact(
    order: &super::NativeOrder,
    asset: &exact::name::Asset,
    s: &Arc<State>,
    alternatives: &[Awards],
) -> Result<Impact, String> {
    if !order.terms.is_binary || !s.errors.is_empty() {
        return Err("unresolved observation or price basis".into());
    }
    let [effects] = alternatives else {
        return Err("competing award vectors".into());
    };
    if effects.len() != 1 {
        return Err("no unique active obligation".into());
    }
    let (key, payment) = effects
        .first_key_value()
        .ok_or("missing active obligation")?;
    if key.asset != scoped_key(asset.id()) || payment != order.terms.binary_unit()? {
        return Err("different payable or asset".into());
    }
    // Compare a single native proposal at the same quote, quantity and fee
    // basis as the economic compiler. Hold gets no synthetic proceeds.
    let qty = super::on_grid(
        &super::sum(order.levels.iter().map(|l| l.capacity.clone())),
        &order.terms.least_fill,
    );
    let proposal = super::evaluate_order(order, &qty)?.ok_or("no whole native lot")?;
    let claim = super::checked(exact::conservation::funded_binary_claim(
        order.side,
        &qty,
        order.terms.binary_unit()?,
    ))?;
    let after_debit = exact::conservation::claim_value(&claim, payment).sub(&proposal.worst_debit);
    Ok(Impact {
        proposal,
        conditional_award: key.clone(),
        after_debit,
        state: s.clone(),
    })
}
