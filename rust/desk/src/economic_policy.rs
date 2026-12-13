//! The production selector consumes an authenticated issuance *inside* the
//! evidence prefix. The static book optimization and the conditional forecast
//! remain diagnostics. Only a separately verified, funded whole program is a
//! possible activation. Every replay re-runs this selection, including hold.
#[path="economic_choice.rs"]
pub(crate) mod choice;
#[path="economic_group.rs"]
pub(super) mod group;
#[path="economic_evidence.rs"]
mod diagnosis;
use super::{
    checked, compile_routes, qs, release, scoped_decision, verify_used_liquidity, EconomicDecision,
    EconomicInput, NativeOrder, SelectedOrder,
};
use crate::execution::Feedback;
use crate::settlement::{
    arm::{Citation, Issuances, PublicArm},
    journal::Journal,
    response::{self, Responses},
    support,
};
use crate::settlement::{journal::EconomicCursor, response::transport::Panel};
use exact::conservation::sum_postings;
use exact::num::{Cmp, Q};
use exact::schema::Side;
use intake::{
    admission::{self, Certificate},
    execution::{DecisionKey, Leg, Manifest},
};
use reading::corpus::Corpus;
use serde_json::{json, Value};
use std::sync::Arc;
use tape::blob::sha256_bytes;
use view::{scoped_key, View};

/// One immutable source job regardless of the number of cited endpoints.
/// Only the registered addresses and one compiler input are outstanding;
/// queued work refers to the retained publication, never another byte copy.
type CitationKey = (String, Vec<u8>, String, String, Option<view::terms::CellRange>);
type Results = std::collections::BTreeMap<CitationKey, Result<Value, String>>;
type Requests = std::collections::BTreeMap<CitationKey, view::TermCitation>;
// Cache only positive immutable endpoint proofs. The view still has to
// supply the same current, retained publication for every citation. The
// asynchronous compiler warms this set before live admission; cold issuance
// and replay use the identical compiler even without a custody worker.
static LOCATED: std::sync::RwLock<std::collections::BTreeSet<CitationKey>> =
    std::sync::RwLock::new(std::collections::BTreeSet::new());
struct Job {
    version: exact::schema::SourceVersion,
    bytes: Arc<[u8]>,
    expected: Requests,
}
impl Job {
    fn compile(self) -> Results {
        use reading::{corpus::Document, source_text::SourceText};
        let Self {
            version,
            bytes,
            expected,
        } = self;
        let doc = Document::of(version, bytes).map_err(|e| e.to_string());
        let mut done = Results::new();
        let compiled = doc
            .as_ref()
            .map_err(Clone::clone)
            .and_then(|d| SourceText::read(d).map_err(|e| e.to_string()));
        for (key, c) in expected {
            let address = compiled.as_ref().map_err(Clone::clone).and_then(|text| {
                let [from, through] = text.quoted_passages(&c).map_err(|e| e.to_string())?;
                Ok(json!([
                    reading::prefill::address(&from).map_err(|e| e.to_string())?,
                    reading::prefill::address(&through).map_err(|e| e.to_string())?
                ]))
            });
            done.insert(key, address);
        }
        if let Ok(mut cache)=LOCATED.write(){
            cache.extend(done.iter().filter(|(_,v)|v.is_ok()).map(|(k,_)|k.clone()));
        }
        done
    }
}

pub(super) fn current_contract(view:&View,term:&view::VenueTermRecord)->Result<(),String>{
    if term.provenance.is_empty(){return Err("contract has no citations".into());}
    let mut jobs=std::collections::BTreeMap::new();
    for c in &term.provenance {
        let r=view.term_publication(c).ok_or_else(||format!("unbound contract publication {}/{}",term.id,c.doc_key))?;
        let key=Publications::key(c);
        if LOCATED.read().map_err(|_|"contract citation cache")?.contains(&key){continue;}
        let bytes=r.body.as_ref().ok_or("missing contract publication bytes")?.bytes();
        jobs.entry((key.0.clone(),key.1.clone())).or_insert_with(||Job{
            version:r.version.clone(),bytes:Arc::from(bytes),expected:Requests::new()
        }).expected.insert(key,c.clone());
    }
    for job in jobs.into_values(){
        for ((name,_,from,through,_),result) in job.compile(){
            result.map_err(|e|format!("contract {} {name} {from:?}..{through:?}: {e}",term.id))?;
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn contract_uses_all_current_publication_layers()->Result<(),String>{
    let mut fold=intake::Fold::new();
    fold.load_default_venue_terms().map_err(|e|format!("{e:?}"))?;
    let v=fold.view();
    let term=v.venue_terms().get(&("ibkr".to_owned(),"ibkr.forecastex_contract_spec".to_owned())).ok_or("missing specification")?;
    current_contract(v,term)?;
    let mut changed=term.clone();
    changed.provenance[1].through="not the published upper price".into();
    assert!(current_contract(v,&changed).is_err());
    Ok(())
}

struct Compiler {
    work: std::sync::mpsc::SyncSender<Job>,
    results: std::sync::mpsc::Receiver<Results>,
}
impl Compiler {
    fn start() -> Result<Self, String> {
        let (work, jobs) = std::sync::mpsc::sync_channel::<Job>(1);
        let (tx, results) = std::sync::mpsc::sync_channel(1);
        std::thread::Builder::new()
            .name("funding-publications".into())
            .spawn(move || {
                for job in jobs {
                    if tx.send(job.compile()).is_err() {
                        break;
                    }
                }
            })
            .map_err(|e| e.to_string())?;
        Ok(Self { work, results })
    }
}

#[derive(Default)]
pub(crate) struct Publications {
    addresses: Arc<Results>,
    queued: std::collections::BTreeMap<(String, Vec<u8>), Requests>,
    active: std::collections::BTreeSet<CitationKey>,
    compiler: Option<Compiler>,
}
impl Publications {
    /// Only immutable compiler output may be shared between cursors in this
    /// process. A lookup still requires the matching declaration and live
    /// revision at that cursor's own cut. The pinned worker has its own cache.
    pub(crate) fn reuse(&mut self, source: &Self) {
        self.addresses = Arc::clone(&source.addresses);
    }
    fn key(c: &view::TermCitation) -> CitationKey {
        (
            c.doc_key.clone(),
            c.sha256.bytes().to_vec(),
            c.from.clone(),
            c.through.clone(),
            c.cells.clone(),
        )
    }
    pub fn observe(&mut self, view: &View, events: &[view::Event]) -> Result<(), String> {
        let mut register = |c: &view::TermCitation| {
            let key = Self::key(c);
            if !self.addresses.contains_key(&key)
                && !self.active.contains(&key)
                && view.term_publication(c).is_some()
            {
                self.queued
                    .entry((key.0.clone(), key.1.clone()))
                    .or_default()
                    .insert(key, c.clone());
            }
        };
        for ev in events {
            if let view::Event::VenueTermDeclared(t) = ev {
                for c in &t.provenance {
                    register(c);
                }
            }
            if let view::Event::SourceServed { source, digest, .. } = ev {
                if source.id().registry() != b"governing-document" {
                    continue;
                }
                for c in view.venue_terms().values().flat_map(|t| &t.provenance) {
                    if c.doc_key.as_bytes() == source.id().code() && c.sha256 == *digest {
                        register(c);
                    }
                }
            }
        }
        self.advance(view, false)?;
        Ok(())
    }
    /// Cold replay may wait at its own decision barrier. A live input never
    /// waits on the compiler, including during a publication amendment.
    pub fn advance(&mut self, view: &View, wait: bool) -> Result<bool, String> {
        use std::sync::mpsc::TryRecvError;
        loop {
            if !self.active.is_empty() {
                let rx = &self.compiler.as_ref().ok_or("no active compiler")?.results;
                let result = if wait {
                    rx.recv().map_err(|_| "funding compiler stopped")?
                } else {
                    match rx.try_recv() {
                        Ok(row) => row,
                        Err(TryRecvError::Empty) => return Ok(false),
                        Err(TryRecvError::Disconnected) => {
                            return Err("funding compiler stopped".into())
                        }
                    }
                };
                if !self.active.iter().eq(result.keys()) {
                    return Err("foreign compiler result".into());
                }
                self.active.clear();
                Arc::make_mut(&mut self.addresses).extend(result);
            }
            let Some((_, expected)) = self.queued.pop_first() else {
                return Ok(true);
            };
            let c = expected.values().next().ok_or("empty source assignment")?;
            // Superseded before the worker was free. A return to this version
            // triggers a fresh registration; no obsolete proof permits spending.
            let Some(r) = view.term_publication(c) else {
                continue;
            };
            let body = r.body.as_ref().ok_or("missing retained publication")?;
            if self.compiler.is_none() {
                self.compiler = Some(Compiler::start()?);
            }
            self.active.extend(expected.keys().cloned());
            self.compiler
                .as_ref()
                .ok_or("no compiler")?
                .work
                .try_send(Job {
                    version: r.version.clone(),
                    bytes: Arc::from(body.bytes()),
                    expected,
                })
                .map_err(|_| "compiler refused publication")?;
            if !wait {
                return Ok(false);
            }
        }
    }
    /// Only an actually queued publisher can block. A declaration with no
    /// publication is a source refusal, not an instruction to spin forever.
    pub(crate) fn waiting(&self,view:&View,origin:&str,id:&str)->bool{
        view.venue_terms().get(&(origin.to_owned(),id.to_owned())).is_some_and(|term|term.provenance.iter().any(|c|{
            let key=Self::key(c);
            !self.addresses.contains_key(&key) && view.term_publication(c).is_some() && (self.active.contains(&key) || self.queued.get(&(key.0.clone(),key.1.clone())).is_some_and(|q|q.contains_key(&key)))
        }))
    }
    fn funding(&self, view: &View, origin: &str, ids: &[String]) -> Result<Vec<Value>, String> {
        ids.iter()
            .map(|id| {
                let term = view
                    .venue_terms()
                    .get(&(origin.to_owned(), id.clone()))
                    .ok_or("missing current term")?;
                let mut spans = Vec::new();
                for c in &term.provenance {
                    let revision = view.term_publication(c).ok_or_else(|| {
                        format!("unbound publication {origin}/{id}/{}", c.doc_key)
                    })?;
                    let pair = self
                        .addresses
                        .get(&Self::key(c))
                        .ok_or("no compiled citation")?
                        .as_ref()
                        .map_err(|e| {
                            format!("unresolved citation {origin}/{id}/{}: {e}", c.doc_key)
                        })?;
                    spans.push(json!([revision.observed_cut, pair]));
                }
                if spans.is_empty() {
                    return Err("empty funding provenance".to_owned());
                }
                Ok(json!([id, spans]))
            })
            .collect()
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Epoch {
    pub run_seq: u64,
    pub run_id: u64,
    pub word_seq: u64,
}

/// Bind the entire observed prefix of a specific native instruction.
/// Reports can arrive before the desk can attribute them to this leg.
/// Feedback checks both times at the same exclusive cut as the successor.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(transparent)]
pub(crate) struct Predecessor(admission::cancel::Predecessor);

impl Predecessor {
    pub(crate) fn at(
        feedback: &Feedback,
        decision: &DecisionKey,
        leg: usize,
        cut: u64,
    ) -> Result<Self, String> {
        let reports = feedback.reports(decision, leg, cut)?;
        if reports.is_empty()
            || decision.cut > decision.seq
            || reports[0] <= decision.seq
            || reports.last().is_some_and(|&seq| seq >= cut)
            || reports.windows(2).any(|w| w[0] >= w[1])
        {
            return Err("predecessor reports outside physical decision order".into());
        }
        Ok(Self(admission::cancel::Predecessor {
            decision: decision.clone(),
            leg,
            reports,
            cut,
        }))
    }
}

/// Addresses are scoped by the selected leg's origin, account and listing.
/// The new cancellation request has its own prefix/ordinal. The predecessor
/// names the original instruction and every observed report about it.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum ImmediateCommand {
    Submit,
    Cancel(Box<admission::cancel::Cancellation>),
}

#[path="economic_successor.rs"]
pub(crate) mod successor;

pub(crate) struct Activation {
    pub input: Arc<EconomicInput>,
    pub arm: PublicArm,
    pub treatment: [u8; 32],
    pub manifest: Manifest,
    pub certificate: Certificate,
    pub commands: Vec<ImmediateCommand>,
    pub program: usize,
    pub identified: Arc<support::Identified>,
    continuation: Option<Arc<release::continuation::Selection>>,
    recourse: Option<successor::Price>,
    pub prefix: Value,
    funding_passages: Vec<Vec<Value>>,
}
impl Activation {
    fn window(&self, view: &View, clock: tape::clock::Stamp) -> Result<release::continuation::Window, String> {
        let transfer = &self.identified.transport;
        let elapsed = clock.monotonic_ns.checked_sub(transfer.start)
            .ok_or("noncausal opening clock")?;
        let latest = clock.wall_ns.checked_add(view.clock_uncertainty_ns()
            .ok_or("missing clock uncertainty")?).ok_or("wall clock overflow")?;
        let remaining = self.certificate.sources.issues.iter().map(|i| i.before_ns).min()
            .ok_or("unregistered successor")?.checked_sub(latest)
            .ok_or("successor registration elapsed")?;
        let expires = elapsed.checked_add(remaining).ok_or("successor lease overflow")?
            .min(transfer.horizon);
        Ok(release::continuation::Window { elapsed, expires })
    }

    pub(crate) fn verify_policy(&self, source:&release::Valuation, view: &View, clock: tape::clock::Stamp) -> Result<(),String> {
        let program = source.program(self.program)?;
        if self.commands.len() != program.instructions.len()
            || !self.commands.iter().all(|cmd| matches!(cmd, ImmediateCommand::Submit)) {
            return Err("command roster differs from opening submission".into());
        }
        if let Some(selection) = &self.continuation {
            selection.check(source, self.program, &self.identified.bound, self.window(view, clock)?)?;
        }
        Ok(())
    }

    pub(super) fn successor_policy(&self) -> Option<&proposer::growth::sequence::CausalPlan> {
        self.continuation.as_ref().map(|selection| &selection.plan)
    }

    pub fn receipt(&self) -> Value {
        let mut row = json!({"scope":"whole basket, common native horizon","treatment":self.treatment,"arm":self.arm.id(),"program":self.program,"commands":self.commands,"outer":self.identified.receipt(),"cash_prefix":self.prefix,"funding_passages":self.funding_passages});
        if let Some(tree) = &self.continuation {
            row["continuation"] = tree.receipt();
            row["selected_root"] = json!(self.successor_policy().map(|p| p.first));
        }
        if let Some(price)=&self.recourse {
            row["scope"]=json!("continuation of a committed intervention, no additional trial");
            row["incremental_rate"]=json!({"lower":qs(&price.lower),"upper":qs(&price.upper),
                "remaining_seconds":qs(&price.elapsed)});
        }
        row
    }
}

/// The entire limit quantity can execute, but only displayed contra levels at
/// or inside the limit consume observed resources. In particular a resting
/// order is not a sweep at the opposite quote, or an entitlement to a fill.
fn selected(n: &NativeOrder, i: &release::Instruction, ids: &[String]) -> Result<SelectedOrder, String> {
    let super::Displayed { fills, route_uses, .. } = n.displayed(&i.quantity, Some(&i.limit))?;
    let fee = if fills.is_empty() {
        Q::zero()
    } else {
        sum_postings(&super::evaluate_order_fees(&n.terms, &fills)?)
    };
    Ok(SelectedOrder {
        id: n.id.clone(),
        origin: n.origin.clone(),
        account: n.account.clone(),
        listing: n.listing.clone(),
        side: n.side,
        quantity: i.quantity.clone(),
        limit_price: i.limit.clone(),
        gross_fee: fee,
        rebate: Q::zero(),
        fee_and_slippage_bound: i.maximum_debit.clone(),
        worst_debit: i.maximum_debit.clone(),
        route_uses,
        provenance: n.provenance_for(ids),
    })
}

fn native_order<'a>(input: &'a EconomicInput, i: &release::Instruction) -> Result<&'a NativeOrder, String> {
    input.orders.iter().find(|o| {
        o.id == i.native_id && o.origin == i.origin && o.pool_id == i.pool_id
            && o.account == i.account && scoped_key(o.listing.id()) == i.listing
    }).ok_or_else(||"unbound native leg".into())
}

/// The exact same population key is computed for valuation and durable
/// approval. Account assignments are checked, not included in this key.
/// Never convert a keeper credit for another order into a training label.
fn treatment(
    view: &View,
    input: &EconomicInput,
    r: &Responses<'_>,
    program: &release::Program,
    transport: &response::transport::Transport,
) -> Result<[u8; 32], String> {
    let domain = &r.assessment().issue().manifest.domain;
    let orders = program.instructions.iter().map(|i| {
        let n = native_order(input, i)?;
        let ids = super::funding_terms(&n.terms, admission::LimitMode::parse(&i.condition)?)?;
        Ok::<_, String>((&n.origin, ids))
    }).collect::<Result<Vec<_>, _>>()?;
    let rules = orders.iter().map(|(origin, ids)| {
        (origin, super::rule_references(origin, ids))
    }).collect::<Vec<_>>();
    let key = sha256_bytes(&serde_json::to_vec(&(
        "full basket spendable at horizon", transport.treatment, rules,
        domain.factors.iter().map(|f| &f.asset).collect::<Vec<_>>(),
    )).map_err(|e|e.to_string())?);
    if r.transfer.as_ref().is_none_or(|t|t.paid_drift.is_none()) {
        return Ok(key);
    }
    // Bind even non-sweep ranks to their public ticket coordinates and
    // source revisions. Receipt numbers and private balances are not terms.
    let terms = orders.iter().map(|(origin, ids)| super::rule_sources(view, origin, ids)).collect::<Vec<_>>();
    if terms.iter().zip(&orders).any(|(t, (_, ids))| t.is_empty() || t.len() != ids.len()) {
        return Err("incomplete paid-treatment source identity".into());
    }
    let legs = program.instructions.iter().map(|i| (
        &i.origin, &i.listing, i.buy, qs(&i.quantity), qs(&i.limit), &i.condition, i.reduce_only,
    )).collect::<Vec<_>>();
    Ok(sha256_bytes(&serde_json::to_vec(&(
        "same-treatment whole recovery v1",key,domain,terms,legs,transport.horizon,
    )).map_err(|e|e.to_string())?))
}

fn activation(
    view: &View,
    input: &Arc<EconomicInput>,
    e: &Evidence<'_>,
    r: &Responses<'_>,
    p: &release::Valuation,
    identified: support::Identified,
    (index,report,arm,sources): (usize,&mut Value,PublicArm,admission::Sources),
) -> Result<(Activation, Vec<SelectedOrder>), String> {
    let clock = e.clock.ok_or("no physical decision clock")?;
    let issue = r.assessment().issue();
    let m = &issue.manifest;
    let choice = p.program(index)?;
    if choice.instructions.is_empty()
        || issue.seq >= input.cut
        || m.cut > issue.seq
        || e.epoch.is_some_and(|epoch|epoch.word_seq >= input.cut)
    {
        return Err("invalid activation epoch".into());
    }
    let grant_end = sources.issues.iter().fold(identified.transport.wall_end, |t,i| t.min(i.before_ns));
    let horizon = identified
        .transport
        .start
        .checked_add(identified.transport.horizon)
        .ok_or("horizon overflow")?;
    if clock.monotonic_ns >= identified.transport.deadline || clock.monotonic_ns >= horizon {
        return Err("transport lease elapsed".into());
    }
    let valid_before_wall_ns = grant_end.min(m.close_wall_ns).min(
        m.observation
            .as_ref()
            .ok_or("no protocol deadline")?
            .before_ns,
    );
    let latest = clock
        .wall_ns
        .checked_add(
            view.clock_uncertainty_ns()
                .ok_or("missing clock uncertainty")?,
        )
        .ok_or("clock overflow")?;
    let remaining = valid_before_wall_ns
        .checked_sub(latest)
        .filter(|t| *t > 0)
        .ok_or("expired activation")?;
    let deadline = clock
        .monotonic_ns
        .checked_add(remaining)
        .ok_or("lease overflow")?
        .min(identified.transport.deadline);
    let prefix = sources.prefix(e.run, e.epoch.map(|epoch|epoch.word_seq), input.cut)?;
    let raw = release::Valuation::encode(input, view, choice, &prefix, deadline)?;
    let mut legs = Vec::new();
    let mut books = Vec::new();
    let mut term_ids = Vec::new();
    let mut funding_passages = Vec::new();
    let mut wires = Vec::new();
    let mut orders = Vec::new();
    for (i, w) in choice.instructions.iter().zip(raw) {
        let n = native_order(input, i)?;
        if i.book_seq.is_some_and(|b| b != n.provenance.cut) {
            return Err("retired book version".into());
        }
        let mut ids = super::funding_terms(&n.terms, admission::LimitMode::parse(&i.condition)?)?;
        let amount = selected(n, i, &ids)?;
        let pool = input
            .pools
            .iter()
            .find(|pool| pool.id == n.pool_id)
            .ok_or("foreign native pool")?;
        if pool.evidence["capital_environment"] != "production"
            || view.has_client_order_id(&n.origin, &n.account, &format!("{prefix}-{}", legs.len()))
        {
            return Err("non-production or repeated native identity".into());
        }
        legs.push(Leg {
            id: n.id.clone(),
            origin: n.origin.clone(),
            account: n.account.clone(),
            wire_sha256: sha256_bytes(&w),
        });
        books.push(n.provenance.cut);
        term_ids.push(ids.clone());
        if let Some(binding)=view.shared_book_mirror_binding(&n.origin,&n.listing,&view.current_utc().ok_or("missing clock")?).map_err(|_|"invalid mirror binding")? {
            if !ids.contains(&binding.term.id){ids.push(binding.term.id);}
        }
        funding_passages.push(e.publications.funding(view, &n.origin, &ids)?);
        wires.push(serde_json::from_slice(&w).map_err(|e| e.to_string())?);
        orders.push(amount);
    }
    let resources = verify_used_liquidity(
        input,
        &orders
            .iter()
            .flat_map(|o| o.route_uses.clone())
            .collect::<Vec<_>>(),
    )?;
    if resources != choice.resources {
        return Err("program did not reserve the same routes".into());
    }
    let requirement = &identified.economics.prefix;
    let prefix_proof = json!({"log_terms":identified.envelope.query().terms,"peak_cash_draw":qs(&requirement.cash_draw),"unit":requirement.unit,"reserve":requirement.reserve.iter().map(qs).collect::<Vec<_>>(),"paths":requirement.paths.iter().map(|path|path.iter().map(|r|json!([r.pool_id,qs(&r.required),qs(&r.peak_draw),r.binding_prefix,r.draw_prefix])).collect::<Vec<_>>()).collect::<Vec<_>>()});
    if !identified.beats_hold() {
        return Err("nonpositive absolute or paired log growth".into());
    }
    let manifest = Manifest {
        schema: 1,
        prefix,
        deadline_monotonic_ns: deadline,
        legs,
    };
    let asset=&input.pools.iter().find(|pool|pool.id==choice.instructions[0].pool_id).ok_or("missing price unit")?.asset;
    if scoped_key(asset.id()) != p.unit
        || input.authorized_loss_asset.as_ref().is_some_and(|mandate| mandate != asset) {
        return Err("no funded conversion from this path to the mandate asset".into());
    }
    let (principal,loss)=admission::requirements(view,&manifest,admission::Market{asset,evidence_cut:m.cut,valid_before_wall_ns,wires:&wires,books:&books,term_ids:&term_ids})?;
    report["treatment_feedback"]=e.feedback.evaluate(arm.id(),input.cut,&identified.transport.alpha)?;
    // No fake word or bearer certificate in the read-only result.
    report["native_requirements"]=json!({"asset":scoped_key(asset.id()),"principal":qs(&principal),"worst_loss":qs(&loss),"deadline_monotonic_ns":deadline,"physical_books":books,"leg_digests":manifest.legs.iter().map(|l|l.wire_sha256).collect::<Vec<_>>()});
    let obs=m.observation.as_ref().ok_or("missing plan")?;
    if e.pinned_at.is_none_or(|s|s>=m.cut) || e.pins.binary_search(&obs.plan_sha256).is_err(){return Err("model not registered before forecast".into());}
    let epoch=e.epoch.ok_or("no armed verifier in this run")?;
    let certificate = Certificate {
        schema: 2,
        run_seq: epoch.run_seq,
        run_id: epoch.run_id,
        word_seq: epoch.word_seq,
        funding_basis_sha256: admission::funding_basis_sha256(view, asset)?,
        sources,
        lower: qs(&identified.bound.positive_lower),
        relative_lower: qs(&identified.bound.relative_lower),
        wires,
        books,
        term_ids,
        valid_before_wall_ns,
    };
    admission::check_choice(view, &manifest, &json!(certificate))?;
    let treatment = treatment(view, input, r, choice, &identified.transport)?;
    Ok((
        Activation {
            input:Arc::clone(input),
            arm,
            treatment,
            manifest,
            certificate,
            commands: vec![ImmediateCommand::Submit; choice.instructions.len()],
            program: index,
            identified:Arc::new(identified),
            continuation: None,
            recourse: None,
            prefix: prefix_proof,
            funding_passages,
        },
        orders,
    ))
}

pub(crate) struct Evidence<'a> {
    pub run: Option<u64>,
    pub epoch: Option<Epoch>,
    pub clock: Option<tape::clock::Stamp>,
    pub pins: &'a [[u8; 32]],
    pub pinned_at: Option<u64>,
    pub panel: &'a Panel,
    pub feedback: &'a Feedback,
    pub publications: &'a Publications,
}

/// Retain every candidate, including losses and rejected allocations. A failed
/// native allocation never aborts consideration of another funded alternative.
pub(crate) fn select(
    view: &View,
    journal: &Journal,
    cursor: &mut EconomicCursor,
    e: Evidence<'_>,
) -> Result<(Option<EconomicDecision>, Vec<Value>), String> {
    let cut = view.cut_u64();
    if journal.desk().view().cut_u64() != cut {
        return Err("issued and native cuts differ".into());
    }
    let at = view.current_utc().ok_or("missing policy clock")?;
    let blobs = journal.desk().blob_store();
    let corpus = Corpus::from_view_with_loader(view, |id| blobs.get_verified(id))?;
    let mut report = Vec::new();
    let mut recommendation:Option<(Q,Value)>=None;
    let mut winner = choice::Search::default();
    let mut indices: Vec<_> = journal
        .entries()
        .iter()
        .enumerate()
        .filter(|(_, x)| x.issue.manifest.observation.is_some())
        .collect();
    indices.sort_by_key(|(_, x)| (x.issue.manifest.cut, x.issue.seq));
    let clock=e.clock.ok_or("missing physical clock")?;
    let wall=clock.wall_ns;
    let mut claims = std::collections::BTreeMap::new();
    for (_, entry) in &indices {
        let m = &entry.issue.manifest;
        let Some(obs) = &m.observation else { continue };
        if wall >= obs.before_ns.min(m.close_wall_ns) { continue; }
        if let Some(menu) = &obs.menu {
            claims.extend(menu.members(&m.domain).map(|id| (scoped_key(id.id()), id)));
        } else {
            claims.extend(m.domain.claims().map(|id| (scoped_key(id.id()), id)));
        }
    }
    let input=Arc::new(compile_routes(view,&corpus,&at,Some(&claims)));
    successor::consider(view,&input,&e,clock,&mut winner,&mut report);
    let mut funding=None;
    let mut issuances = Issuances::default();
    for (n, entry) in indices {
        let issue = &entry.issue;
        let obs = issue
            .manifest
            .observation
            .as_ref()
            .ok_or("unregistered issue")?;
        if issue.seq >= cut {
            return Err("issue outside decision".into());
        }
        let mut row = json!({"issue":issue.seq,"source":issue.manifest_sha256,"evidence_cut":issue.manifest.cut,"decision_cut":cut});
        if wall >= obs.before_ns.min(issue.manifest.close_wall_ns)
        {
            row["refused"] = json!("activation window closed");
            report.push(row);
            continue;
        }
        row["keeper"]=json!(funding.get_or_insert_with(||admission::FundingEvidence::at(view)).counts(&issue.manifest.domain));
        // A retired entry carries an authenticated score, not a new
        // execution law. Re-open only the cited bytes to recover the
        // instruction and clock for a physical comparison.
        if let Some(menu) = &obs.menu {
            row["public_population"]=json!({"members":menu.members(&issue.manifest.domain).count(),"market_alternatives":menu.alternatives.len(),"refusals":menu.refusals});
            if let Some(slot) = menu.residual_grade {
                row["public_population"]["residual_grade"] = json!(slot);
                row["public_population"]["residual_cash"] =
                    json!("full per-claim support, adverse to the act and favorable to holding");
            }
            if entry.program.is_none() || menu.residual_grade.is_some() {
                let display = || {
                    let archived;
                    let program = match &entry.program {
                        Some(p) => p,
                        None => {
                            let bytes = blobs.get_verified(&obs.plan_sha256).map_err(|e| e.to_string())?;
                            if u64::try_from(bytes.len()).map_err(|_| "archive byte count")? != obs.plan_bytes {
                                return Err("archived plan byte count changed".into());
                            }
                            archived = crate::settlement::observation::Program::parse(&bytes)?;
                            &archived
                        }
                    };
                    group::screen(
                        view, &issue.manifest.domain, menu,
                        program.registration()?.ok_or("missing registered order conditions")?,
                        program.recovery_terms()?,
                    )
                };
                row["displayed"] = match display() {
                    Ok(alternatives) => alternatives,
                    Err(reason) => json!({"requires":reason}),
                };
            }
        }
        if entry.program.is_none() {
            row["refused"] = json!("retired score lacks a current intervention and release law");
            report.push(row);
            continue;
        }
        let mut coverage=Ok(());
        let result=cursor.with_issue(journal,n,|checked|->Result<(),String>{
            let (assessment,_)=checked?;
            let program = entry.program.as_ref().ok_or("missing verified observation program")?;
            program.recheck_publication(view,&issue.manifest)?;
            if let Some(menu)=&obs.menu {
                row["public_population"]["settled_stakes"]=json!(assessment.survivors().iter().map(|h|h.settled_stakes).collect::<Vec<_>>());
                if menu.orders.is_empty(){return Err("settlement forecast only: no executable public roster".into());}
            }
            let registered=response::Registered::load(assessment)?.ok_or("no precommitted response")?;
            let r=registered.declared()?;
            let measure=|x:Result<Value,String>|match x{Ok(v)=>v,Err(error)=>json!({"measurement_error":error})};
            let domain=super::shadow::native_domain(view,&corpus,&issue.manifest.domain)?;
            if domain!=issue.manifest.domain {return Err("public payout support changed".into());}
            let contamination = program.contamination()?;
            let registration = program.registration()?;
            let registered_menu = obs.menu.as_ref().zip(registration);
            let native_menu = registered_menu.filter(|_| program.native_menu());
            let menu = native_menu.map(|(m, _)| m);
            let sweep = program.sweep();
            if let Some(m)=menu {
                if r.actions().len()!=m.alternatives.len()+1{return Err("incomplete native seed roster".into());}
            }
            issuances.register(view, &r, sweep)?;
            let locked = if sweep { choice::locked_witness(&r,e.feedback,e.panel)? } else { None };
            if let (Some((m, rule)), Some(witness), Some(terms)) = (native_menu, &locked, &r.transfer) {
                // This admissible completion applies identically to the
                // issued maxima and every implicit size. A funded ticket
                // cannot acquire a positive floor by changing its size.
                let mut family = super::surface::sweep_for(assessment.view(), view, &domain, m, rule, &terms.opportunity_cost, None)?;
                family["common_bound"] = witness.clone();
                row["family"] = family;
                row["break_even"] = json!({
                    "manifest":issue.manifest_sha256,"horizon_ns":r.horizon_ns,
                    "displacement":terms.opportunity_cost,
                    "limit_rule":"A buy of k lots needs spendable resale net of all charges above its exact limit principal plus displacement. For a sale the value forgone plus charges and displacement must be below its proceeds.",
                    "completion_rule":"Use joint mass of execution and spendable recovery at each credit threshold, including the all-unresolved path.",
                });
                let claims = domain.claims().count();
                if m.orders.iter().any(|o| o.claim < claims) {
                    row["break_even"]["cash_awards"] = measure(
                        super::surface::issued(view, &r, m, contamination.as_ref(), rule, true)
                    );
                }
                row["execution_support"]=witness.clone();
                row["refused"]=json!("no strict improvement over holding under the supported unresolved completion");
                return Ok(());
            }
            row["execution_support"]=measure(support::marginal_audit(&r));
            row["gross_perfect_information"]=measure(super::information::public_premium(&r));
            if let Some((m, rule)) = registered_menu {
                row["break_even"] = measure(super::surface::issued(view, &r, m, contamination.as_ref(), rule, false));
                if m.residual_grade.is_some() {
                    row["break_even"]["score_condition"] = json!("conditional on the scored endpoint, with full adverse support on the residual. Joint attainability requires the physical settlement image");
                }
            }
            let mut family = group::Family::new(assessment.view(), &domain, native_menu, r.transfer.is_some(), &mut row)?;
            if let Some(m)=menu {
                family.refresh(assessment.view(),view,&domain,m,&mut row)?;
                // No incumbent may survive an interrupted native traversal.
                coverage=Err("native family traversal interrupted".to_owned());
            }
            let ceiling = match native_menu.filter(|_| r.transfer.is_some()) {
                Some((m, rule)) => match choice::Ceiling::issued(&input, m, &domain, &r, rule) {
                    Ok(c) => Some(c),
                    Err(reason) => {
                        // Failure to certify a relaxation cannot delete any branch.
                        row["family"]["unpruned_reason"] = json!(reason);
                        None
                    }
                },
                None => None,
            };
            let mut seeds=Some(r);
            let mut alternatives=Vec::new();
            while let Some(batch)=family.next(|selected, optional, spans| match &ceiling {
                Some(c) => c.exclude(selected, optional, spans, &winner),
                None => Ok(None),
            })? {
            let (r,indices,quantities)=match batch {
                group::Batch::Declared=>(seeds.take().ok_or("duplicate declared portfolio")?,None,None),
                group::Batch::Joint(ids,amounts)=>{
                    let sizes=amounts.iter().map(qs).collect::<Vec<_>>();
                    match registered.joint(&ids,&amounts) {
                        Ok(r)=>(r,Some(ids),Some(sizes)),
                        Err(why)=>{alternatives.push(json!({"legs":ids,"quantities":sizes,"refused":why}));continue;}
                    }
                },
            };
            let population=match release::intervention_at(view,&input,&r){
                Ok(v)=>v,
                Err(why)=>{alternatives.push(json!({"legs":indices,"quantities":quantities,"refused":why}));continue;}
            };
            for refusal in population.excluded {
                let action=refusal.action;
                let legs=indices.as_ref().or_else(||menu.and_then(|m|action.checked_sub(1).and_then(|j|m.alternatives.get(j))));
                let amounts=r.actions()[action].legs.iter().map(|l|qs(&l.quantity)).collect::<Vec<_>>();
                alternatives.push(json!({"legs":legs,"quantities":amounts,"refused":refusal.reason,"component":refusal}));
            }
            let mut components = Vec::new();
            for member in population.alternatives {
            let intervention=Arc::new(member);
            let p=match &intervention.release {
                Ok(p)=>p,
                Err(why)=>{
                    for &action in &intervention.indices {
                        let basket = &r.actions()[action];
                        if basket.legs.is_empty() {continue;}
                        let legs=indices.as_ref().or_else(||menu.and_then(|m|action.checked_sub(1).and_then(|j|m.alternatives.get(j))));
                        let amounts=basket.legs.iter().map(|l|qs(&l.quantity)).collect::<Vec<_>>();
                        alternatives.push(json!({"legs":legs,"quantities":amounts,"unit":intervention.unit,"tag":basket.tag,"refused":why}));
                    }
                    continue;
                }
            };
            let mut detail = json!({"unit":p.unit});
            let causal = if p.allocations().any(|program|program.strategy.is_some()) {
                match p.causal(r.actions(), r.horizon_ns) {
                    Ok(tree) => {
                        detail["continuation"] = tree.receipt().clone();
                        Some(Arc::new(tree))
                    },
                    Err(reason) => {
                        detail["continuation"] = json!({"requires":reason});
                        None
                    },
                }
            } else { None };
            if indices.is_none(){
                detail["conditional"]=p.receipt();
                detail["funded_information"]=measure(super::information::measure(view,&input,&r,p));
                components.push(detail);
            } else if !p.excluded_allocations.is_empty(){
                alternatives.push(json!({"legs":indices,"quantities":quantities,"excluded_allocations":p.excluded_allocations}));
            }
            for (index,program) in p.allocations().enumerate(){
                if index==p.hold {continue;}
                let tag=&r.actions()[program.action].tag;
                let mut assessed=json!({"program":index,"unit":p.unit,"tag":tag});
                let legs=indices.as_ref().or_else(||menu.and_then(|m|program.action.checked_sub(1).and_then(|j|m.alternatives.get(j))));
                if let Some(ids)=legs{
                    assessed["legs"]=json!(ids);
                    assessed["quantities"]=json!(program.instructions.iter().map(|order|qs(&order.quantity)).collect::<Vec<_>>());
                }
                let candidate=(||->Result<(),String>{
                    if menu.is_some(){family.live(legs.ok_or("missing original portfolio indices")?)?;}
                    let citation=Citation{issue_seq:issue.seq,issue_sha256:issue.manifest_sha256,tag:tag.clone()};
                    let arm=PublicArm::bind_at(&r,&citation,input.cut,input.cut,issue.tape)?;
                    // The inverse question is defined before there is an
                    // armed run. Keep source failure visible, then require
                    // a successful binding before any activation.
                    let sources = (|| -> Result<_, String> {
                        let mut sources = issuances.bind(
                            view, &r, &arm, legs.map(Vec::as_slice), index, e.run.ok_or("run stopped")?,
                        )?;
                        e.feedback.at_issuance(&mut sources)?;
                        if e.feedback.used(&sources, cut) {
                            return Err("issued ticket already committed".into());
                        }
                        Ok(sources)
                    })();
                    match &sources {
                        Ok(cited) => assessed["sources"] = json!(cited),
                        Err(reason) => assessed["admission_requirement"] = json!(reason),
                    }
                    // Preserve the inverse even on an unobserved public arm.
                    // Licensed quantity events get half the intervention test
                    // budget. A missing transfer premise yields no extrapolation.
                    let mut transport=e.run.ok_or_else(||"run stopped".to_string()).and_then(|run|e.panel.evidence(&r,program.action,run,e.pins));
                    if let (Some(raw),Ok(t))=(r.transfer.as_ref().and_then(|x|x.paid_drift.as_deref()),&mut transport) {
                        let key = treatment(view, &input, &r, program, t)?;
                        let share = proposer::qmath::q_div(&t.alpha,&Q::from_u64(2)).map_err(|e|e.to_string())?;
                        let (lower, mut row) = e.feedback.paid_bound(arm.id(),key,(issue.manifest.cut,input.cut),t.horizon,&share)?;
                        let drift = intake::forecast::number(raw)?;
                        row["drift"] = json!(qs(&drift));
                        let pinned = e.pinned_at.is_some_and(|s|s < issue.manifest.cut) && t.receipt["pinned"] == true;
                        t.include_paid(lower, drift, pinned, row)?;
                    }
                    let mut recovered=Vec::new();
                    if let (Some(drift),Ok(t))=(&r.recovery_drift,&mut transport){
                        t.alpha=proposer::qmath::q_div(&t.alpha,&Q::from_u64(2)).map_err(|e|e.to_string())?;
                        recovered=e.feedback.recovery_floors(arm.id(),&r.actions()[program.action],(issue.manifest.cut,input.cut),t.horizon,&t.alpha,drift)?;
                        t.receipt["keeper_recovery"]=json!({"alpha":qs(&t.alpha),"drift":qs(drift),"events":recovered.iter().map(|(v,p)|json!({"quantities":v.iter().map(qs).collect::<Vec<_>>(),"lower":qs(p)})).collect::<Vec<_>>()});
                    }
                    let frontier=support::frontier(&input,&r,p,index,&recovered,contamination.as_ref())?;
                    assessed["frontier"]=frontier.receipt()?;
                    let (envelope, economics, peak) = frontier.at_capacity();
                    let competing = winner.competing_rate(&input, &p.unit, &peak.elapsed)?;
                    assessed["frontier"]["at_capacity"]["native_limits"] = measure(
                        envelope.price_limits(&input, program, economics, peak));
                    assessed["frontier"]["log_terms"] = json!(envelope.query().terms);
                    assessed["frontier"]["at_capacity"]["recovery"] =
                        measure(economics.recovery(peak, &competing));
                    assessed["frontier"]["displacement_cost"]=json!(r.transfer.as_ref().map(|t|&t.opportunity_cost));
                    assessed["frontier"]["orders"]=program.receipt();
                    if let Some(terms)=&r.transfer {
                        // On this event the full permitted transfer discount is
                        // spent BEFORE the minimum completion mass is compared.
                        let discount=terms.discount_for(r.actions()[program.action].legs.iter().map(|l|l.origin.as_str()))?;
                        assessed["frontier"]["required_public_floor_strictly_above"]=json!(frontier.boundary().map(|m|qs(&m.add(&discount))));
                        assessed["frontier"]["arrival_ns"]=json!(terms.arrival_ns);
                        assessed["frontier"]["write_ns"]=json!(terms.write_ns);
                    }
                    let t=transport?;
                    assessed["transport"]=t.receipt.clone();
                    assessed["frontier"]["learning"]=measure(frontier.learning(&t));
                    assessed["frontier"]["completion_mass_slack"]=json!(frontier.boundary().map(|m|qs(&t.mass.sub(&m))));
                    let identified=frontier.identify(t)?;
                    assessed["horizon"]=identified.diagnostic();
                    assessed["horizon"]["positive_upper"]=json!(qs(&identified.upper));
                    assessed["horizon"]["relative_upper"]=json!(qs(&identified.relative_upper));
                    assessed["frontier"]["at_evidence"]=measure(identified.economics.limits(&identified.bound));
                    assessed["frontier"]["at_evidence"]["native_limits"] = measure(
                        identified.envelope.price_limits(&input, program, &identified.economics, &identified.bound));
                    assessed["frontier"]["at_evidence"]["recovery"] = measure(identified.economics.recovery(
                        &identified.bound, &competing));
                    if !identified.beats_hold(){return Err("no positive paired improvement".into());}
                    let rate=identified.bound.positive_lower.clone();
                    let mut d=scoped_decision(&input,false,Some(&p.unit));
                    if !d.admission_reasons.is_empty(){return Err(d.admission_reasons.join("; "));}
                    let paired=qs(&identified.bound.relative_lower);
                    let admitted=activation(view,&input,&e,&r,p,identified,(index,&mut assessed,arm,sources?));
                    if !assessed["native_requirements"].is_null() && recommendation.as_ref().is_none_or(|(best,_)|rate.compare(best)==Cmp::Greater){
                        recommendation=Some((rate.clone(),json!({"issue":issue.seq,"program":index,"tag":tag,"growth_lower":qs(&rate),"paired_lower":paired,"requirements":assessed["native_requirements"],"scope":"conditional on recorded forecast and transfer; not authority"})));
                    }
                    let (mut activation,orders)=admitted?;
                    if let Some(tree) = &causal {
                        match activation.window(view, clock)
                            .and_then(|window| tree.select(index, p, &activation.identified.bound, window)) {
                            Ok(Some(selection)) => {
                                assessed["policy"] = json!({"first":selection.plan.first,
                                    "lower":qs(&selection.plan.lower_rate),"upper":qs(&selection.plan.upper_rate)});
                                activation.continuation = Some(Arc::new(selection));
                            }
                            Ok(None) => {}
                            Err(reason) => assessed["continuation_requirement"] = json!(reason),
                        }
                    }
                    d.input_identity=json!({"economic_source":crate::persistence::input_identity_digest(&input.identity)?,"sources":activation.certificate.sources,"policy_model":super::policy_model_json(&p.policy),"physical_cut":cut,"scope":"native spendable horizon"});
                    d.selected=orders;
                    d.resource_used=program.resources.clone();
                    let mut funding = std::collections::BTreeMap::<u64, Vec<Q>>::new();
                    for (pool, required) in program.instructions.iter().flat_map(|i| i.funding()) {
                        funding.entry(pool).or_default().push(required.clone());
                    }
                    d.funding = funding.into_iter().map(|(id, entries)| (id, sum_postings(&entries))).collect();
                    d.partial_fill_floor=Some(sum_postings(&program.instructions.iter().map(|i|i.maximum_loss().clone()).collect::<Vec<_>>()).neg());
                    d.policy_evidence=p.policy.evidence.clone();
                    d.activation=Some(Arc::new(activation));d.intervention=Some(intervention.clone());
                    d.admitted=true;
                    winner.consider(d, &p.unit)
                })();
                if let Err(why)=candidate{assessed["refused"]=json!(why);}
                alternatives.push(assessed);
            }
            }
            if indices.is_none() {
                row["funded_components"] = json!(components);
            }
            }
            row["alternatives"]=json!(alternatives);
            coverage=family.finish(&mut row).and_then(|_|diagnosis::explain(&mut row));
            Ok(())
        })?;
        coverage?;
        if let Err(why) = result {
            row["refused"] = json!(why);
        }
        report.push(row);
    }
    let (decision, mut selection) = winner.finish(cut);
    if let Some((_,row))=recommendation {selection["recommendation"]=row;}
    report.push(selection);
    Ok((decision, report))
}
