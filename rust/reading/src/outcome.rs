//! Public settlement terms. A native grade, a measured fixing, a return
//! of consideration and an asset exchange are different inputs. In particular
//! a side-specific payment conditional on a grade does not predict that grade,
//! prove an ordinary interpretation or attest keeper release.
use crate::{
    archive::{Pin, Prior},
    corpus::Document,
    source_text::{PassageText, SourceText},
};
use exact::{
    certificate::{UnderlyingDomain, Verdict},
    conservation::claim_value,
    funding::{spot_exchange, AwardFunding, SpotExchange},
    name::Asset,
    num::{Cmp, Mag, PosQ, Q},
    opt::Opt,
    schema::{FixBasis, ParamValue, Side, SourceVersion},
    unit::{Denominator, Dimension},
};
use std::{
    collections::BTreeMap,
    sync::{Arc, RwLock},
};
use view::{
    scoped_key, terms::MeasuredAward, AssetExchange, Key, Listing, PayoutFix, TermCitation,
    VenueTermRecord, View,
};

/// A checkout snapshot cannot become a delivery on the operating tape.
#[derive(Clone, PartialEq, Eq)]
pub enum Provenance {
    Recorded(Mag),
    Archived(Pin),
}

/// Keep the two verbatim endpoints, including PDF and worksheet addresses.
#[derive(Clone)]
pub struct Witness {
    pub version: SourceVersion,
    pub provenance: Provenance,
    pub passages: [PassageText; 2],
}

/// The listing and cut obtained together in one lookup. Only this module
/// can construct the pair. The view cannot advance while the pair is held.
pub struct CurrentListing<'a> {
    view: &'a View,
    listing: Listing,
}

impl<'a> CurrentListing<'a> {
    pub fn resolve(
        view: &'a View,
        agreement: &exact::name::Agreement,
    ) -> Option<(Self, Vec<Key>)> {
        Self::from_batch(&mut view.listing_resolver(), agreement)
    }

    pub fn from_batch(
        resolver: &mut view::ListingResolver<'a>,
        agreement: &exact::name::Agreement,
    ) -> Option<(Self, Vec<Key>)> {
        let (listing, lineage) = resolver.listing_with_lineage(agreement)?;
        Some((Self { view: resolver.view(), listing }, lineage))
    }

    pub(crate) fn view(&self) -> &View {
        self.view
    }

    pub fn listing(&self) -> &Listing {
        &self.listing
    }

    pub fn into_listing(self) -> Listing {
        self.listing
    }

    pub fn compile(
        &self,
        compiler: &mut Compiler,
        retry: &mut dyn FnMut(&SourceVersion),
    ) -> Result<Settlement, String> {
        compiler.compile_resolved(self.view, &self.listing, retry)
    }
}

/// Shared contract-spec evidence for one `(origin, term_id)`: the applicable public terms, each
/// distinct contract citation's recorded publication (which may hold large governing document
/// bytes), and the term's records. Shared behind an `Arc` across all listings citing the same
/// contract spec so projecting tens of thousands of books never duplicates governing rulebooks.
struct SharedTerm {
    term: VenueTermRecord,
    spec: view::terms::ContractSpecRule,
    editions: Vec<CitedEdition>,
    records: Vec<Mag>,
}

/// Reusable cache of [`SharedTerm`] keyed by `(origin, term_id)` for a fixed source/term frontier.
/// Clear whenever governing documents or structural venue terms change.
#[derive(Default)]
pub struct TermCache(BTreeMap<(String, String), Arc<SharedTerm>>);

impl TermCache {
    pub fn clear(&mut self) {
        self.0.clear();
    }
}

/// What compiling one listing's settlement reads from the ledger view, owned, so a compiler can
/// compile it away from the view: the applicable public terms, each distinct contract citation's
/// recorded publication (or, absent one, whether a lineage forbids the archive), the term's
/// records, the cut and its clock, and the contract-listing check.
#[derive(Clone)]
pub struct CompileInput {
    shared: Arc<SharedTerm>,
    cut: Mag,
    cut_u64: u64,
    at_ns: Option<u64>,
    contract_listing: Result<(), &'static str>,
}

struct CitedEdition {
    citation: TermCitation,
    recorded: Option<view::state::SourceRevision>,
    lineage: bool,
}

impl CompileInput {
    /// The asset `listing`'s settlement pays in, chosen as compiling it chooses: the exchange's
    /// quote asset, else the stated settlement currency, else the listing's quote currency.
    pub fn payout_asset(&self, listing: &Listing) -> Result<Asset, String> {
        if let Some(exchange) = self.shared.spec.exchange(listing)? {
            return Ok(exchange.quote.clone());
        }
        let quote = match field(listing, b"quote_currency")? {
            Some(ParamValue::Asset { asset }) => Some(asset),
            None => None,
            Some(_) => return Err("invalid quote unit".into()),
        };
        match self.shared.spec.settlement_currency.as_ref().or(quote) {
            Some(asset) => Ok(asset.clone()),
            None => Err("missing native payout asset".into()),
        }
    }

    /// Whether two compile inputs share the same underlying contract-spec allocation.
    pub fn shares_term(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.shared, &other.shared)
    }

    /// The input of `listing`'s settlement as `view` states it at its cut.
    pub fn of(view: &View, listing: &Listing) -> Result<Self, String> {
        Self::of_cached(view, listing, &mut TermCache::default())
    }

    /// Like [`Self::of`], sharing the per-term contract spec and cited governing publications
    /// across listings via `cache`.
    pub fn of_cached(view: &View, listing: &Listing, cache: &mut TermCache) -> Result<Self, String> {
        let (term, spec) = view
            .public_spec(listing)?
            .ok_or("no applicable settlement terms")?;
        let key = (term.origin.clone(), term.id.clone());
        let shared = match cache.0.get(&key) {
            Some(held) => Arc::clone(held),
            None => {
                let mut editions: Vec<CitedEdition> = Vec::new();
                for citation in term.contract_citations() {
                    if editions.iter().any(|e| &e.citation == citation) {
                        continue;
                    }
                    editions.push(CitedEdition {
                        citation: citation.clone(),
                        recorded: view.term_publication(citation).cloned(),
                        lineage: view.source_lineage(&citation.version.source).is_some(),
                    });
                }
                let built = Arc::new(SharedTerm {
                    records: view.venue_term_records(&term.origin, &term.id).to_vec(),
                    term: term.clone(),
                    spec: spec.clone(),
                    editions,
                });
                cache.0.insert(key, Arc::clone(&built));
                built
            }
        };
        Ok(Self {
            shared,
            cut: view.cut(),
            cut_u64: view.cut_u64(),
            at_ns: view.last_stamp().map(|stamp| stamp.wall_ns),
            contract_listing: view.check_contract_listing(listing),
        })
    }
}

type Checked = RwLock<BTreeMap<(String, String), Cached>>;

struct Cached {
    citations: Vec<TermCitation>,
    witnesses: Arc<[Witness]>,
}

/// Memoizes only checked, immutable addresses. Revalidate every lineage at
/// the caller's cut, even on a hit. No cached entry authorizes an old edition.
#[derive(Default)]
pub struct Compiler {
    checked: Arc<Checked>,
    prior: Option<Arc<Prior>>,
    /// The tape's blob read, for the bodies the view retains by digest.
    bodies: Option<crate::corpus::Bodies>,
}

#[derive(Clone, PartialEq, Eq)]
pub enum Law {
    /// Fixed sum across the two funded sides. Interior grades are not
    /// rounded to endpoints, and a declared shape may further restrict them.
    Complement {
        full: Q,
        measured: Option<Box<MeasuredAward>>,
    },
    /// Paid premium; a sell is not the complementary purchase.
    Premium {
        multiplier: Q,
        measured: Box<MeasuredAward>,
    },
    Exchange(AssetExchange),
}

/// A delay clause, not an invented timestamp. Business days are not UTC
/// days; settlement timers are not a promise that cash has been credited.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Schedule {
    pub settlement_timer_seconds: Option<Q>,
    pub payment_business_days: Option<u32>,
}

#[derive(Clone)]
pub struct Settlement {
    pub cut: u64,
    pub listing: Key,
    pub origin: String,
    pub term_id: String,
    pub records: Vec<Mag>,
    pub witnesses: Arc<[Witness]>,
    pub asset: Asset,
    pub law: Law,
    pub schedule: Schedule,
    pub fixing: Option<FixingEvidence>,
    /// Price points per lot convert using this multiplier, not the award cap.
    pub quotation_multiplier: Option<Q>,
}

/// A declared observation at the settlement's evidence cut. The bound coordinate
/// is the award's PaysOn::Observation. The declaration retains the citations for
/// each operator, including any vintage, window and rounding requirements.
#[derive(Clone, PartialEq, Eq)]
pub struct FixingEvidence {
    pub observation: view::terms::ObservationTerm,
    pub unit_registry: Option<String>,
    pub scale: PosQ,
}

/// A publisher grade is per contract, even if the reported number already
/// includes a multiplier. The original label and basis remain independent.
#[derive(Clone, PartialEq, Eq)]
pub struct Award {
    pub listing: Key,
    pub asset: Asset,
    pub side: Side,
    pub amount: Q,
    pub long_unit: Q,
    pub basis: Option<FixBasis>,
    pub label: String,
    pub preliminary: bool,
    pub determination: Mag,
    pub schedule: Schedule,
}

fn field<'a>(listing: &'a Listing, name: &[u8]) -> Result<Option<&'a ParamValue>, String> {
    let mut values = listing
        .params
        .iter()
        .filter(|p| {
            let id = p.quantity.id();
            // classified(wire_fact): canonical exact::schema::Param registry for declared venue term fields
            id.registry() == b"term" && id.code() == name
        })
        .map(|p| &p.value);
    let value = values.next();
    if values.any(|v| Some(v) != value) {
        return Err("competing listing parameters".into());
    }
    Ok(value)
}
fn scalar<'a>(listing: &'a Listing, name: &[u8]) -> Result<Option<&'a Q>, String> {
    match field(listing, name)? {
        Some(ParamValue::Scalar { value }) => Ok(Some(value)),
        None => Ok(None),
        Some(_) => Err("non-scalar settlement parameter".into()),
    }
}

impl Compiler {
    /// Only historical inspection and training callers can supply an
    /// independently pinned set of documents possessed before their tape.
    pub fn historical(prior: Arc<Prior>) -> Self {
        Self {
            prior: Some(prior),
            checked: Arc::default(),
            bodies: None,
        }
    }

    /// This compiler, reading the bodies the view retains by digest through `bodies`, the blob
    /// read of the tape the view was folded from.
    pub fn with_bodies(mut self, bodies: Option<crate::corpus::Bodies>) -> Self {
        self.bodies = bodies;
        self
    }

    /// The blob read this compiler reads retained bodies through, if it was given one.
    pub fn bodies(&self) -> Option<crate::corpus::Bodies> {
        self.bodies.clone()
    }

    /// Share verified proofs across workers. Each compilation resolves
    /// its own editions before consulting this table.
    pub fn fork(&self) -> Self {
        Self {
            checked: self.checked.clone(),
            prior: self.prior.clone(),
            bodies: self.bodies.clone(),
        }
    }

    fn witnesses(
        &mut self,
        input: &CompileInput,
        retry: &mut dyn FnMut(&SourceVersion),
    ) -> Result<Arc<[Witness]>, String> {
        let term = &input.shared.term;
        if term.provenance.is_empty() {
            return Err("uncited settlement terms".into());
        }
        let name = (term.origin.clone(), term.id.clone());
        let citations: Vec<&TermCitation> = input.shared.editions.iter().map(|e| &e.citation).collect();
        let mut editions = Vec::with_capacity(citations.len());
        for edition in &input.shared.editions {
            let c = &edition.citation;
            if let Some(revision) = &edition.recorded {
                editions.push((
                    Some(revision),
                    Provenance::Recorded(revision.record.clone()),
                ));
                continue;
            }
            // A rival, disputed, unavailable or superseded edition never
            // falls through to the archive, including on a cache hit.
            if edition.lineage {
                return Err("competing, absent-body or superseded settlement source".into());
            }
            let prior = self.prior.as_ref().ok_or("absent settlement source")?;
            let at_ns = input.at_ns.ok_or("missing cut clock")?;
            prior.check(c, at_ns, || retry(&c.version))?;
            editions.push((None, Provenance::Archived(prior.pin().clone())));
        }
        {
            let checked = self.checked.read().map_err(|_| "settlement proof lock poisoned")?;
            if let Some(old) = checked.get(&name).filter(|old| {
                old.witnesses.len() == editions.len()
                    && old.citations.iter().eq(citations.iter().copied())
                    && old.witnesses.iter().zip(&editions)
                        .all(|(w, (_, p))| &w.provenance == p)
            }) {
                return Ok(old.witnesses.clone());
            }
        }
        let mut proofs = Vec::with_capacity(editions.len());
        for (c, (recorded, provenance)) in citations.iter().copied().zip(editions) {
            let doc = if let Some(r) = recorded {
                let retained = r.body.as_ref().ok_or("missing retained publication")?;
                let load = crate::corpus::blob_read(&self.bodies);
                Document::from_retained(retained, load).inspect_err(|_| retry(&c.version))?
            } else {
                self.prior
                    .as_ref()
                    .ok_or("no historical witness")?
                    .document(c, input.at_ns.ok_or("missing cut clock")?)
                    .inspect_err(|_| retry(&c.version))?
            };
            let layer = SourceText::read(&doc).map_err(|e| e.to_string())?;
            proofs.push(Witness {
                version: c.version.clone(),
                provenance,
                passages: layer.quoted_passages(c).map_err(|e| e.to_string())?,
            });
        }
        let witnesses: Arc<[Witness]> = proofs.into();
        // Competing cuts may publish a different edition under the
        // same name. Return this cut's verified proof directly.
        let mut checked = self.checked.write().map_err(|_| "settlement proof lock poisoned")?;
        checked.insert(
            name,
            Cached {
                citations: citations.into_iter().cloned().collect(),
                witnesses: witnesses.clone(),
            },
        );
        Ok(witnesses)
    }

    /// A class rule maps an already established native outcome to postings.
    /// It is independent of the depth, the account, and any settlement label.
    /// Deriving the outcome from underlying facts additionally needs the
    /// applicable governing program or the parent's bound leg circuit.
    pub fn compile(&mut self, view: &View, listing: &Listing) -> Result<Settlement, String> {
        self.compile_tracking(view, listing, &mut |_| {})
    }

    /// Report the edition whose body could become readable without a new declaration.
    /// This includes a pinned archive member before the recording boundary. A rival
    /// publication or an uncited edition requires a change in governing evidence.
    pub fn compile_tracking(
        &mut self,
        view: &View,
        listing: &Listing,
        retry: &mut dyn FnMut(&SourceVersion),
    ) -> Result<Settlement, String> {
        let current = view.listing(&listing.agreement).ok_or("retired listing")?;
        if current.params != listing.params
            || current.records != listing.records
            || current.legs != listing.legs
            || current.constituting_source != listing.constituting_source
            || current.obligations != listing.obligations
        {
            return Err("foreign or stale listing".into());
        }
        self.compile_resolved(view, listing, retry)
    }

    fn compile_resolved(
        &mut self,
        view: &View,
        listing: &Listing,
        retry: &mut dyn FnMut(&SourceVersion),
    ) -> Result<Settlement, String> {
        let input = CompileInput::of(view, listing)?;
        self.compile_input(&input, listing, retry)
    }

    /// Compile `listing`'s settlement from what the view stated for it at one cut, without the
    /// view: the same settlement [`Self::compile_tracking`] compiles there.
    pub fn compile_input(
        &mut self,
        input: &CompileInput,
        listing: &Listing,
        retry: &mut dyn FnMut(&SourceVersion),
    ) -> Result<Settlement, String> {
        let (term, spec) = (&input.shared.term, &input.shared.spec);
        let witnesses = self.witnesses(input, retry)?;
        let mut records = listing.records.clone();
        records.extend_from_slice(&input.shared.records);
        records.extend(witnesses.iter().filter_map(|w| match &w.provenance {
            Provenance::Recorded(record) => Some(record.clone()),
            Provenance::Archived(_) => None,
        }));
        if records.iter().any(|r| r.compare(&input.cut) != Cmp::Less) {
            return Err("settlement evidence is after the cut".into());
        }
        let mut schedule = Schedule::default();
        let mut fixing = None;
        let (asset, law) = if let Some(exchange) = spec.exchange(listing)? {
            if spec.measured.is_some() {
                return Err("competing delivery and measured claim".into());
            }
            (exchange.quote.clone(), Law::Exchange(exchange))
        } else {
            let quote = match field(listing, b"quote_currency")? {
                Some(ParamValue::Asset { asset }) => Some(asset),
                None => None,
                Some(_) => return Err("invalid quote unit".into()),
            };
            let asset = spec
                .settlement_currency
                .as_ref()
                .or(quote)
                .ok_or("missing native payout asset")?;
            if quote.is_some_and(|unit| unit != asset)
                || asset.id().code().is_empty()
                || asset.id().registry().is_empty()
            {
                return Err("conflicting or empty payout unit".into());
            }
            let timer = scalar(listing, b"settlement_timer_seconds")?;
            if timer.is_some_and(Q::is_negative) {
                return Err("negative settlement delay".into());
            }
            schedule.settlement_timer_seconds = timer.cloned();
            // A binary's program binds only on a complete listing: a governing source it has not
            // fetched, or a parent it lacks, could amend what it pays on. Until then it is the
            // plain binary its complement pays, and its obligations say why. A paid award with no
            // complement has nothing else to be, so its listing must be complete.
            let measured = if spec.is_binary && !listing.obligations.is_empty() {
                None
            } else {
                spec.award(listing)?
            };
            if let Some(m) = &measured {
                input.contract_listing?;
                schedule.payment_business_days = m.payment_business_days;
                if let Some(rule) = &spec.measured {
                    fixing = rule.observation.as_ref().map(|observation| FixingEvidence {
                        observation: observation.clone(),
                        unit_registry: rule.unit_registry.clone(),
                        scale: rule.scale.clone(),
                    });
                }
            }
            let mut full = spec.full_payout.as_ref();
            for name in [
                b"full_payout".as_slice(),
                b"notional value",
                b"payout_scale",
            ] {
                if let Some(q) = scalar(listing, name)? {
                    if full.is_some_and(|cap| cap != q) {
                        return Err("conflicting payout scale".into());
                    }
                    full = Some(q);
                }
            }
            if measured
                .as_ref()
                .is_some_and(|m| full.is_some() && full != m.upper.as_ref())
            {
                return Err("conflicting measured cap".into());
            }
            let law = if spec.is_binary && !spec.short_unbounded {
                let full = full
                    .filter(|q| q.is_positive())
                    .ok_or("missing positive complement scale")?
                    .clone();
                Law::Complement { full, measured }
            } else {
                let measured = measured.ok_or("no terminal payment or delivery rule")?;
                let multiplier = match &spec.contract_size {
                    Some(cs) if cs.is_positive() => cs.clone(),
                    Some(_) => return Err("missing premium multiplier".into()),
                    None => scalar(listing, b"contract_size")?
                        .filter(|q| q.is_positive())
                        .cloned()
                        .ok_or("missing premium multiplier")?,
                };
                Law::Premium {
                    multiplier,
                    measured,
                }
            };
            (asset.clone(), law)
        };
        let quotation_multiplier = match &spec.contract_size {
            Some(cs) => Some(cs.clone()),
            None => scalar(listing, b"contract_size")?.cloned(),
        };
        Ok(Settlement {
            cut: input.cut_u64,
            listing: scoped_key(listing.agreement.id()),
            origin: term.origin.clone(),
            term_id: term.id.clone(),
            records,
            witnesses,
            asset,
            law,
            schedule,
            fixing,
            quotation_multiplier,
        })
    }
}

impl Settlement {
    /// All distinct passages in declaration order, including the observation
    /// and its operators. Several citations can share the same source clause.
    pub fn passages(&self) -> Vec<PassageText> {
        let mut passages = Vec::new();
        for passage in self.witnesses.iter().flat_map(|w| &w.passages) {
            if !passages.contains(passage) {
                passages.push(passage.clone());
            }
        }
        passages
    }

    pub fn measurement(&self) -> Option<&MeasuredAward> {
        match &self.law {
            Law::Complement { measured, .. } => measured.as_deref(),
            Law::Premium { measured, .. } => Some(measured),
            Law::Exchange(_) => None,
        }
    }
    /// Principal only. The order's fee fold and keeper credit are separate.
    pub fn delivery(&self, side: Side, quantity: &Q, price: &Q) -> Result<SpotExchange, String> {
        let Law::Exchange(lots) = &self.law else {
            return Err("not physical delivery".into());
        };
        match spot_exchange(side, quantity, &lots.units, price) {
            Opt::Some { value } => Ok(value),
            Opt::None => Err("invalid delivery price or lot".into()),
        }
    }
    /// Exact award for a fully funded position, not cash from selling a
    /// position one already owns. Never complement a refund or a delivery.
    pub fn pay(&self, side: Side, quantity: &Q, long_unit: &Q) -> Result<Q, String> {
        if long_unit.is_negative() {
            return Err("negative unit award".into());
        }
        if self.measurement().is_some_and(|m| !m.contains(long_unit)) {
            return Err("award outside measured terms".into());
        }
        let funding = match &self.law {
            Law::Complement { full, .. } => {
                if long_unit.compare(full) == Cmp::Greater {
                    return Err("award above declared cap".into());
                }
                AwardFunding::Complement { full: full.clone() }
            }
            Law::Premium { multiplier, .. } => AwardFunding::Premium {
                multiplier: multiplier.clone(),
            },
            Law::Exchange(_) => return Err("delivery requires both assets".into()),
        };
        let Verdict::Established { checked } = funding.position(side, quantity) else {
            return Err("unsupported funded position".into());
        };
        Ok(claim_value(&checked, long_unit))
    }
    /// The program's payment where what it pays on takes `value`: one published report drives
    /// every program whose fixing it is, and a listing's own determination drives that
    /// listing's program alone.
    pub fn measured(
        &self,
        side: Side,
        quantity: &Q,
        pays_on: &view::terms::PaysOn,
        value: &Q,
    ) -> Result<Q, String> {
        let m = self.measurement().ok_or("no declared measurement rule")?;
        if &m.pays_on != pays_on
            || (matches!(m.domain, UnderlyingDomain::NonNegative) && value.is_negative())
        {
            return Err("foreign or inadmissible fixing".into());
        }
        self.pay(side, quantity, &m.amount(value))
    }
    /// A final or explicitly preliminary numerical determination. Absence
    /// of a stated basis does not establish the nominal branch. Disputes
    /// retract earlier observations rather than generating a new amount.
    pub fn observed(&self, fix: &PayoutFix, side: Side, quantity: &Q) -> Result<Award, String> {
        if fix.disputed || scoped_key(fix.listing.id()) != self.listing {
            return Err("foreign or disputed determination".into());
        }
        if !matches!(fix.unit.numerator(),Dimension::Asset{asset} if *asset==self.asset)
            || !matches!(
                fix.unit.denominator(),
                Denominator::Of {
                    dimension: Dimension::Count
                }
            )
        {
            return Err("determination is not in the settlement asset per contract".into());
        }
        let long_unit = fix.unit.quantity(&fix.value);
        let amount = self.pay(side, quantity, &long_unit)?;
        Ok(Award {
            listing: self.listing.clone(),
            asset: self.asset.clone(),
            side,
            amount,
            long_unit,
            basis: fix.basis,
            label: fix.label.clone(),
            preliminary: fix.preliminary,
            determination: fix.record.clone(),
            schedule: self.schedule.clone(),
        })
    }
}
