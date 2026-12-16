//! Prospective evidence shared by the read-only receiver and deterministic replay.
//! The manifest is itself durable *before* the recorder timestamps its receipt. Its cut
//! is exclusive; it must never be used as a substitute for the receipt's physical seq.
use exact::decimal::{read, Exponents};
use exact::name::{Agreement, Scoped};
use exact::num::{Int, Mag, PosQ, Sign, Q};
use exact::schema::ParamValue;
use serde::{Deserialize, Serialize};
use tape::blob::BlobStore;
use tape::record::{Envelope, Record, Seq};
use view::{scoped_key, Event, LifecycleKind, Listing, View};

pub mod measured;

#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct SourceVersion {
    pub registry: Vec<u8>,
    pub code: Vec<u8>,
    pub sha256: [u8; 32],
    pub seq: u64,
}

#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct Reading {
    pub reader_sha256: [u8; 32],
    /// Hash of the complete immutable decision, including reports and conditionals.
    pub decision_id: [u8; 32],
    pub decision_bytes: u64,
    /// Each hash names a complete assignment, never a draw per claim.
    pub row_assignments: Vec<Vec<[u8; 32]>>,
}

/// A submission is a locator, not a second in-band copy of the outcome domain.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Submission {
    pub kind: String,
    pub schema: u16,
    pub sha256: [u8; 32],
    pub bytes: u64,
}

/// One public native factor, with an explicit ordered payout vector per native
/// outcome. Its source identities must come from public governing evidence only.
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct NativeFactor {
    pub id: String,
    pub asset: view::Key,
    pub claims: Vec<view::Key>,
    pub outcomes: Vec<Vec<String>>,
    pub authority: Vec<SourceVersion>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub grading: Option<measured::Grading>,
}

/// One coordinate per factor in each joint row, not independent per-factor draws.
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct NativeDomain {
    pub factors: Vec<NativeFactor>,
    pub rows: Vec<Vec<usize>>,
}

impl NativeDomain {
    pub fn claims(&self) -> impl Iterator<Item = Agreement> + '_ {
        self.factors
            .iter()
            .flat_map(|f| &f.claims)
            .map(|(r, c)| Agreement::of(Scoped::of(r, c)))
    }

    pub fn payouts(&self) -> Result<Vec<Vec<Q>>, String> {
        use std::collections::BTreeSet;
        let mut ids = BTreeSet::new();
        let mut names = BTreeSet::new();
        // The empty Cartesian product has a single empty tuple. The
        // row width and uniqueness checks enforce this even with no claims.
        if self.rows.is_empty() {
            return Err("empty native domain".into());
        }
        for f in &self.factors {
            if let Some(grading) = &f.grading {
                grading.validate(f)?;
            }
            if f.id.is_empty()
                || !ids.insert(&f.id)
                || f.claims.is_empty()
                || f.outcomes.is_empty()
                || f.asset.0.is_empty()
                || f.asset.1.is_empty()
                || f.claims
                    .iter()
                    .any(|k| k.0.is_empty() || k.1.is_empty() || !names.insert(k))
                || f.outcomes.iter().any(|row| row.len() != f.claims.len())
            {
                return Err("invalid native factor".into());
            }
        }
        let mut seen = BTreeSet::new();
        let mut covered = BTreeSet::new();
        let mut results = Vec::new();
        for row in &self.rows {
            if row.len() != self.factors.len() || !seen.insert(row) {
                return Err("duplicate or misaligned joint outcome".into());
            }
            let mut joint = Vec::new();
            for (i, (f, &j)) in self.factors.iter().zip(row).enumerate() {
                covered.insert((i, j));
                for q in f.outcomes.get(j).ok_or("foreign native outcome")? {
                    joint.push(number(q)?);
                }
            }
            results.push(joint);
        }
        if self
            .factors
            .iter()
            .enumerate()
            .any(|(i, f)| (0..f.outcomes.len()).any(|j| !covered.contains(&(i, j))))
        {
            return Err("missing native outcome".into());
        }
        Ok(results)
    }
}

/// Conditional null: at each issuance the joint law lies in the convex hull of
/// these vertices. The e-factor and its floor are committed before observation.
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct Hypothesis {
    pub id: [u8; 32],
    pub vertices: Vec<Vec<String>>,
    pub e: Vec<String>,
    pub floor: String,
}

#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct TestFamily {
    pub protocol: [u8; 32],
    pub risk: String,
    pub previous: Option<[u8; 32]>,
    pub hypotheses: Vec<Hypothesis>,
}

/// One measured historical coordinate and its current public quote. The role is
/// assigned by the data producer, never inferred by parsing a listing name.
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct Anchor {
    pub role: String,
    pub claim: view::Key,
    pub origin: String,
}

/// Immutable external training panel. Time is the evidence publication bound, not
/// a training cut invented on the current tape. The blob carries the ordered roles,
/// the exact sample vectors and the identity of each observation.
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct Panel {
    pub schema: u16,
    pub roles: Vec<String>,
    pub source_sha256: [u8; 32],
    pub samples: Vec<(String, Vec<String>)>,
}
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct MarketPrior {
    pub sha256: [u8; 32],
    pub bytes: u64,
    pub available_ns: u64,
    pub anchors: Vec<Anchor>,
    pub sweeps: usize,
}

/// Independently scoreable forecasts at identical book cuts, in native row order.
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct MarketProjection {
    pub prior: MarketPrior,
    pub book_seqs: Vec<u64>,
    pub marginals: Vec<String>,
    pub max_entropy: Vec<String>,
    pub pairwise: Vec<String>,
    pub empirical: Vec<String>,
}

/// A delivery instruction exchanges units on execution. Its label is the
/// whole intervention's fill and recovery, never a fictitious payout fix.
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct PublicDelivery {
    pub listing: view::Key,
    pub origin: String,
    pub base: view::Key,
    pub quote: view::Key,
    pub fee_asset: view::Key,
    pub book: Option<view::Key>,
    pub units: String,
    pub lot: String,
    pub tick: String,
    pub term_id: String,
    pub records: Vec<u64>,
    pub sources: Vec<SourceVersion>,
}

/// One realization of the precommitted public order rule. Claim ordinals
/// name menu.members(domain). Neither the account nor its buying power can
/// enter this receipt. A whole alternative is indivisible at custody.
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct PublicOrder {
    pub claim: usize,
    pub origin: String,
    pub buy: bool,
    pub quantity: String,
    pub limit: String,
    pub book_seq: u64,
}
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct PublicMenu {
    /// Native outcomes outside the projected ordinary rows map to this
    /// adverse scoring cell, never to a keeper posting or reported payout.
    pub residual_grade: Option<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub deliveries: Vec<PublicDelivery>,
    pub orders: Vec<PublicOrder>,
    pub alternatives: Vec<Vec<usize>>,
    pub refusals: Vec<serde_json::Value>,
}

/// An exchange is a consequence of filling the order, not a forecast
/// about how much the base asset will eventually be worth. Keep its native
/// unit, governing documents and original listing records inseparable.
#[derive(Clone, PartialEq, Eq)]
pub struct Delivery {
    pub origin: String,
    pub exchange: view::AssetExchange,
    pub book: Option<view::Key>,
    pub lot: PosQ,
    pub tick: PosQ,
    pub admits_sell: bool,
    pub term_id: String,
    pub sources: Vec<SourceVersion>,
    pub records: Vec<u64>,
}

impl Delivery {
    pub fn public(&self, listing: &view::Key) -> PublicDelivery {
        PublicDelivery {
            listing: listing.clone(),
            origin: self.origin.clone(),
            term_id: self.term_id.clone(),
            base: scoped_key(self.exchange.base.id()),
            quote: scoped_key(self.exchange.quote.id()),
            fee_asset: scoped_key(self.exchange.fee_asset.id()),
            book: self.book.clone(),
            units: codec::order_wire::format_ratio(&self.exchange.units),
            lot: codec::order_wire::format_ratio(&self.lot.to_q()),
            tick: codec::order_wire::format_ratio(&self.tick.to_q()),
            records: self.records.clone(),
            sources: self.sources.clone(),
        }
    }
}

/// Proof inputs for a public contract, measured or physically delivered.
/// Only the active specification can select versions from the archive.
pub fn contract_sources(
    view: &View,
    term: &view::VenueTermRecord,
) -> Result<Vec<SourceVersion>, String> {
    if term.provenance.is_empty() {
        return Err("contract specification has no citations".into());
    }
    let mut sources = Vec::new();
    for c in &term.provenance {
        let r = view
            .term_publication(c)
            .ok_or("missing contract citation")?;
        if r.observed_cut >= view.cut_u64() {
            return Err("future contract citation".into());
        }
        let (registry, code) = scoped_key(r.version.source.id());
        let source = SourceVersion {
            registry,
            code,
            seq: r.observed_cut,
            sha256: r
                .version
                .digest
                .bytes()
                .try_into()
                .map_err(|_| "invalid contract digest")?,
        };
        if !sources.contains(&source) {
            sources.push(source);
        }
    }
    sources.sort_by(|a, b| {
        (&a.registry, &a.code, a.seq, a.sha256).cmp(&(&b.registry, &b.code, b.seq, b.sha256))
    });
    Ok(sources)
}

pub fn delivery(view: &View, listing: &Listing) -> Result<Option<Delivery>, String> {
    let at = view.current_utc().ok_or("public payout has no recorded time")?;
    delivery_at(view, listing, &at)
}

pub fn delivery_at(
    view: &View,
    listing: &Listing,
    at: &exact::instant::UtcInstant,
) -> Result<Option<Delivery>, String> {
    let Some((term, spec)) = view.public_spec_at(listing, at)? else {
        return Ok(None);
    };
    let Some(exchange) = spec.exchange(listing)? else {
        return Ok(None);
    };
    view.check_contract_listing_at(listing, at)?;
    let mut records = listing
        .records
        .iter()
        .map(|seq| match seq {
            exact::num::Mag::Small { value } if *value < view.cut_u64() => Ok(*value),
            exact::num::Mag::Small { .. } | exact::num::Mag::Wide { .. } => {
                Err("invalid exchange declaration record")
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    if records.is_empty() {
        return Err("no exchange listing evidence".into());
    }
    let sources = contract_sources(view, term)?;
    records.extend(sources.iter().map(|source| source.seq));
    records.sort_unstable();
    records.dedup();
    let grid = |name: &[u8]| -> Result<PosQ, String> {
        let mut found = None;
        for p in listing
            .params
            .iter()
            .filter(|p| p.quantity.id().code() == name)
        {
            let ParamValue::Scalar {
                value:
                    Q::Of {
                        sign: exact::num::Sign::Pos,
                        size,
                    },
            } = &p.value
            else {
                return Err("invalid exchange grid".into());
            };
            if found.replace(size).is_some_and(|old| old != size) {
                return Err("ambiguous exchange grid".into());
            }
        }
        found.cloned().ok_or_else(|| "missing exchange grid".into())
    };
    let mut book = None;
    for p in listing
        .params
        .iter()
        .filter(|p| p.quantity.id().code() == b"unified book")
    {
        let ParamValue::Quantity { quantity } = &p.value else {
            return Err("invalid unified book".into());
        };
        let id = scoped_key(quantity.id());
        if id.0.is_empty() || id.1.is_empty() || book.as_ref().is_some_and(|old| old != &id) {
            return Err("ambiguous unified book".into());
        }
        book = Some(id);
    }
    Ok(Some(Delivery {
        origin: term.origin.clone(),
        exchange,
        term_id: term.id.clone(),
        sources,
        records,
        book,
        lot: grid(b"least_fill")?,
        tick: grid(b"price_tick")?,
        admits_sell: spec.admits_sell,
    }))
}

impl PublicDelivery {
    pub fn lot_size(&self) -> Result<exact::num::PosQ, String> {
        let Q::Of {
            sign: Sign::Pos,
            size,
        } = number(&self.lot)?
        else {
            return Err("invalid delivery lot".into());
        };
        Ok(size)
    }
}

impl PublicMenu {
    pub fn members<'a>(&'a self, domain: &'a NativeDomain) -> impl Iterator<Item = Agreement> + 'a {
        domain.claims().chain(
            self.deliveries
                .iter()
                .map(|d| Agreement::of(Scoped::of(&d.listing.0, &d.listing.1))),
        )
    }
    pub fn delivery(&self, domain: &NativeDomain, index: usize) -> Option<&PublicDelivery> {
        if self.deliveries.is_empty() {
            return None;
        }
        self.deliveries
            .get(index.checked_sub(domain.claims().count())?)
    }
    fn validate(&self, m: &Manifest) -> Result<(), String> {
        let claims = m.domain.claims().count();
        let members = claims
            .checked_add(self.deliveries.len())
            .ok_or("oversized native roster")?;
        if !self.deliveries.is_empty() {
            let mut seen = m
                .domain
                .claims()
                .map(|id| scoped_key(id.id()))
                .collect::<std::collections::BTreeSet<_>>();
            if self.residual_grade.is_some()
                || self
                    .deliveries
                    .windows(2)
                    .any(|p| p[0].listing >= p[1].listing)
            {
                return Err("delivery outside ordered native domain".into());
            }
            for d in &self.deliveries {
                if !seen.insert(d.listing.clone())
                    || d.base == d.quote
                    || d.origin.is_empty()
                    || d.term_id.is_empty()
                    || d.book
                        .as_ref()
                        .is_some_and(|b| b.0.is_empty() || b.1.is_empty())
                    || [&d.listing, &d.base, &d.quote, &d.fee_asset]
                        .iter()
                        .any(|k| k.0.is_empty() || k.1.is_empty())
                    || !number(&d.units)?.is_positive()
                    || !number(&d.lot)?.is_positive()
                    || !number(&d.tick)?.is_positive()
                    || d.records.is_empty()
                    || d.records.windows(2).any(|p| p[0] >= p[1])
                    || d.records
                        .iter()
                        .any(|s| m.evidence_seqs.binary_search(s).is_err())
                    || d.sources.is_empty()
                    || d.sources.iter().any(|s| {
                        s.registry.is_empty()
                            || s.code.is_empty()
                            || s.sha256 == [0; 32]
                            || d.records.binary_search(&s.seq).is_err()
                    })
                {
                    return Err("invalid delivery coordinates or citations".into());
                }
            }
        }
        if self
            .residual_grade
            .is_some_and(|i| i.checked_add(1) != Some(m.domain.rows.len()) || i == 0)
        {
            return Err("invalid public scoring partition".into());
        }
        let mut delivered = std::collections::BTreeSet::new();
        for order in &self.orders {
            if let Some(d) = order
                .claim
                .checked_sub(claims)
                .and_then(|i| self.deliveries.get(i))
            {
                let valid = |value: &str, unit: &str| -> Result<bool, String> {
                    let Q::Of {
                        sign: Sign::Pos,
                        size,
                    } = number(unit)?
                    else {
                        return Ok(false);
                    };
                    Ok(matches!(
                        exact::funding::least_fills(&number(value)?, &size),
                        exact::opt::Opt::Some { .. }
                    ))
                };
                if order.origin != d.origin
                    || !valid(&order.quantity, &d.lot)?
                    || !valid(&order.limit, &d.tick)?
                {
                    return Err("foreign or off-grid delivery ticket".into());
                }
                delivered.insert(order.claim);
            }
            if order.claim >= members
                || order.origin.is_empty()
                || !number(&order.quantity)?.is_positive()
                || number(&order.limit)?.is_negative()
                || m.evidence_seqs.binary_search(&order.book_seq).is_err()
            {
                return Err("unbound public order coordinate".into());
            }
        }
        if delivered.len() != self.deliveries.len() {
            return Err("unticketed delivery".into());
        }
        let mut used = std::collections::BTreeSet::new();
        let mut alternatives = std::collections::BTreeSet::new();
        for group in &self.alternatives {
            if group.is_empty()
                || group.windows(2).any(|w| w[0] >= w[1])
                || group.iter().any(|i| *i >= self.orders.len())
                || !alternatives.insert(group)
            {
                return Err("invalid public alternative".into());
            }
            used.extend(group.iter().copied());
        }
        if used.len() != self.orders.len() {
            return Err("unassigned public order".into());
        }
        Ok(())
    }
}

/// Immutable public observation program. Its deadline may precede trading
/// close (e.g. the first constituent of a time-averaged fixing).
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct Observation {
    pub plan_sha256: [u8; 32],
    pub plan_bytes: u64,
    pub role: String,
    pub before_ns: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub menu: Option<PublicMenu>,
}

/// The primary law and every prospective bet share the identical native row order.
#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Debug)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub kind: String,
    pub schema: u16,
    pub cut: u64,
    pub model_training_cut: u64,
    pub weights_sha256: [u8; 32],
    pub model_sha256: [u8; 32],
    pub model_bytes: u64,
    pub domain: NativeDomain,
    pub calibration: Option<TestFamily>,
    pub close_wall_ns: u64,
    pub probabilities: Vec<String>,
    pub evidence_seqs: Vec<u64>,
    pub sources: Vec<SourceVersion>,
    pub reading: Option<Reading>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub market: Option<MarketProjection>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub observation: Option<Observation>,
}

/// Plain decimals and exact integer ratios. In particular the denominator need not
/// divide a power of ten. No binary floating-point conversion on either path.
pub fn number(raw: &str) -> Result<Q, String> {
    let decimal =
        |s: &str| read(s.as_bytes(), Exponents::None).ok_or_else(|| "invalid numeral".to_owned());
    match raw.split_once('/') {
        None => decimal(raw),
        Some((n, d)) => {
            let digits = match n.split_once('-') {
                Some(("", digits)) => digits,
                _ => n,
            };
            if !digits.bytes().chain(d.bytes()).all(|b| b.is_ascii_digit()) {
                return Err("non-integer ratio".into());
            }
            let Q::Of {
                sign: Sign::Pos,
                size,
            } = decimal(d)?
            else {
                return Err("nonpositive denominator".into());
            };
            Ok(decimal(n)?.over(Sign::Pos, &size))
        }
    }
}

pub fn close(view: &View, listing: &Agreement) -> Result<u64, String> {
    let value = match view.scheduled_trading_close(listing) {
        view::ScheduledTradingClose::Declared(value) => value,
        view::ScheduledTradingClose::Conflicting(_) => return Err("conflicting closes".into()),
        view::ScheduledTradingClose::Absent => return Err("no declared close".into()),
    };
    let Int::Of {
        sign: Sign::Pos,
        mag,
    } = value.ticks_ns()
    else {
        return Err("nonpositive close".into());
    };
    let Mag::Small { value: ns } = mag.as_mag() else {
        return Err("close outside receipt clock".into());
    };
    Ok(*ns)
}

impl Manifest {
    pub fn validate(&self, seq: Seq, wall_ns: u64) -> Result<Vec<Q>, String> {
        if self.kind != "forecast" || self.schema != 1 {
            return Err("invalid forecast schema".into());
        }
        if self.cut == 0 || self.model_training_cut > self.cut || self.cut > seq.0 {
            return Err("acausal forecast cut".into());
        }
        if self.model_bytes == 0 || self.domain.payouts()?.len() != self.probabilities.len() {
            return Err("invalid law dimension or artifact".into());
        }
        if self.domain.factors.is_empty() {
            let plan = self
                .observation
                .as_ref()
                .ok_or("delivery needs an observation plan")?;
            let menu = plan.menu.as_ref().ok_or("delivery needs a signed roster")?;
            if plan.before_ns != self.close_wall_ns
                || plan.plan_sha256 == [0; 32]
                || menu.deliveries.is_empty()
                || menu.orders.is_empty()
            {
                return Err("missing delivery or mismatched action deadline".into());
            }
        }
        if wall_ns >= self.close_wall_ns {
            return Err("forecast at or after close".into());
        }
        if self.evidence_seqs.is_empty()
            || self.evidence_seqs.windows(2).any(|p| p[0] >= p[1])
            || self.evidence_seqs.iter().any(|&s| s >= self.cut)
            || self
                .sources
                .iter()
                .any(|s| self.evidence_seqs.binary_search(&s.seq).is_err())
        {
            return Err("invalid evidence dependencies".into());
        }
        if let Some(o) = &self.observation {
            if o.plan_bytes == 0
                || o.role.is_empty()
                || o.before_ns > self.close_wall_ns
                || wall_ns >= o.before_ns
                || self.market.is_some()
                || self.calibration.is_none()
            {
                return Err("invalid observation plan or late issue".into());
            }
            if let Some(menu) = &o.menu {
                menu.validate(self)?;
            }
        }
        if let Some(m) = &self.market {
            if m.prior.bytes == 0
                || m.prior.available_ns == 0
                || m.prior.available_ns >= wall_ns
                || m.prior.sweeps == 0
                || m.prior.anchors.is_empty()
                || m.book_seqs.len() != m.prior.anchors.len()
                || m.marginals.len() != m.book_seqs.len()
                || m.book_seqs
                    .iter()
                    .any(|s| self.evidence_seqs.binary_search(s).is_err())
            {
                return Err("invalid conditioning evidence".into());
            }
            for alternative in [&m.max_entropy, &m.pairwise, &m.empirical] {
                let mut total = Q::zero();
                for raw in alternative {
                    let p = number(raw)?;
                    if p.is_negative() {
                        return Err("negative comparator mass".into());
                    }
                    total = total.add(&p);
                }
                if alternative.len() != self.probabilities.len() || total != Q::one() {
                    return Err("invalid comparator".into());
                }
            }
        }
        if let Some(reader) = &self.reading {
            if reader.decision_bytes == 0
                || reader.row_assignments.len() != self.domain.rows.len()
                || reader
                    .row_assignments
                    .iter()
                    .any(|ids| ids.is_empty() || ids.windows(2).any(|pair| pair[0] >= pair[1]))
            {
                return Err("missing, duplicated or unordered joint assignments".into());
            }
        }
        let law = self
            .probabilities
            .iter()
            .map(|v| number(v))
            .collect::<Result<Vec<_>, _>>()?;
        if law.iter().any(Q::is_negative)
            || law.iter().fold(Q::zero(), |sum, p| sum.add(p)) != Q::one()
        {
            return Err("invalid probability mass".into());
        }
        Ok(law)
    }

    pub fn record(&self, reference: ([u8; 32], u64)) -> Record {
        Record::Forecast {
            cut: Seq(self.cut),
            model_training_cut: Seq(self.model_training_cut),
            // The authoritative names and law are in the digest-bound joint manifest.
            listing_registry: String::new(),
            listing_code: String::new(),
            probabilities: Vec::new(),
            weights_sha256: self.weights_sha256,
            manifest_blob: Some(reference),
        }
    }

    pub fn load(store: &BlobStore, reference: ([u8; 32], u64)) -> Result<Self, String> {
        let bytes = store
            .get_verified(&reference.0)
            .map_err(|e| e.to_string())?;
        if u64::try_from(bytes.len()).map_err(|_| "length overflow")? != reference.1 {
            return Err("wrong manifest length".into());
        }
        let m: Self = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
        if serde_json::to_vec(&m).map_err(|e| e.to_string())? != bytes {
            return Err("noncanonical manifest".into());
        }
        store
            .verify_blob(&m.model_sha256, Some(m.model_bytes))
            .map_err(|e| e.to_string())?;
        if let Some(o) = &m.observation {
            store
                .verify_blob(&o.plan_sha256, Some(o.plan_bytes))
                .map_err(|e| e.to_string())?;
        }
        if let Some(fit) = &m.market {
            store
                .verify_blob(&fit.prior.sha256, Some(fit.prior.bytes))
                .map_err(|e| e.to_string())?;
        }
        if let Some(reader) = &m.reading {
            store
                .verify_blob(&reader.decision_id, Some(reader.decision_bytes))
                .map_err(|e| e.to_string())?;
        }
        Ok(m)
    }

    /// The book a forecast priced on is named by its observation: the book's state at a cut is
    /// a function of the tape up to that cut. A receipt can arrive after more deltas, so the
    /// book is read as it stood before the forecast's cut: its last change then must be the one
    /// the forecast priced, and the forecast must cite that cut and the snapshot the book is
    /// built on (a delta alone establishes no book).
    fn check_book(&self, book: &view::SocketBook, expected: u64) -> Result<(), String> {
        let Some(last) = book.change_before(self.cut) else {
            return Err("book differs at pricing cut".into());
        };
        if last != expected {
            return Err("book differs at pricing cut".into());
        }
        if self.evidence_seqs.binary_search(&expected).is_err()
            || self.evidence_seqs.binary_search(&book.base).is_err()
        {
            return Err("incomplete book lineage".into());
        }
        Ok(())
    }

    fn check_order_books(
        &self,
        folded: &view::Folded,
        menu: &PublicMenu,
        observed: u64,
    ) -> Result<(), String> {
        let at = view::terms::utc_from_wall_ns(observed);
        let members: Vec<_> = menu.members(&self.domain).collect();
        let mut checked = std::collections::BTreeMap::new();
        for order in &menu.orders {
            let key = (order.claim, order.origin.as_str());
            if let Some(previous) = checked.insert(key, order.book_seq) {
                if previous != order.book_seq {
                    return Err("conflicting ticket book receipts".into());
                }
                continue;
            }
            let listing = members.get(order.claim).ok_or("unknown order listing")?;
            let source = folded
                .execution_book(&order.origin, listing, &at)
                .ok_or("missing active ticket book")?;
            if let Some(mirror) = source.mirror {
                if mirror.records.is_empty() || !mirror.records.iter().all(|r| {
                    matches!(r, Mag::Small { value } if self.evidence_seqs.binary_search(value).is_ok())
                }) {
                    return Err("uncited shared book authority".into());
                }
            }
            self.check_book(source.authority, order.book_seq)?;
        }
        Ok(())
    }

    /// Check the *physical* receipt against the pre-append world, including intervening
    /// close revisions, even preliminary determinations, and explicit early closes.
    pub fn at_receipt(&self, folded: &view::Folded, seq: Seq, wall_ns: u64) -> Result<Vec<Q>, String> {
        let view = &folded.view;
        let observed = wall_ns.max(view.last_stamp().ok_or("missing prior receipt")?.wall_ns);
        let law = self.validate(seq, observed)?;
        let live = |listing: &Agreement| -> Result<(), String> {
            if view.payout_fix(listing).is_some()
                || view
                    .lifecycle_signals()
                    .get(&scoped_key(listing.id()))
                    .is_some_and(|events| {
                        events.iter().any(|e| {
                            matches!(e.kind, LifecycleKind::Closed | LifecycleKind::Finalized)
                        })
                    })
            {
                return Err("forecast follows close or determination".into());
            }
            Ok(())
        };
        let mut earliest: Option<u64> = None;
        for listing in self.domain.claims() {
            live(&listing)?;
            let at = close(view, &listing)?;
            earliest = Some(match earliest {
                Some(t) => t.min(at),
                None => at,
            });
        }
        if earliest.is_some_and(|at| at != self.close_wall_ns) {
            return Err("declared close changed".into());
        }
        if let Some(market) = &self.market {
            for (anchor, &expected) in market.prior.anchors.iter().zip(&market.book_seqs) {
                let listing = self
                    .domain
                    .claims()
                    .find(|id| scoped_key(id.id()) == anchor.claim)
                    .ok_or("anchor outside forecast domain")?;
                let book = folded
                    .market
                    .book(&anchor.origin, &listing)
                    .ok_or("missing anchor book")?;
                self.check_book(book, expected)?;
            }
        }
        if let Some(plan) = &self.observation {
            if let Some(menu) = &plan.menu {
                self.check_order_books(folded, menu, observed)?;
                let claims = self.domain.claims().count();
                let mut grids = Vec::with_capacity(menu.deliveries.len());
                for d in &menu.deliveries {
                    let id = Agreement::of(Scoped::of(&d.listing.0, &d.listing.1));
                    live(&id)?;
                    if !matches!(
                        view.scheduled_trading_close(&id),
                        view::ScheduledTradingClose::Absent
                    ) && close(view, &id)? < plan.before_ns
                    {
                        return Err("delivery intervention exceeds actual close".into());
                    }
                    let listing = view.listing(&id).ok_or("missing delivery listing")?;
                    let signed = delivery(view, &listing)?.ok_or("no signed exchange rule")?;
                    if signed.public(&d.listing) != *d {
                        return Err("changed exchange, grid or publication".into());
                    }
                    let conditions =
                        view::terms::OrderConditions::read(&listing, &signed.exchange.units)?;
                    // The signed program selects the actual mode. The public
                    // grid must support limit entry, including maker-only books.
                    conditions
                        .limit_mode(false, false)
                        .or_else(|_| conditions.limit_mode(true, false))?;
                    grids.push((conditions, signed.lot, signed.admits_sell));
                }
                for order in &menu.orders {
                    let Some(i) = order.claim.checked_sub(claims) else {
                        continue;
                    };
                    let (conditions, lot, sell) = grids.get(i).ok_or("unknown exchange")?;
                    if !order.buy && !sell {
                        return Err("sale prohibited at forecast receipt".into());
                    }
                    conditions.check_limit(
                        lot,
                        &number(&order.limit)?,
                        &number(&order.quantity)?,
                    )?;
                }
            }
        }
        self.domain.verify_grading(
            view,
            self.observation.as_ref().and_then(|o| o.menu.as_ref()),
        )?;
        Ok(law)
    }
}

pub(crate) fn event(
    env: &Envelope,
    folded: &view::Folded,
    store: Option<&BlobStore>,
) -> Result<Option<Event>, String> {
    let Record::Forecast {
        cut,
        model_training_cut,
        listing_registry,
        listing_code,
        probabilities,
        manifest_blob,
        ..
    } = &env.record
    else {
        return Err("not a forecast".into());
    };
    let law = match *manifest_blob {
        Some(reference) => {
            let m = Manifest::load(store.ok_or("missing forecast archive")?, reference)?;
            if m.record(reference) != env.record {
                return Err("forecast differs from manifest".into());
            }
            m.at_receipt(folded, env.seq, env.stamp.wall_ns)?;
            return Ok(None);
        }
        // Historical records have no reproducible issuer; never admitted to the scorecard.
        None => probabilities
            .iter()
            .map(|s| number(s))
            .collect::<Result<Vec<_>, _>>()?,
    };
    Ok(Some(Event::ForecastIssued {
        cut: cut.0,
        model_training_cut: model_training_cut.0,
        listing: Agreement::of(Scoped::of(
            listing_registry.as_bytes(),
            listing_code.as_bytes(),
        )),
        probabilities: law,
    }))
}

#[cfg(test)]
#[path = "forecast_delivery_tests.rs"]
mod delivery_tests;

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rational_wire_is_exact() {
        let third = number("1/3").unwrap();
        assert!(third.add(&third).add(&third) == Q::one());
        assert!(number("0.1").unwrap() == number("1/10").unwrap());
        for bad in ["1/0", "1/2/3", "1/", "/3", "0.5/2", "1e900", "1/-2"] {
            assert!(number(bad).is_err(), "{bad}");
        }
    }
}
