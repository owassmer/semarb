//! Registered public forecast programs. Both the arithmetic-average measurement
//! and the native joint model use one issuance and replay path. Forecasts are not
//! a rule for computing a contractual payment or authority to trade.
#[cfg(test)]
mod joint_tests;
mod rolling;

use crate::Desk;
use exact::name::{Agreement, Scoped};
use exact::num::{Mag, PosMag, Sign, Q};
use exact::schema::ParamValue;
use intake::forecast::{
    close, number, Hypothesis, NativeDomain, NativeFactor, Observation, SourceVersion, TestFamily,
};
use latent::factor::Average;
use proposer::q_to_ratio_string as ratio;
use reading::corpus::Corpus;
use serde::Deserialize;
use std::collections::BTreeSet;
use tape::blob::sha256_bytes;
use view::scoped_key;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Role {
    id: String,
    series: String,
    venue: String,
    registry: String,
    publisher: String,
    source: [String; 2],
    strike: [String; 2],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AverageProgram {
    schema: u64,
    start_s: u64,
    period_s: u64,
    lead_s: u64,
    issue_grace_s: u64,
    max_age_s: u64,
    min_span_s: u64,
    lookback_s: u64,
    average_s: u64,
    samples: usize,
    risk: String,
    floor: String,
    roles: Vec<Role>,
    operator: String,
    target: String,
    pub(super) responses: Option<super::response::Design>,
    /// Explicit, precommitted comparator per point hypothesis.
    opponents: Option<Vec<usize>>,
}

pub struct Forecast {
    pub domain: NativeDomain,
    pub observation: Observation,
    pub calibration: TestFamily,
    pub evidence: Vec<u64>,
    pub(super) prediction: Prediction,
}

fn ns(s: u64) -> Result<u64, String> {
    s.checked_mul(1_000_000_000)
        .ok_or_else(|| "observation clock overflow".to_owned())
}
fn half(q: &Q) -> Q {
    q.over(
        Sign::Pos,
        &exact::num::PosQ::whole(PosMag::after(&Mag::one())),
    )
}
fn law(p: &Q) -> [Q; 2] {
    [Q::one().sub(p), p.clone()]
}
fn divide(x: &Q, y: &Q) -> Result<Q, String> {
    let Q::Of {
        sign: Sign::Pos,
        size,
    } = y
    else {
        return Err("nonpositive event probability".into());
    };
    Ok(x.over(Sign::Pos, size))
}

pub fn protocol(plan: &[u8; 32], role: &str) -> [u8; 32] {
    let mut pre = b"semarb:observation:1\0".to_vec();
    pre.extend(plan);
    pre.extend(role.as_bytes());
    sha256_bytes(&pre)
}

pub(super) enum Prediction {
    Measured(Vec<Q>),
    /// The actual joint law used to derive this observation at its public cut.
    NativeJoint {
        law: Box<latent::JointLaw>,
        ordinary: BTreeSet<usize>,
    },
}

fn link_sources<'a>(
    evidence: &mut latent::JointEvidence,
    sources: impl IntoIterator<Item = &'a SourceVersion>,
) {
    evidence.sources.extend(
        sources
            .into_iter()
            .map(|s| ((s.registry.clone(), s.code.clone()), s.seq, s.sha256)),
    );
}

pub(super) fn joint_law(
    desk: &Desk,
    domain: &NativeDomain,
    mut evidence: latent::JointEvidence,
    conditioning: Option<latent::projection::Conditioning>,
) -> Result<latent::JointLaw, String> {
    // Each declaration already reaches its own column through state.related.
    // Co-issuance alone creates no cross-claim citation. Only additional
    // public dependencies of the joint inference belong in this set.
    for source in domain.factors.iter().flat_map(|f| &f.authority) {
        evidence.sources.remove(&(
            (source.registry.clone(), source.code.clone()),
            source.seq,
            source.sha256,
        ));
    }
    desk.latent()
        .ok_or("missing native model")?
        .conditioned(
            desk.state().ok_or("missing native state")?,
            desk.view(),
            latent::JointDomain {
                claims: domain.claims().collect(),
                outcomes: domain.payouts()?,
            },
            conditioning,
            evidence,
        )
        .map_err(|e| e.to_string())
}

pub struct Program {
    identity: ([u8; 32], u64),
    source: Source,
}

enum Source {
    Average(Box<AverageProgram>),
    Joint(JointProgram),
    Rolling(Box<rolling::Schedule>),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JointProgram {
    schema: u64,
    risk: String,
    roles: Vec<JointRole>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JointRole {
    id: String,
    windows: Vec<Window>,
    responses: super::response::Design,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Window {
    from_ns: u64,
    before_ns: u64,
    domain: NativeDomain,
    hypotheses: Vec<Hypothesis>,
}

impl Program {
    /// Digest of the exact schedule bytes used to derive this program.
    pub fn plan_sha256(&self) -> [u8; 32] {
        self.identity.0
    }

    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
        #[derive(Deserialize)]
        struct Header {
            schema: u64,
        }
        let h: Header = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        let source = match h.schema {
            1 => Source::Average(Box::new(AverageProgram::parse(bytes)?)),
            2 => Source::Joint(JointProgram::parse(bytes)?),
            3 | 4 => Source::Rolling(Box::new(rolling::Schedule::parse(bytes)?)),
            _ => return Err("unknown forecast schedule schema".into()),
        };
        Ok(Self {
            source,
            identity: (
                sha256_bytes(bytes),
                u64::try_from(bytes.len()).map_err(|e| e.to_string())?,
            ),
        })
    }
    pub(super) fn role_count(&self) -> usize {
        match &self.source {
            Source::Average(p) => p.roles.len(),
            Source::Joint(p) => p.roles.len(),
            Source::Rolling(_) => 1,
        }
    }
    pub(super) fn responses(
        self,
        obs: &Observation,
        domain: &NativeDomain,
    ) -> Result<Option<super::response::Design>, String> {
        let role = obs.role.as_str();
        if obs.menu.is_some() && !matches!(self.source, Source::Rolling(_)) {
            return Err("unexpected public menu".into());
        }
        match self.source {
            Source::Average(p) if p.roles.iter().any(|r| r.id == role) => Ok(p.responses),
            Source::Average(_) => Err("unregistered measurement role".into()),
            Source::Rolling(p) => p.realized(role, domain, obs.menu.as_ref()),
            Source::Joint(p) => p
                .roles
                .into_iter()
                .find(|r| r.id == role)
                .map(|r| Some(r.responses))
                .ok_or_else(|| "unregistered joint role".into()),
        }
    }
    pub fn derive(
        &self,
        desk: &Desk,
        reference: ([u8; 32], u64),
        role_id: &str,
        code: &[u8],
        previous: Option<[u8; 32]>,
    ) -> Result<Forecast, String> {
        if self.identity != reference {
            return Err("foreign observation program".into());
        }
        match &self.source {
            Source::Average(p) => p.derive(desk, reference, role_id, code, previous),
            Source::Joint(p) => p.derive(desk, reference, role_id, code, previous),
            Source::Rolling(p) => p.derive(desk, reference, role_id, Some(code), previous),
        }
    }
    pub(crate) fn check_population(
        &self,
        w: &super::calibration::ShadowAssessment,
    ) -> Result<(), String> {
        match &self.source {
            Source::Average(p) => p.check_population(w),
            Source::Rolling(p) => p.check_population(w, self.identity),
            Source::Joint(p) => {
                let obs = w
                    .current
                    .manifest
                    .observation
                    .as_ref()
                    .ok_or("no observation")?;
                let role = p.role(&obs.role)?;
                for (i, issue) in w
                    .history
                    .iter()
                    .map(|s| &s.issue)
                    .chain(std::iter::once(&w.current))
                    .enumerate()
                {
                    let m = &issue.manifest;
                    let registered = role.windows.get(i).ok_or("extra joint issue")?;
                    let o = m.observation.as_ref().ok_or("missing joint registration")?;
                    if (o.plan_sha256, o.plan_bytes) != self.identity
                        || o.role != role.id
                        || m.domain != registered.domain
                        || o.before_ns != registered.before_ns
                        || issue.wall_ns < registered.from_ns
                        || issue.wall_ns >= registered.before_ns
                    {
                        return Err("missing, substituted or mistimed joint issue".into());
                    }
                }
                Ok(())
            }
        }
    }
}

impl JointProgram {
    fn parse(bytes: &[u8]) -> Result<Self, String> {
        let p: Self = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        let risk = number(&p.risk)?;
        if p.schema != 2
            || p.roles.is_empty()
            || !risk.is_positive()
            || !Q::one().sub(&risk).is_positive()
        {
            return Err("invalid joint risk or population".into());
        }
        let mut ids = BTreeSet::new();
        for role in &p.roles {
            if role.id.is_empty()
                || !ids.insert(&role.id)
                || role.windows.is_empty()
                || role
                    .windows
                    .windows(2)
                    .any(|w| w[0].before_ns > w[1].from_ns)
            {
                return Err("ambiguous joint schedule".into());
            }
            let family = &role.windows[0].hypotheses;
            if family.is_empty() || family.windows(2).any(|h| h[0].id >= h[1].id) {
                return Err("unordered joint hypotheses".into());
            }
            for w in &role.windows {
                w.domain.payouts()?;
                if w.from_ns >= w.before_ns
                    || !w
                        .hypotheses
                        .iter()
                        .map(|h| h.id)
                        .eq(family.iter().map(|h| h.id))
                    || w.hypotheses.iter().any(|h| {
                        h.vertices.is_empty()
                            || h.e.len() != w.domain.rows.len()
                            || h.vertices.iter().any(|v| v.len() != w.domain.rows.len())
                    })
                {
                    return Err("invalid joint window or calibration coordinates".into());
                }
            }
        }
        Ok(p)
    }
    fn role(&self, id: &str) -> Result<&JointRole, String> {
        self.roles
            .iter()
            .find(|r| r.id == id)
            .ok_or_else(|| "foreign joint role".into())
    }
    fn derive(
        &self,
        desk: &Desk,
        reference: ([u8; 32], u64),
        id: &str,
        code: &[u8],
        previous: Option<[u8; 32]>,
    ) -> Result<Forecast, String> {
        let role = self.role(id)?;
        let view = desk.view();
        let now = view.last_stamp().ok_or("missing issue clock")?.wall_ns;
        let (i, w) = role
            .windows
            .iter()
            .enumerate()
            .find(|(_, w)| w.from_ns <= now && now < w.before_ns)
            .ok_or("no current joint window")?;
        if (i == 0) != previous.is_none() {
            return Err("disconnected joint population".into());
        }
        let blobs = desk.blob_store();
        let corpus = Corpus::from_view_with_loader(view, |digest| blobs.get_verified(digest))?;
        let domain = crate::economic::shadow::native_domain(view, &corpus, &w.domain)?;
        if domain != w.domain
            || domain
                .claims()
                .next()
                .is_none_or(|claim| claim.id().code() != code)
        {
            return Err("changed joint domain or foreign anchor".into());
        }
        for claim in domain.claims() {
            if w.before_ns > close(view, &claim)? || view.payout_fix(&claim).is_some() {
                return Err("joint window outlives an open claim".into());
            }
        }
        let evidence = role.responses.book_evidence(view, &domain)?;
        let law = joint_law(desk, &domain, latent::JointEvidence::default(), None)?;
        Ok(Forecast {
            domain,
            observation: Observation {
                plan_sha256: reference.0,
                plan_bytes: reference.1,
                role: id.to_owned(),
                before_ns: w.before_ns,
                menu: None,
            },
            calibration: TestFamily {
                protocol: protocol(&reference.0, id),
                risk: self.risk.clone(),
                previous,
                hypotheses: w.hypotheses.clone(),
            },
            prediction: Prediction::NativeJoint {
                law: Box::new(law),
                ordinary: BTreeSet::new(),
            },
            evidence,
        })
    }
}

impl AverageProgram {
    fn parse(bytes: &[u8]) -> Result<Self, String> {
        let p: Self = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        let mut ids = BTreeSet::new();
        if p.schema != 1
            || p.opponents.as_ref().is_some_and(|ids| {
                ids.len() != 3 || ids.iter().enumerate().any(|(i, j)| *j >= 3 || i == *j)
            })
            || p.period_s == 0
            || p.roles.is_empty()
            || p.operator.is_empty()
            || p.target.is_empty()
            || p.roles
                .iter()
                .any(|r| r.id.is_empty() || r.series.is_empty() || !ids.insert(&r.id))
            || p.samples == 0
            || p.average_s == 0
            || p.lead_s >= p.period_s
            || p.lead_s
                .checked_sub(p.issue_grace_s)
                .is_none_or(|remaining| remaining < p.average_s)
            || p.issue_grace_s == 0
            || p.min_span_s > p.lookback_s
            || p.min_span_s == 0
            || p.max_age_s == 0
        {
            return Err("invalid registered observation schedule".into());
        }
        let risk = number(&p.risk)?;
        let floor = number(&p.floor)?;
        if !risk.is_positive()
            || !Q::one().sub(&risk).is_positive()
            || floor.is_negative()
            || !Q::one().sub(&floor).is_positive()
        {
            return Err("invalid registered test bound".into());
        }
        Ok(p)
    }

    /// A missing trial is not evidence. This checks the entire registered
    /// sequence for the current role, independently of the caller's tail.
    /// The caller still has to license the population and the measurement.
    pub(super) fn check_population(
        &self,
        w: &super::calibration::ShadowAssessment,
    ) -> Result<(), String> {
        let current = w
            .current
            .manifest
            .observation
            .as_ref()
            .ok_or("no program")?;
        let mut expected = self.start_s;
        for issue in w
            .history
            .iter()
            .map(|s| &s.issue)
            .chain(std::iter::once(&w.current))
        {
            let m = &issue.manifest;
            let o = m
                .observation
                .as_ref()
                .ok_or("unregistered issue in observation chain")?;
            expected = expected
                .checked_add(self.period_s)
                .ok_or("calendar overflow")?;
            if o.role != current.role
                || o.plan_sha256 != current.plan_sha256
                || m.close_wall_ns != ns(expected)?
                || issue.wall_ns < ns(expected.checked_sub(self.lead_s).ok_or("bad lead")?)?
                || issue.wall_ns >= o.before_ns
            {
                return Err("missing or mistimed registered trial".into());
            }
        }
        Ok(())
    }

    pub fn derive(
        &self,
        desk: &Desk,
        reference: ([u8; 32], u64),
        role_id: &str,
        code: &[u8],
        previous: Option<[u8; 32]>,
    ) -> Result<Forecast, String> {
        let role = self
            .roles
            .iter()
            .find(|r| r.id == role_id)
            .ok_or("foreign observation role")?;
        let view = desk.view();
        let claim = Agreement::of(Scoped::of(role.registry.as_bytes(), code));
        let deadline = close(view, &claim)?;
        let since = deadline
            .checked_sub(ns(self.start_s)?)
            .ok_or("outside observation horizon")?;
        if since == 0 || !since.is_multiple_of(ns(self.period_s)?) {
            return Err("unscheduled expiry".into());
        }
        let start = deadline
            .checked_sub(ns(self.lead_s)?)
            .ok_or("issue clock")?;
        let before_ns = start
            .checked_add(ns(self.issue_grace_s)?)
            .ok_or("issue deadline")?;
        let settlement = deadline
            .checked_sub(ns(self.average_s)?)
            .ok_or("averaging clock")?;
        let listing = view.listing(&claim).ok_or("missing declaration")?;
        let mut strikes = Vec::new();
        let mut authority = Vec::new();
        for p in &listing.params {
            if p.quantity.id().registry() == role.strike[0].as_bytes()
                && p.quantity.id().code() == role.strike[1].as_bytes()
            {
                let ParamValue::Scalar { value } = &p.value else {
                    return Err("non-scalar threshold".into());
                };
                strikes.push(value.clone());
            }
            if let ParamValue::Inline { source, text } = &p.value {
                let sha256 = sha256_bytes(text.bytes());
                for record in &listing.records {
                    let seq = super::journal::ordinal(record)?;
                    if view.has_inline_source_receipt(source, &sha256, seq) {
                        authority.push(SourceVersion {
                            registry: source.id().registry().to_vec(),
                            code: source.id().code().to_vec(),
                            sha256,
                            seq,
                        });
                        break;
                    }
                }
            }
        }
        let [strike] = strikes.as_slice() else {
            return Err("ambiguous or absent threshold".into());
        };
        let book = view.book(&role.venue, &claim).ok_or("no component depth")?;
        let bid = book.bids.first().ok_or("empty bid")?;
        let ask = book.asks.first().ok_or("empty ask")?;
        if !bid.qty.is_positive()
            || !ask.qty.is_positive()
            || !ask.price.sub(&bid.price).is_positive()
            || bid.price.is_negative()
            || Q::one().sub(&ask.price).is_negative()
            || view.is_in_maintenance(&role.venue)
        {
            return Err("unusable execution touch".into());
        }
        let source = Agreement::of(Scoped::of(
            role.source[0].as_bytes(),
            role.source[1].as_bytes(),
        ));
        let quote = view
            .top_quote(&role.publisher, &source)
            .ok_or("no measurement")?;
        let now = book.updated_at.wall_ns.max(quote.updated_at.wall_ns);
        for at in [book.updated_at.wall_ns, quote.updated_at.wall_ns] {
            if at < start || at >= before_ns || now - at > ns(self.max_age_s)? {
                return Err("measurement outside issue interval".into());
            }
        }
        let (physical, mut evidence) = desk
            .state()
            .ok_or("no source state")?
            .market()
            .average_above(
                view,
                &role.publisher,
                &source,
                &Average {
                    start_ns: settlement,
                    length_ns: ns(self.average_s)?,
                    samples: self.samples,
                    strike: strike.clone(),
                    lookback_ns: ns(self.lookback_s)?,
                    min_span_ns: ns(self.min_span_s)?,
                    max_age_ns: ns(self.max_age_s)?,
                },
            )
            .map_err(|e| format!("source history: {e:?}"))?;
        for cut in &book.records {
            evidence.push(super::journal::ordinal(cut)?);
        }
        let market = half(&bid.price.add(&ask.price));
        let mixture = half(&physical.add(&market));
        let points = [market, physical, mixture.clone()];
        let mut hypotheses = Vec::new();
        for (i, p) in points.iter().enumerate() {
            let alternative = match &self.opponents {
                Some(ids) => points[ids[i]].clone(),
                None => half(&points[(i + 1) % 3].add(&points[(i + 2) % 3])),
            };
            let vector = law(p);
            let e = law(&alternative)
                .iter()
                .zip(&vector)
                .map(|(x, y)| divide(x, y).map(|v| ratio(&v)))
                .collect::<Result<Vec<_>, _>>()?;
            hypotheses.push(Hypothesis {
                id: [u8::try_from(i + 1).map_err(|_| "role")?; 32],
                vertices: vec![vector.iter().map(ratio).collect()],
                e,
                floor: self.floor.clone(),
            });
        }
        let calibration = TestFamily {
            protocol: protocol(&reference.0, role_id),
            risk: self.risk.clone(),
            previous,
            hypotheses,
        };
        let proposal = NativeDomain {
            factors: vec![NativeFactor {
                grading: None,
                id: role_id.to_owned(),
                asset: cash_asset(&listing.params)?,
                claims: vec![scoped_key(claim.id())],
                outcomes: vec![vec!["0".into()], vec!["1".into()]],
                authority,
            }],
            rows: vec![vec![0], vec![1]],
        };
        let domain =
            crate::economic::shadow::native_domain(view, &Corpus::from_view(view), &proposal)?;
        if let Some(design) = &self.responses {
            evidence.extend(design.book_evidence(view, &domain)?);
            evidence.sort_unstable();
            evidence.dedup();
        }
        let observation = Observation {
            plan_sha256: reference.0,
            plan_bytes: reference.1,
            role: role_id.to_owned(),
            before_ns,
            menu: None,
        };
        Ok(Forecast {
            domain,
            observation,
            calibration,
            evidence,
            prediction: Prediction::Measured(law(&mixture).to_vec()),
        })
    }
}

fn cash_asset(params: &[exact::schema::Param]) -> Result<view::Key, String> {
    let mut units = BTreeSet::new();
    let mut unit_payout = false;
    for p in params {
        if p.quantity.id().code() == b"quote_currency" {
            if let ParamValue::Asset { asset } = &p.value {
                units.insert(scoped_key(asset.id()));
            }
        }
        if p.quantity.id().code() == b"notional value"
            && matches!(&p.value,ParamValue::Scalar{value} if *value==Q::one())
        {
            unit_payout = true;
        }
    }
    if !unit_payout || units.len() != 1 {
        return Err("expected a unique quoted unit claim".into());
    }
    units.pop_first().ok_or_else(|| "missing currency".into())
}
