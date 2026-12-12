//! Public arithmetic-average observation program. Forecast hypotheses, not
//! a rule for computing a contractual payment or authority to trade.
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
pub struct Program {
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
    pub probabilities: Vec<Q>,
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

impl Program {
    pub(super) fn role_count(&self)->usize {self.roles.len()}
    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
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
            design.check(view, &domain)?;
        }
        let observation = Observation {
            plan_sha256: reference.0,
            plan_bytes: reference.1,
            role: role_id.to_owned(),
            before_ns,
        };
        Ok(Forecast {
            domain,
            observation,
            calibration,
            evidence,
            probabilities: law(&mixture).to_vec(),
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
