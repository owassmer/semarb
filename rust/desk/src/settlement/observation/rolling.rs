//! Precommit a population rule, not the sequence numbers of future listings.
//! Reconstruct the whole portfolio at the original cut. Never pick a sibling
//! on price, account eligibility, later settlement or an operator's ticker.
use super::super::{
    calibration::ShadowAssessment,
    journal::Journal,
    response::{Design, Portfolio},
};
use super::*;
use view::{Listing, View};

type Ref = ([u8; 32], u64);
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Schedule {
    schema: u64,
    role: String,
    first_ns: u64,
    period_ns: u64,
    width_ns: u64,
    /// Re-price the same expiry at disjoint predeclared decision times.
    cadence_ns: u64,
    windows_per_period: u64,
    risk: String,
    floor: String,
    contamination: String,
    learning_rate: f64,
    claims: Vec<Selector>,
    /// Alternative to named coordinates: rank every native interval proposal
    /// in this settlement unit at the cut, without a ticker whitelist.
    interval_unit: Option<[String; 2]>,
    #[serde(default)]
    require_trigger: bool,
    /// Joint settlement coordinates, not a product of marginal forecasts.
    payouts: Vec<Vec<String>>,
    portfolio: Portfolio,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Selector {
    registry: String,
    close_after_ns: u64,
    terms: Vec<Term>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Term {
    name: [String; 2],
    value: Match,
}
#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Match {
    Agreement([String; 2]),
    Quantity([String; 2]),
    Scalar(String),
    Flag(bool),
}
fn named(id: &Scoped, key: &[String; 2]) -> bool {
    id.registry() == key[0].as_bytes() && id.code() == key[1].as_bytes()
}
impl Selector {
    fn matches(&self, l: &Listing) -> Result<bool, String> {
        if l.agreement.id().registry() != self.registry.as_bytes() {
            return Ok(false);
        }
        for t in &self.terms {
            let mut found = false;
            for p in l.params.iter().filter(|p| named(p.quantity.id(), &t.name)) {
                let agrees = match (&t.value, &p.value) {
                    (Match::Agreement(k), ParamValue::Agreement { agreement }) => {
                        named(agreement.id(), k)
                    }
                    (Match::Quantity(k), ParamValue::Quantity { quantity }) => {
                        named(quantity.id(), k)
                    }
                    (Match::Scalar(raw), ParamValue::Scalar { value }) => number(raw)? == *value,
                    (Match::Flag(b), ParamValue::Flag { value }) => b == value,
                    _ => false,
                };
                if !agrees {
                    return Ok(false);
                }
                found = true;
            }
            if !found {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

struct Selection {
    domain: NativeDomain,
    permitted: BTreeSet<usize>,
    records: Vec<u64>,
}
impl Selection {
    fn unconditioned(domain: NativeDomain) -> Self {
        Self {
            domain,
            permitted: BTreeSet::new(),
            records: Vec::new(),
        }
    }
    fn condition(
        &mut self,
        t: &crate::economic::interval::Trigger,
        cut: u64,
    ) -> Result<(), String> {
        if t.seq >= cut
            || t.sources.iter().any(|s| s.seq >= cut)
            || !t
                .sources
                .iter()
                .any(|s| s.seq == t.seq && s.sha256 == t.sha256)
            || t.ordinary.is_empty()
        {
            return Err("missing or acausal public trigger".into());
        }
        let grades = self.domain.payouts()?;
        for row in &t.ordinary {
            self.permitted.insert(
                grades
                    .iter()
                    .position(|g| g == row)
                    .ok_or("unrepresented trigger grade")?,
            );
        }
        self.records = t.sources.iter().map(|s| s.seq).collect();
        let key = sha256_bytes(
            &serde_json::to_vec(&(t.seq, t.sha256, &t.sources, &self.permitted))
                .map_err(|e| e.to_string())?,
        );
        for f in &mut self.domain.factors {
            f.id.push(':');
            f.id.push_str(&tape::blob::digest_hex(&key));
        }
        Ok(())
    }
}
#[cfg(test)]
#[test]
fn conditional_image_binds_every_source_and_keeps_review() -> Result<(), String> {
    let source = SourceVersion {
        registry: b"public".to_vec(),
        code: b"hourly".to_vec(),
        seq: 7,
        sha256: [1; 32],
    };
    let d = NativeDomain {
        factors: vec![NativeFactor {
            id: "ordinal".into(),
            asset: (b"asset".to_vec(), b"USD".to_vec()),
            claims: vec![(b"venue".to_vec(), b"contract".to_vec())],
            outcomes: vec![vec!["0".into()], vec!["1".into()]],
            authority: vec![source.clone()],
        }],
        rows: vec![vec![0], vec![1]],
    };
    let mut t = crate::economic::interval::Trigger {
        seq: 7,
        sha256: source.sha256,
        ordinary: vec![vec![Q::one()]; 2],
        sources: vec![source],
    };
    let mut s = Selection::unconditioned(d.clone());
    assert!(s.condition(&t, 7).is_err());
    s.condition(&t, 8)?;
    assert_eq!(s.permitted, BTreeSet::from([1]));
    assert!(s.domain.payouts()? == d.payouts()? && s.domain != d);
    t.sha256 = [2; 32];
    assert!(Selection::unconditioned(d.clone())
        .condition(&t, 8)
        .is_err());
    t.sources[0].sha256 = t.sha256;
    t.ordinary = vec![vec![Q::from_u64(2)]];
    assert!(Selection::unconditioned(d).condition(&t, 8).is_err());
    Ok(())
}
impl Schedule {
    pub(super) fn parse(bytes: &[u8]) -> Result<Self, String> {
        let p: Self = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        let span = p
            .windows_per_period
            .checked_sub(1)
            .and_then(|i| i.checked_mul(p.cadence_ns))
            .and_then(|t| t.checked_add(p.width_ns))
            .ok_or("invalid calendar span")?;
        if p.schema != 3
            || p.role.is_empty()
            || p.first_ns == 0
            || p.width_ns == 0
            || p.width_ns > p.cadence_ns
            || span > p.period_ns
            || p.claims.is_empty() != p.interval_unit.is_some()
            || (p.require_trigger && p.interval_unit.is_none())
            || p.claims
                .iter()
                .any(|c| c.close_after_ns < span || c.registry.is_empty() || c.terms.is_empty())
            || !p.learning_rate.is_finite()
            || p.learning_rate <= 0.0
            || p.payouts.is_empty()
            || p.payouts.iter().any(|row| {
                row.is_empty()
                    || row.len() != p.payouts[0].len()
                    || (!p.claims.is_empty() && row.len() != p.claims.len())
            })
        {
            return Err("invalid rolling portfolio schedule".into());
        }
        for x in [&p.risk, &p.floor, &p.contamination] {
            let q = number(x)?;
            if !q.is_positive() || !Q::one().sub(&q).is_positive() {
                return Err("expected a strict unit fraction".into());
            }
        }
        p.menu(&p.role)?;
        Ok(p)
    }
    pub(super) fn menu(&self, role: &str) -> Result<Design, String> {
        if role != self.role {
            return Err("foreign rolling portfolio".into());
        }
        self.portfolio.design(self.payouts.len())
    }
    fn window(&self, i: u64) -> Result<(u64, u64), String> {
        let from = self
            .period_ns
            .checked_mul(i / self.windows_per_period)
            .and_then(|x| self.first_ns.checked_add(x))
            .and_then(|x| x.checked_add((i % self.windows_per_period) * self.cadence_ns))
            .ok_or("calendar overflow")?;
        Ok((
            from,
            from.checked_add(self.width_ns)
                .ok_or("calendar end overflow")?,
        ))
    }
    pub(super) fn check_population(&self, w: &ShadowAssessment, id: Ref) -> Result<(), String> {
        for (i, issue) in w
            .history
            .iter()
            .map(|s| &s.issue)
            .chain(std::iter::once(&w.current))
            .enumerate()
        {
            let (start, end) = self.window(u64::try_from(i).map_err(|_| "calendar count")?)?;
            let o = issue
                .manifest
                .observation
                .as_ref()
                .ok_or("missing portfolio schedule")?;
            if (o.plan_sha256, o.plan_bytes) != id
                || o.role != self.role
                || o.before_ns != end
                || issue.wall_ns < start
                || issue.wall_ns >= end
            {
                return Err("missing, repeated or mistimed rolling portfolio".into());
            }
        }
        Ok(())
    }
    fn domain(&self, view: &View, start: u64, before: u64) -> Result<Selection, String> {
        if let Some(unit) = &self.interval_unit {
            let scan = crate::economic::interval::scan(view)?;
            let mut best: Option<(Q, Selection)> = None;
            for p in &scan.proposals {
                if p.legs.len() != self.payouts[0].len()
                    || p.legs.iter().any(|l| {
                        l.close_ns < before
                            || l.asset.0 != unit[0].as_bytes()
                            || l.asset.1 != unit[1].as_bytes()
                    })
                {
                    continue;
                }
                let selected = p
                    .legs
                    .iter()
                    .map(|l| view.listing(&Agreement::of(Scoped::of(&l.listing.0, &l.listing.1))))
                    .collect();
                let domain = self.bind(view, selected)?;
                if !self.portfolio.matches(view, &domain, &p.legs)? {
                    continue;
                }
                let grades = domain.payouts()?;
                if p.ordinary.iter().any(|row| !grades.contains(row)) {
                    continue;
                }
                // Rank public observation targets only. Pricing uses all the
                // registered review rows, execution events and keeper funds.
                let mut selected = Selection::unconditioned(domain);
                let rows = if self.require_trigger {
                    let Some(t) = p.publication.as_ref() else {
                        continue;
                    };
                    // Retain an independently adverse review grade even
                    // if all ordinary cells pay the same amount.
                    if !grades.iter().any(|row| {
                        row.iter().zip(&p.legs).all(|(x, l)| {
                            if l.side == exact::schema::Side::Buy {
                                x.is_zero()
                            } else {
                                x == &l.full
                            }
                        })
                    }) {
                        continue;
                    }
                    selected.condition(t, view.cut_u64())?;
                    &t.ordinary
                } else {
                    &p.ordinary
                };
                let ordinary = rows
                    .iter()
                    .map(|row| {
                        p.legs.iter().zip(row).fold(Q::zero(), |s, (l, x)| {
                            let amount = if l.side == exact::schema::Side::Buy {
                                x.clone()
                            } else {
                                l.full.sub(x)
                            };
                            s.add(&l.quantity.mul(&amount))
                        })
                    })
                    .reduce(|a, b| a.min(&b))
                    .ok_or("missing ordered cells")?;
                let debit = number(
                    p.receipt["gross_draw"]
                        .as_str()
                        .ok_or("missing discovery debit")?,
                )?;
                let net = ordinary.sub(&debit);
                if best
                    .as_ref()
                    .is_none_or(|(value, _)| net.sub(value).is_positive())
                {
                    best = Some((net, selected));
                }
            }
            return best.map(|(_, d)| d).ok_or_else(|| {
                format!(
                    "no matching executable interval roster: {} proposals, {} source reports",
                    scan.proposals.len(),
                    scan.reports.len()
                )
            });
        }
        let mut selected = vec![None; self.claims.len()];
        for listing in view.resolved_listings() {
            for (i, selector) in self.claims.iter().enumerate() {
                if !selector.matches(&listing)? {
                    continue;
                }
                let expected = start
                    .checked_add(selector.close_after_ns)
                    .ok_or("contract calendar overflow")?;
                if close(view, &listing.agreement)? == expected
                    && selected[i].replace(listing.clone()).is_some()
                {
                    return Err(format!("ambiguous portfolio coordinate {i}"));
                }
            }
        }
        self.bind(view, selected).map(Selection::unconditioned)
    }
    fn bind(&self, view: &View, selected: Vec<Option<Listing>>) -> Result<NativeDomain, String> {
        let mut factors = Vec::new();
        let mut rows = vec![Vec::new(); self.payouts.len()];
        for (column, listing) in selected.into_iter().enumerate() {
            let l = listing
                .ok_or_else(|| format!("no declaration for portfolio coordinate {column}"))?;
            if view.payout_fix(&l.agreement).is_some() {
                return Err("portfolio already fixed".into());
            }
            let authority = crate::economic::interval::evidence(view, &l)?;
            let mut outcomes = Vec::new();
            for (row, payout) in rows.iter_mut().zip(&self.payouts) {
                let value = vec![ratio(&number(&payout[column])?)];
                row.push(match outcomes.iter().position(|r| *r == value) {
                    Some(i) => i,
                    None => {
                        outcomes.push(value);
                        outcomes.len() - 1
                    }
                });
            }
            let asset =
                crate::economic::quote_asset(&l).ok_or("missing portfolio settlement unit")?;
            factors.push(NativeFactor {
                id: format!("{}:{column}", self.role),
                asset: scoped_key(asset.id()),
                claims: vec![scoped_key(l.agreement.id())],
                outcomes,
                authority,
            });
        }
        crate::economic::shadow::native_domain(
            view,
            &Corpus::from_view(view),
            &NativeDomain { factors, rows },
        )
    }
    /// K contains (1-epsilon)P + epsilon R for *any* joint law R on the
    /// registered grades. Normalize a uniform challenger against the most
    /// adverse vertex so the expected test factor is <=1 throughout K.
    fn family(
        &self,
        desk: &Desk,
        selected: &Selection,
        id: Ref,
        previous: Option<[u8; 32]>,
    ) -> Result<TestFamily, String> {
        let domain = &selected.domain;
        let query = latent::JointDomain {
            claims: domain.claims().collect(),
            outcomes: domain.payouts()?,
        };
        let law = desk
            .latent()
            .ok_or("missing native model")?
            .conditioned(
                desk.state().ok_or("missing native state")?,
                desk.view(),
                query,
                None,
            )
            .map_err(|e| e.to_string())?;
        let eps = number(&self.contamination)?;
        let base: Vec<_> = law
            .probabilities
            .iter()
            .map(|q| q.mul(&Q::one().sub(&eps)))
            .collect();
        // A publisher restricts the ordinary image, not the relative
        // weights of its cells. Keep every coupling, and let the residual
        // budget concentrate on any registered joint grade (including review).
        let bases = if selected.permitted.is_empty() {
            vec![base.clone()]
        } else {
            selected
                .permitted
                .iter()
                .map(|i| {
                    let mut row = vec![Q::zero(); base.len()];
                    row[*i] = Q::one().sub(&eps);
                    row
                })
                .collect()
        };
        let mut vertices = Vec::new();
        for b in bases {
            for i in 0..b.len() {
                let mut row = b.clone();
                row[i] = row[i].add(&eps);
                vertices.push(row);
            }
        }
        let scores: Vec<_> = base
            .iter()
            .map(|p| divide(&Q::one(), &p.add(&eps)))
            .collect::<Result<_, _>>()?;
        let max = vertices
            .iter()
            .map(|v| {
                scores
                    .iter()
                    .zip(v)
                    .fold(Q::zero(), |s, (a, b)| s.add(&a.mul(b)))
            })
            .reduce(|a, b| a.max(&b))
            .ok_or("empty hypothesis")?;
        let e = scores
            .iter()
            .map(|s| divide(s, &max).map(|x| ratio(&x)))
            .collect::<Result<_, _>>()?;
        let protocol = protocol(&id.0, &self.role);
        Ok(TestFamily {
            protocol,
            risk: self.risk.clone(),
            previous,
            hypotheses: vec![Hypothesis {
                id: protocol,
                vertices: vertices
                    .iter()
                    .map(|row| row.iter().map(ratio).collect())
                    .collect(),
                floor: self.floor.clone(),
                e,
            }],
        })
    }
    pub(super) fn derive(
        &self,
        desk: &Desk,
        id: Ref,
        role: &str,
        anchor: Option<&[u8]>,
        previous: Option<[u8; 32]>,
    ) -> Result<Forecast, String> {
        let view = desk.view();
        let now = view.last_stamp().ok_or("no portfolio clock")?.wall_ns;
        let time = now
            .checked_sub(self.first_ns)
            .ok_or("calendar has not opened")?;
        let cycle = time / self.period_ns;
        let number = (time % self.period_ns) / self.cadence_ns;
        if number >= self.windows_per_period {
            return Err("outside registered windows".into());
        }
        let i = cycle
            .checked_mul(self.windows_per_period)
            .and_then(|x| x.checked_add(number))
            .ok_or("calendar overflow")?;
        let (start, before_ns) = self.window(i)?;
        if now >= before_ns || (i == 0) != previous.is_none() {
            return Err("outside continuous portfolio population".into());
        }
        let selected = self.domain(view, start - number * self.cadence_ns, before_ns)?;
        let domain = &selected.domain;
        if anchor.is_some_and(|code| domain.claims().next().is_none_or(|c| c.id().code() != code)) {
            return Err("foreign portfolio anchor".into());
        }
        let mut evidence = self.menu(role)?.book_evidence(view, domain)?;
        evidence.extend_from_slice(&selected.records);
        evidence.sort_unstable();
        evidence.dedup();
        let calibration = self.family(desk, &selected, id, previous)?;
        Ok(Forecast {
            observation: Observation {
                plan_sha256: id.0,
                plan_bytes: id.1,
                role: self.role.clone(),
                before_ns,
            },
            prediction: Prediction::NativeJoint,
            domain: selected.domain,
            calibration,
            evidence,
        })
    }
}
impl Program {
    pub(crate) fn recheck_publication(
        &self,
        view: &View,
        m: &intake::forecast::Manifest,
    ) -> Result<(), String> {
        if let Source::Rolling(p) = &self.source {
            if p.require_trigger {
                let o = m.observation.as_ref().ok_or("missing public selection")?;
                let current = p.domain(view, p.first_ns, o.before_ns)?;
                if current.domain != m.domain
                    || current
                        .records
                        .iter()
                        .any(|s| m.evidence_seqs.binary_search(s).is_err())
                {
                    return Err("public conditional image or roster changed".into());
                }
            }
        }
        Ok(())
    }
    /// Public readiness only. No prediction, historical license, WAL append
    /// or assignment of a physical intervention identity.
    pub fn inspect_rolling(&self, view: &View) -> Result<serde_json::Value, String> {
        use serde_json::json;
        let Source::Rolling(p) = &self.source else {
            return Err("a rolling schedule is required".into());
        };
        let now = view.last_stamp().ok_or("empty portfolio tape")?.wall_ns;
        let mut index = match now.checked_sub(p.first_ns) {
            None => 0,
            Some(elapsed) => (elapsed / p.period_ns)
                .checked_mul(p.windows_per_period)
                .and_then(|i| {
                    i.checked_add(
                        ((elapsed % p.period_ns) / p.cadence_ns).min(p.windows_per_period - 1),
                    )
                })
                .ok_or("calendar index overflow")?,
        };
        if now >= p.window(index)?.1 {
            index = index.checked_add(1).ok_or("next calendar overflow")?;
        }
        let (start, end) = p.window(index)?;
        let base = p.window(index - index % p.windows_per_period)?.0;
        let scan = crate::economic::interval::scan(view)?;
        let mut output = json!({"cut":view.cut_u64(),"time":now,"role":p.role,"inspection_window":[start,end],"books":view.books().len(),"tops":view.top_quotes().len(),"intervals":scan.proposals.iter().map(|p|&p.receipt).collect::<Vec<_>>(),"reports":scan.reports});
        let ready = p.domain(view, base, end).and_then(|selected| {
            output["domain"] = json!(selected.domain);
            output["trigger_records"] = json!(selected.records);
            output["ordinary_grades"] = json!(selected.permitted);
            p.menu(&p.role)?.book_evidence(view, &selected.domain)
        });
        match ready {
            Ok(v) => output["book_evidence"] = json!(v),
            Err(e) => output["refused"] = json!(e),
        }
        Ok(output)
    }
    /// Advance the same learner used to issue. A restart replays each lesson
    /// at its first complete grade, not in a batch chosen at restart time.
    pub fn advance_rolling(
        &self,
        journal: &mut Journal,
    ) -> Result<(u64, usize, Option<Forecast>), String> {
        let Source::Rolling(p) = &self.source else {
            return Err("a rolling schedule is required".into());
        };
        let trained = journal.train_through_tail(p.learning_rate)?;
        let desk = journal.desk();
        let cut = desk.view().cut_u64();
        let now = desk
            .view()
            .last_stamp()
            .ok_or("no portfolio clock")?
            .wall_ns;
        let mut count = 0u64;
        let mut prior = None;
        for entry in journal.entries() {
            let issue = &entry.issue;
            if !issue
                .manifest
                .observation
                .as_ref()
                .is_some_and(|o| o.plan_sha256 == self.identity.0)
            {
                continue;
            }
            let (start, end) = p.window(count)?;
            if issue.wall_ns < start
                || issue.wall_ns >= end
                || issue
                    .manifest
                    .calibration
                    .as_ref()
                    .is_none_or(|c| c.previous != prior)
            {
                return Err("disconnected portfolio receipt history".into());
            }
            count = count.checked_add(1).ok_or("calendar count")?;
            prior = Some(issue.manifest_sha256);
        }
        let (start, end) = p.window(count)?;
        if now >= end {
            return Err(format!("missed rolling issue {count} ending {end}"));
        }
        let next = if now < start {
            None
        } else {
            Some(p.derive(desk, self.identity, &p.role, None, prior)?)
        };
        Ok((cut, trained, next))
    }
}
