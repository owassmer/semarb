//! Precommit a population rule, not the sequence numbers of future listings.
//! Reconstruct the whole portfolio at the original cut. Never pick a sibling
//! on price, account eligibility, later settlement or an operator's ticker.
use super::super::{
    calibration::ShadowAssessment,
    journal::{Gap, Journal, Presence},
    response::{Design, Portfolio, Unavailable},
};
use super::*;
use view::{Listing, View};

mod group;
mod rank;
#[cfg(test)]
mod windows;
use intake::forecast::PublicMenu;
type Ref = ([u8; 32], u64);
type History = std::collections::BTreeMap<u64, (u64, [u8; 32])>;
struct Calendar {
    next: u64,
    history: History,
    missed_at: Option<u64>,
}

fn missed(index: u64, cut: Option<u64>) -> String {
    let mut message = format!("missed native rolling issue {index}");
    if let Some(cut) = cut {
        message.push_str(&format!(" at cut {cut}"));
    }
    message
}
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
    /// Optional precommitted bound on downward drift of each rank's
    /// conditional hit probability vs its prospective historical average.
    rank_drift: Option<String>,
    /// Content address of an archive initialization fixed before this
    /// calendar. Plans without an archive start at the registered seed.
    initial_model: Option<[u8; 32]>,
    learning_rate: f64,
    claims: Vec<Selector>,
    group: Option<group::Group>,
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
    evidence: latent::JointEvidence,
    permitted: BTreeSet<usize>,
    records: Vec<u64>,
    menu: Option<PublicMenu>,
}
impl Selection {
    fn unconditioned(domain: NativeDomain) -> Self {
        Self {
            domain,
            evidence: latent::JointEvidence::default(),
            permitted: BTreeSet::new(),
            records: Vec::new(),
            menu: None,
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
        link_sources(&mut self.evidence, &t.sources);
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
            grading: None,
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
        // Schema 4 registers one same-cut intervention over all quoted
        // components. Never reinterpret an older paid trial as a joint one.
        if !matches!(p.schema, 3 | 4)
            || (p.schema == 4 && !p.group.as_ref().is_some_and(|g| g.native && g.sweep))
            || p.role.is_empty()
            || p.first_ns == 0
            || p.initial_model == Some([0; 32])
            || p.width_ns == 0
            || p.width_ns > p.cadence_ns
            || span > p.period_ns
            || usize::from(!p.claims.is_empty())
                + usize::from(p.interval_unit.is_some())
                + usize::from(p.group.is_some())
                != 1
            || (p.require_trigger && p.interval_unit.is_none() && p.group.is_none())
            || p.claims
                .iter()
                .any(|c| c.close_after_ns < span || c.registry.is_empty() || c.terms.is_empty())
            || !p.learning_rate.is_finite()
            || p.learning_rate <= 0.0
            || (p.payouts.is_empty() && p.group.is_none())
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
        if let Some(x) = &p.rank_drift {
            let drift = number(x)?;
            if !p.native() || drift.is_negative() || Q::one().sub(&drift).is_negative() {
                return Err("invalid native rank drift".into());
            }
        }
        if let Some(g) = &p.group {
            g.validate()?;
            p.portfolio.check_generated(&g.condition)?;
            if (g.native && !p.payouts.is_empty())
                || (!p.require_trigger && !p.payouts.is_empty())
                || (!g.native && p.payouts.is_empty() && p.portfolio.has_transport())
            {
                return Err("public groups require generated portfolios; unconditioned groups are observation-only".into());
            }
        } else {
            p.menu(&p.role)?;
        }
        Ok(p)
    }
    pub(super) fn realized(
        &self,
        role: &str,
        domain: &NativeDomain,
        menu: Option<&PublicMenu>,
    ) -> Result<Option<Design>, String> {
        self.slot(role)?;
        match (&self.group, menu) {
            (Some(g), Some(m)) => self.portfolio.realize_roster(m, domain, &g.condition),
            (None, None) => self.menu(role).map(Some),
            _ => Err("public realization differs from registered scope".into()),
        }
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
    fn native(&self) -> bool {
        self.group.as_ref().is_some_and(|g| g.native)
    }
    fn slot(&self, role: &str) -> Result<u64, String> {
        if !self.native() && role == self.role {
            return Ok(0);
        }
        let (base, suffix) = role.rsplit_once(':').ok_or("unbound portfolio role")?;
        let index = suffix.parse::<u64>().map_err(|e| e.to_string())?;
        if !self.native() || base != self.role || index.to_string() != suffix {
            return Err("foreign rolling portfolio".into());
        }
        Ok(index)
    }
    fn index(&self, now: u64) -> Result<u64, String> {
        let time = now
            .checked_sub(self.first_ns)
            .ok_or("calendar has not opened")?;
        let number = (time % self.period_ns) / self.cadence_ns;
        if number >= self.windows_per_period {
            return Err("outside registered windows".into());
        }
        (time / self.period_ns)
            .checked_mul(self.windows_per_period)
            .and_then(|i| i.checked_add(number))
            .ok_or_else(|| "calendar overflow".into())
    }
    pub(super) fn check_population(&self, w: &ShadowAssessment, id: Ref) -> Result<(), String> {
        let target = &w
            .current
            .manifest
            .observation
            .as_ref()
            .ok_or("missing public role")?
            .role;
        self.slot(target)?;
        for (i, issue) in w
            .history
            .iter()
            .map(|s| &s.issue)
            .chain(std::iter::once(&w.current))
            .enumerate()
        {
            let index = if self.native() {
                self.index(issue.wall_ns)?
            } else {
                u64::try_from(i).map_err(|_| "calendar count")?
            };
            let (start, end) = self.window(index)?;
            let o = issue
                .manifest
                .observation
                .as_ref()
                .ok_or("missing portfolio schedule")?;
            if (o.plan_sha256, o.plan_bytes) != id
                || &o.role != target
                || o.before_ns != end
                || issue.wall_ns < start
                || issue.wall_ns >= end
            {
                return Err("missing, repeated or mistimed rolling portfolio".into());
            }
        }
        Ok(())
    }
    fn candidate(
        &self,
        view: &View,
        before: u64,
        unit: &[String; 2],
        p: &crate::economic::interval::Proposal,
    ) -> Result<(Q, Selection), String> {
        if p.legs.len() != self.payouts[0].len()
            || p.legs.iter().any(|l| {
                l.close_ns < before
                    || l.asset.0 != unit[0].as_bytes()
                    || l.asset.1 != unit[1].as_bytes()
            })
        {
            return Err("outside scheduled unit, window or arity".into());
        }
        let selected = p
            .legs
            .iter()
            .map(|l| view.listing(&Agreement::of(Scoped::of(&l.listing.0, &l.listing.1))))
            .collect();
        let domain = self.bind(view, selected)?;
        if !self.portfolio.matches(view, &domain, &p.legs)? {
            return Err("unmatched order template".into());
        }
        let grades = domain.payouts()?;
        if p.ordinary.iter().any(|row| !grades.contains(row)) {
            return Err("ordinary grades absent from declaration".into());
        }
        // Rank public observation targets only. Pricing uses all the
        // registered review rows, execution events and keeper funds.
        let mut selected = Selection::unconditioned(domain);
        let rows = if self.require_trigger {
            let Some(t) = p.publication.as_ref() else {
                return Err("no applicable public trigger".into());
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
                return Err("missing adverse review grade".into());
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
        Ok((net, selected))
    }
    fn domain(&self, view: &View, start: u64, before: u64) -> Result<Selection, String> {
        let scan = match self.interval_unit {
            Some(_) => Some(crate::economic::interval::scan(view)?),
            None => None,
        };
        self.choose(view, start, before, scan.as_ref(), &mut Vec::new())
    }
    fn choose(
        &self,
        view: &View,
        start: u64,
        before: u64,
        scan: Option<&crate::economic::interval::Scan>,
        report: &mut Vec<serde_json::Value>,
    ) -> Result<Selection, String> {
        if let Some(g) = &self.group {
            if g.native {
                return g
                    .cohorts(self, view, before, report)?
                    .sets
                    .into_iter()
                    .next()
                    .ok_or_else(|| "no eligible native cohort".into());
            }
            return g.resolve(self, view, before, report);
        }
        if let Some(unit) = &self.interval_unit {
            let scan = scan.ok_or("missing discovery scope")?;
            let mut best: Option<(Q, Selection)> = None;
            for (i, p) in scan.proposals.iter().enumerate() {
                match self.candidate(view, before, unit, p) {
                    Err(reason) => report.push(serde_json::json!({"proposal":i,"refused":reason})),
                    Ok((net, selected)) => {
                        report.push(serde_json::json!({"proposal":i,"ordinary_net":ratio(&net)}));
                        if best
                            .as_ref()
                            .is_none_or(|(value, _)| net.sub(value).is_positive())
                        {
                            best = Some((net, selected));
                        }
                    }
                }
            }
            return best.map(|(_, d)| d).ok_or_else(|| {
                format!(
                    "no matching executable interval roster: {} proposals, {} source reports; {:?}",
                    scan.proposals.len(),
                    scan.reports.len(),
                    report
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
        self.coordinates(view, selected, &self.payouts)
    }
    fn coordinates(
        &self,
        view: &View,
        selected: Vec<Option<Listing>>,
        payouts: &[Vec<String>],
    ) -> Result<NativeDomain, String> {
        if payouts.iter().any(|p| p.len() != selected.len()) {
            return Err("joint payout dimension".into());
        }
        let mut factors = Vec::new();
        let mut rows = vec![Vec::new(); payouts.len()];
        for (column, listing) in selected.into_iter().enumerate() {
            let l = listing
                .ok_or_else(|| format!("no declaration for portfolio coordinate {column}"))?;
            if view.payout_fix(&l.agreement).is_some() {
                return Err("portfolio already fixed".into());
            }
            let authority = crate::economic::interval::evidence(view, &l)?;
            let mut outcomes = Vec::new();
            for (row, payout) in rows.iter_mut().zip(payouts) {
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
                grading: None,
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
        evidence: &mut Vec<u64>,
        role: &str,
        id: Ref,
        previous: Option<[u8; 32]>,
    ) -> Result<(TestFamily, latent::JointLaw), String> {
        let law = joint_law(desk, &selected.domain, selected.evidence.clone(), None)?;
        let eps = number(&self.contamination)?;
        let base: Vec<_> = law
            .probabilities
            .iter()
            .map(|q| q.mul(&Q::one().sub(&eps)))
            .collect();
        // Share the plan budget across simultaneous role slots first,
        // then across the calibration test and the rank confidence sequence.
        let mut budget = number(&self.risk)?;
        if self.native() {
            let k = Q::from_u64(self.slot(role)?).add(&Q::one());
            budget = divide(&budget, &k.mul(&k.add(&Q::one())))?;
        }
        // The same slot can alternate between standalone delivery and
        // ranked payouts. Its registered test risk must span both.
        if self.rank_drift.is_some() {
            budget = half(&budget);
        }
        let bases = if selected.permitted.is_empty() {
            vec![base.clone()]
        } else {
            let mut drift = Q::one();
            let history = if let Some(raw) = &self.rank_drift {
                drift = number(raw)?;
                rank::History::read(desk, self, id, role, previous)?
            } else {
                rank::History::default()
            };
            evidence.extend(&history.records);
            history.bases(
                &law.probabilities,
                &selected.permitted,
                &eps,
                &budget,
                &drift,
            )?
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
        let protocol = protocol(&id.0, role);
        let risk = if self.native() {
            ratio(&budget)
        } else {
            self.risk.clone()
        };
        let family = TestFamily {
            protocol,
            risk,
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
        };
        Ok((family, law))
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
        let i = self.index(now)?;
        let (start, before_ns) = self.window(i)?;
        if now >= before_ns || (!self.native() && (i == 0) != previous.is_none()) {
            return Err("outside continuous portfolio population".into());
        }
        let selected = self.for_role(
            view,
            start - (i % self.windows_per_period) * self.cadence_ns,
            before_ns,
            role,
        )?;
        if anchor.is_some_and(|code| {
            match &selected.menu {
                Some(menu) => menu.members(&selected.domain).next(),
                None => selected.domain.claims().next(),
            }
            .is_none_or(|c| c.id().code() != code)
        }) {
            return Err("foreign portfolio anchor".into());
        }
        self.forecast(desk, id, role, previous, before_ns, selected)
    }
    fn for_role(&self, view: &View, start: u64, end: u64, role: &str) -> Result<Selection, String> {
        let slot = self.slot(role)?;
        if let Some(g) = self.group.as_ref().filter(|g| g.native) {
            let mut report = Vec::new();
            return g
                .cohorts(self, view, end, &mut report)?
                .sets
                .into_iter()
                .nth(usize::try_from(slot).map_err(|_| "role index")?)
                .ok_or_else(|| "native roster changed".into());
        }
        self.domain(view, start, end)
    }
    fn bind_books(
        &self,
        view: &View,
        role: &str,
        selected: &Selection,
    ) -> Result<(Vec<u64>, Vec<Unavailable>), String> {
        self.slot(role)?;
        match (&self.group, &selected.menu) {
            (Some(group), Some(menu)) => {
                // Generation has already recorded rejected candidates. Every
                // issued ticket must bind, including both sides of a mirror.
                let receipts = self.portfolio.roster_evidence(
                    view,
                    &selected.domain,
                    menu,
                    &group.condition,
                )?;
                Ok((receipts, Vec::new()))
            }
            (None, None) => self.menu(role)?.bind_books(view, &selected.domain),
            _ => Err("public realization differs from registered scope".into()),
        }
    }

    fn forecast(
        &self,
        desk: &Desk,
        id: Ref,
        role: &str,
        previous: Option<[u8; 32]>,
        before_ns: u64,
        selected: Selection,
    ) -> Result<Forecast, String> {
        let view = desk.view();
        let (mut evidence, _) = self.bind_books(view, role, &selected)?;
        evidence.extend_from_slice(&selected.records);
        let (calibration, law) = self.family(desk, &selected, &mut evidence, role, id, previous)?;
        evidence.sort_unstable();
        evidence.dedup();
        Ok(Forecast {
            observation: Observation {
                plan_sha256: id.0,
                plan_bytes: id.1,
                role: role.to_owned(),
                before_ns,
                menu: selected.menu,
            },
            prediction: Prediction::NativeJoint {
                law: Box::new(law),
                ordinary: selected.permitted,
            },
            domain: selected.domain,
            calibration,
            evidence,
        })
    }
}
impl Program {
    /// Bind the trained artifact independently of the mutable training
    /// service, including on a restart with no outstanding grade.
    pub fn initial_model(&self, store: &tape::blob::BlobStore) -> Result<latent::Latent, String> {
        let Source::Rolling(schedule) = &self.source else {
            return Err("a rolling schedule is required".into());
        };
        let Some(hash) = &schedule.initial_model else {
            return Ok(latent::Latent::new(43));
        };
        let bytes = store.get_verified(hash).map_err(|e| e.to_string())?;
        let model = latent::Latent::from_bytes(&bytes).map_err(|e| e.to_string())?;
        let origin = model
            .archive_origin()
            .ok_or("missing archive training receipt")?;
        if origin.available_ns >= schedule.first_ns || model.fitted_through().is_some() {
            return Err("initial model postdates calendar or belongs to another tape".into());
        }
        Ok(model)
    }

    pub(in crate::settlement) fn check_initialization(
        &self,
        desk: &Desk,
        model: &latent::Latent,
    ) -> Result<(), String> {
        if let Source::Rolling(schedule) = &self.source {
            match schedule.initial_model {
                Some(_) => {
                    let initial = self.initial_model(&desk.blob_store())?;
                    if model.archive_origin() != initial.archive_origin()
                        || (model.fitted_through().is_none() && model.digest() != initial.digest())
                    {
                        return Err("forecast outside archived model lineage".into());
                    }
                }
                None if model.archive_origin().is_some() => {
                    return Err("unregistered archive initialization".into());
                }
                None => {}
            }
        }
        Ok(())
    }
    pub(crate) fn registration(&self) -> Result<Option<crate::economic::interval::Registration>, String> {
        match &self.source {
            Source::Rolling(p) => p.group.as_ref().map(|g| g.registration(p)).transpose(),
            Source::Average(_) | Source::Joint(_) => Ok(None),
        }
    }

    pub(crate) fn recovery_terms(&self) -> Result<(u64, Option<&str>), String> {
        match &self.source {
            Source::Rolling(p) => Ok(p.portfolio.recovery_terms()),
            Source::Average(_) | Source::Joint(_) => Err("no registered recovery terms".into()),
        }
    }

    pub(crate) fn sweep(&self) -> bool {
        matches!(&self.source, Source::Rolling(p) if p.group.as_ref().is_some_and(|g|g.sweep))
    }
    pub(crate) fn native_menu(&self) -> bool {
        matches!(&self.source, Source::Rolling(p) if p.native())
    }
    pub(crate) fn contamination(&self) -> Result<Option<Q>, String> {
        match &self.source {
            Source::Rolling(p) if p.native() => number(&p.contamination).map(Some),
            Source::Rolling(_) | Source::Average(_) | Source::Joint(_) => Ok(None),
        }
    }
    pub(crate) fn recheck_publication(
        &self,
        view: &View,
        m: &intake::forecast::Manifest,
    ) -> Result<(), String> {
        if let Source::Rolling(p) = &self.source {
            if let Some(g) = p.group.as_ref().filter(|g| g.native) {
                return g.recheck(p, view, m);
            }
            if p.require_trigger || p.group.is_some() {
                let o = m.observation.as_ref().ok_or("missing public selection")?;
                let current = p.for_role(view, p.first_ns, o.before_ns, &o.role)?;
                if current.domain != m.domain
                    || current.menu != o.menu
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
    /// Best possible completion floor permitted by this registration.
    pub fn completion_protocol(&self) -> Result<Option<serde_json::Value>, String> {
        let Source::Rolling(p) = &self.source else {
            return Err("rolling plan required".into());
        };
        let Some(mut report) = p.portfolio.ceilings()? else {
            return Ok(None);
        };
        if p.native() {
            // A public execution history cannot identify a contingent grade.
            // A basket may also pay over the entire ordinary support, without
            // requiring an individual rank to get a positive lower bound.
            let eps = number(&p.contamination)?;
            let limit = match &p.rank_drift {
                Some(raw) => rank::ordinary_floor(&Q::one(), &number(raw)?, &eps),
                None => Q::zero(),
            };
            report["ordinary_rank"] = serde_json::json!({
                "drift":p.rank_drift, "contamination":ratio(&eps),
                "single_rank_floor_ceiling":ratio(&limit)
            });
        }
        Ok(Some(report))
    }

    /// Read-only census. The cash comparison is attached after membership
    /// and menu selection, outside the predictive and issuance paths.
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
        let mut output = json!({"cut":view.cut_u64(),"time":now,"role":p.role,"inspection_window":[start,end],"books":view.books().len(),"tops":view.top_quotes().len(),
            "completion_protocol":self.completion_protocol()?});
        let scan = if p.group.is_some() {
            None
        } else {
            let scan = crate::economic::interval::scan(view)?;
            output["intervals"] = json!(scan
                .proposals
                .iter()
                .map(|p| &p.receipt)
                .collect::<Vec<_>>());
            output["reports"] = json!(scan.reports);
            Some(scan)
        };
        let mut candidates = Vec::new();
        // The displayed domain is the first due cohort. Its arity is not
        // the population: every other signed cohort can also be issued.
        let first = if let Some(group) = p.group.as_ref().filter(|g| g.native) {
            let cohorts = group.cohorts(p, view, end, &mut candidates)?.sets;
            output["settlement_learning"] =
                crate::economic::valuation::Publications::new(view).teaching();
            let mut assigned = BTreeSet::new();
            let mut offered = BTreeSet::new();
            let mut summary = Vec::new();
            let (horizon_ns, displacement) = p.portfolio.recovery_terms();
            for (slot, selection) in cohorts.iter().enumerate() {
                let menu = selection.menu.as_ref().ok_or("absent native menu")?;
                let claims = menu
                    .members(&selection.domain)
                    .map(|id| scoped_key(id.id()))
                    .collect::<Vec<_>>();
                for key in &claims {
                    if !assigned.insert(key.clone()) {
                        return Err("duplicate cohort membership".into());
                    }
                }
                for order in &menu.orders {
                    offered.insert(
                        claims
                            .get(order.claim)
                            .ok_or("unbound native ticket")?
                            .clone(),
                    );
                }
                let break_even = match crate::economic::surface::at(
                    view,
                    &selection.domain,
                    menu,
                    &selection.permitted,
                    (group.registration(p)?, horizon_ns),
                    displacement,
                    Some(&p.contamination),
                ) {
                    Ok(surface) => surface,
                    Err(error) => json!({"measurement_error":error}),
                };
                let mut row = json!({
                    "slot":slot, "claims":selection.domain.claims().count(),
                    "deliveries":menu.deliveries.len(), "ordinary":selection.permitted.len(),
                    "tickets":menu.orders.len(), "seeds":menu.alternatives.len()
                });
                row["break_even"] = break_even;
                summary.push(row);
            }
            let eligible = assigned.len();
            let mut joint_refused = 0usize;
            for row in &candidates {
                let rejected = match row["stage"].as_str() {
                    Some("membership") => std::slice::from_ref(&row["listing"]),
                    Some("cohort") => {
                        let keys = row["members"].as_array().ok_or("unbound cohort refusal")?;
                        joint_refused += keys.len();
                        keys.as_slice()
                    }
                    _ => continue,
                };
                for raw in rejected {
                    let key = serde_json::from_value(raw.clone()).map_err(|e| e.to_string())?;
                    if !assigned.insert(key) {
                        return Err("overlapping cohort refusal".into());
                    }
                }
            }
            let all = view
                .resolved_listings()
                .map(|l| scoped_key(l.agreement.id()))
                .collect::<BTreeSet<_>>();
            if assigned != all {
                return Err("incomplete native issuance population".into());
            }
            output["cohorts"] = serde_json::Value::Array(summary);
            output["census"] = json!({"candidates":assigned.len(),"eligible":eligible,"refused":assigned.len()-eligible,"joint_refused":joint_refused,"with_order":offered.len(),"without_order":eligible-offered.len()});
            cohorts
                .into_iter()
                .next()
                .ok_or_else(|| "no eligible native cohort".to_owned())
        } else {
            p.choose(view, base, end, scan.as_ref(), &mut candidates)
        };
        let ready = first.and_then(|selected| {
            output["domain"] = json!(selected.domain);
            output["trigger_records"] = json!(selected.records);
            output["ordinary_grades"] = json!(selected.permitted);
            output["menu"] = json!(selected.menu);
            output["population"] = json!({
                "claims": selected.domain.claims().count(),
                "transport_declared": p.portfolio.has_transport(),
                "requires_publication": p.require_trigger,
            });
            let role = if p.native() {
                format!("{}:0", p.role)
            } else {
                p.role.clone()
            };
            let (receipts, unavailable) = p.bind_books(view, &role, &selected)?;
            output["unavailable"] = json!(unavailable);
            Ok(receipts)
        });
        if p.group.is_some() {
            let mut refusals =
                std::collections::BTreeMap::<&str, std::collections::BTreeMap<&str, usize>>::new();
            for row in &candidates {
                if let Some(reason) = row["refused"].as_str() {
                    *refusals
                        .entry(row["stage"].as_str().ok_or("unscoped refusal")?)
                        .or_default()
                        .entry(reason)
                        .or_default() += 1;
                }
            }
            let rejected: usize = refusals
                .get("membership")
                .into_iter()
                .flat_map(|r| r.values())
                .sum();
            let eligible = match output["population"]["claims"].as_u64() {
                Some(n) => usize::try_from(n).map_err(|_| "population overflow")?,
                None => 0,
            };
            if !p.native() {
                output["census"] =
                    json!({"eligible":eligible,"refused":rejected,"candidates":eligible+rejected});
            }
            output["census"]["by_stage_and_reason"] = json!(refusals);
        }
        output["candidates"] = json!(candidates);
        match ready {
            Ok(v) => output["book_evidence"] = json!(v),
            Err(e) => output["refused"] = json!(e),
        }
        Ok(output)
    }
    /// Verify actual commitments without generating the next forecast. A
    /// retired calendar can be audited after expiry but never backfilled.
    pub fn reconcile_rolling(&self, journal: &mut Journal) -> Result<u64, String> {
        let Source::Rolling(p) = &self.source else {
            return Err("rolling plan required".into());
        };
        // Verification replays each recorded model. Training is deferred
        // until after the supervisor barrier: learning can persist weights.
        journal.catch_up()?;
        Ok(p.window(self.calendar(journal, p)?.next)?.1)
    }

    fn calendar(&self, journal: &mut Journal, p: &Schedule) -> Result<Calendar, String> {
        let mut history = History::new();
        let mut next = 0u64;
        let mut missed_at = None;
        let mut gaps = Vec::new();
        for e in journal.entries() {
            let i = &e.issue;
            let Some(o) = i
                .manifest
                .observation
                .as_ref()
                .filter(|o| o.plan_sha256 == self.identity.0)
            else {
                continue;
            };
            let slot = p.slot(&o.role)?;
            let prior = history.insert(slot, (o.before_ns, i.manifest_sha256));
            let index = p.index(i.wall_ns)?;
            let (start, end) = p.window(index)?;
            if i.wall_ns < start
                || i.wall_ns >= end
                || o.before_ns != end
                || prior.is_some_and(|(t, _)| t >= end)
                || i.manifest.calibration.as_ref().is_none_or(|c| {
                    c.previous != prior.map(|(_, d)| d)
                        || c.protocol != protocol(&self.identity.0, &o.role)
                })
            {
                return Err("disconnected rolling history".into());
            }
            if slot == 0 {
                if next > index || (!p.native() && next != index) {
                    return Err("missing primary rolling issue".into());
                }
                if next < index {
                    gaps.push(next..index);
                }
                next = index.checked_add(1).ok_or("calendar overflow")?;
            } else if index.checked_add(1) != Some(next) {
                return Err("cohort without primary receipt".into());
            }
        }
        if let Some(group) = p.group.as_ref().filter(|g| g.native) {
            let now = journal
                .desk()
                .view()
                .last_stamp()
                .ok_or("no portfolio clock")?
                .wall_ns;
            let mut verified_empty = |index| {
                let window = p.window(index)?;
                journal.verify_empty(self.identity.0, index, window, |view| {
                    group.presence(p, view, window.1)
                })
            };
            for index in gaps.into_iter().flatten() {
                match verified_empty(index)? {
                    Gap::Empty => {}
                    Gap::Eligible(cut) => return Err(missed(index, Some(cut))),
                    Gap::Unobserved => return Err(missed(index, None)),
                }
            }
            while p.window(next)?.1 <= now {
                match verified_empty(next)? {
                    Gap::Empty => next = next.checked_add(1).ok_or("calendar overflow")?,
                    Gap::Eligible(cut) => {
                        missed_at = Some(cut);
                        break;
                    }
                    Gap::Unobserved => break,
                }
            }
        }
        Ok(Calendar {
            next,
            history,
            missed_at,
        })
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
        // Register only against an intact chronological prefix.
        let calendar = if p.native() {
            Some(self.calendar(journal, p)?)
        } else {
            None
        };
        let desk = journal.desk();
        let cut = desk.view().cut_u64();
        let now = desk
            .view()
            .last_stamp()
            .ok_or("no portfolio clock")?
            .wall_ns;
        if let Some(g) = p.group.as_ref().filter(|g| g.native) {
            if now < p.first_ns {
                return Ok((cut, trained, None));
            }
            let elapsed = now - p.first_ns;
            if elapsed % p.period_ns
                >= p.cadence_ns * p.windows_per_period.checked_sub(1).ok_or("calendar")?
                    + p.width_ns
            {
                return Ok((cut, trained, None));
            }
            let index = p.index(now)?;
            let (_, end) = p.window(index)?;
            if now >= end {
                return Ok((cut, trained, None));
            }
            let calendar = calendar.ok_or("missing native calendar")?;
            if index > calendar.next {
                return Err(missed(calendar.next, calendar.missed_at));
            }
            let mut report = Vec::new();
            let sets = g.cohorts(p, desk.view(), end, &mut report)?.sets;
            // No issue or grade is invented on an empty prefix. A later
            // receipt in this window may make a first cohort eligible.
            if sets.is_empty() {
                return Ok((cut, trained, None));
            }
            for (i, selected) in sets.into_iter().enumerate() {
                let slot = u64::try_from(i).map_err(|_| "role index")?;
                let prior = calendar.history.get(&slot);
                if prior.is_some_and(|(t, _)| *t == end) {
                    continue;
                }
                let role = format!("{}:{i}", p.role);
                return Ok((
                    cut,
                    trained,
                    Some(p.forecast(
                        desk,
                        self.identity,
                        &role,
                        prior.map(|(_, d)| *d),
                        end,
                        selected,
                    )?),
                ));
            }
            return Ok((cut, trained, None));
        }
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
