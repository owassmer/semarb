//! One policy population over a union of public dependency groups. A group
//! determines what to read, not the payout: require a joint publication
//! image before restricting K. Physical routes are projected afterwards.
use super::*;
use crate::economic::{
    interval::{Binder, Registration, Request},
    valuation::Frontier,
};
use exact::schema::Side;
use intake::forecast::{PublicMenu, PublicOrder};
use latent::discovery::Kind;
use serde_json::{json, Value};
use view::Key;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Group {
    /// None means the complete listing census, not an empty allow list.
    anchors: Option<BTreeSet<[u8; 32]>>,
    /// Project signed public claims into native monetary rows. Scoring-only
    /// schedules remain distinct and cannot be upgraded in replay.
    #[serde(default)]
    pub(super) native: bool,
    #[serde(default)]
    pub(super) sweep: bool,
    unit: [String; 2],
    buy: bool,
    lots: u64,
    pub(super) condition: String,
}
mod native;

/// Only a demonstrated exclusion can discharge the obligation to issue.
/// A missing premise may hide a member of the registered population.
enum Exclusion {
    Outside(&'static str),
    Evidence(String),
}

impl From<String> for Exclusion {
    fn from(reason: String) -> Self {
        Self::Evidence(reason)
    }
}

impl Exclusion {
    fn reason(&self) -> &str {
        match self {
            Self::Outside(reason) => reason,
            Self::Evidence(reason) => reason,
        }
    }
}

#[derive(Default)]
pub(super) struct Cohorts {
    pub(super) sets: Vec<Selection>,
    incomplete: Option<String>,
    depends_on_depth: bool,
}

struct Candidate {
    order: PublicOrder,
    request: Request,
    margin: Q,
}
impl Group {
    pub(super) fn presence(
        &self,
        plan: &Schedule,
        view: &View,
        end: u64,
    ) -> Result<Presence, String> {
        if view.resolved_listings().len() == 0 && view.books().is_empty() {
            return Ok(Presence::Excluded {
                depends_on_depth: false,
            });
        }
        let result = self.cohorts(plan, view, end, &mut Vec::new())?;
        if !result.sets.is_empty() {
            return Ok(Presence::Eligible);
        }
        if let Some(reason) = result.incomplete {
            return Err(reason);
        }
        Ok(Presence::Excluded {
            depends_on_depth: result.depends_on_depth,
        })
    }

    pub(super) fn registration(&self, plan: &Schedule) -> Result<Registration, String> {
        Ok(Registration {
            mode: intake::admission::LimitMode::parse(&self.condition)?,
            lots: self.lots,
            sweep: self.sweep,
            rest_until_ns: plan.portfolio.rest_until_ns,
        })
    }

    pub(super) fn validate(&self) -> Result<(), String> {
        intake::admission::LimitMode::parse(&self.condition)?;
        if self.lots == 0
            || (self.sweep && !self.native)
            || (self.native && self.anchors.is_some())
            || self.unit.iter().any(String::is_empty)
            || self.anchors.as_ref().is_some_and(BTreeSet::is_empty)
        {
            return Err("invalid public portfolio query".into());
        }
        Ok(())
    }
    fn eligible_member(
        &self,
        view: &View,
        b: &Binder<'_>,
        key: &Key,
        end: u64,
    ) -> Result<(Listing, crate::economic::shadow::Settlement), Exclusion> {
        let id = Agreement::of(Scoped::of(&key.0, &key.1));
        let fix = view.payout_fix(&id);
        if fix.is_some_and(|f| !f.preliminary && !f.disputed) || close(view, &id)? < end {
            return Err(Exclusion::Outside("closed before decision deadline"));
        }
        if fix.is_some() {
            return Err(Exclusion::Evidence("unresolved determination".into()));
        }
        let l = view
            .listing(&id)
            .ok_or_else(|| "missing declared member".to_owned())?;
        let law = crate::economic::shadow::settlement(view, &l)?;
        if !named(law.asset.id(), &self.unit) {
            return Err(Exclusion::Outside("different native currency"));
        }
        b.authority(key)?;
        Ok((l, law))
    }

    fn member(
        &self,
        view: &View,
        b: &Binder<'_>,
        key: &Key,
        end: u64,
        trigger: bool,
    ) -> Result<(Listing, Q, Q), Exclusion> {
        let (l, law) = self.eligible_member(view, b, key, end)?;
        let full = law.binary_unit()?.clone();
        let (adverse, favorable) = if self.buy {
            (Q::zero(), full)
        } else {
            (full, Q::zero())
        };
        if trigger {
            let projection = b
                .publication(std::slice::from_ref(key))?
                .ok_or_else(|| "no unambiguous current public image".to_owned())?;
            if projection.ordinary.iter().any(|row| row[0] == adverse) {
                return Err(Exclusion::Outside(
                    "ordinary image includes adverse endpoint",
                ));
            }
        }
        Ok((l, adverse, favorable))
    }
    pub(super) fn resolve(
        &self,
        plan: &Schedule,
        view: &View,
        end: u64,
        report: &mut Vec<Value>,
    ) -> Result<Selection, String> {
        let frontier = Frontier::at(view)?;
        let b = Binder::new(view, &frontier)?;
        let mut population = BTreeSet::new();
        let mut anchors = BTreeSet::new();
        for (anchor, keys) in &frontier.domain.groups {
            let include = match &self.anchors {
                Some(a) => a.contains(&anchor.id()),
                None => anchor.kind == Kind::Listing,
            };
            if include {
                anchors.insert(anchor.id());
                population.extend(keys.iter().cloned());
            }
        }
        if self.anchors.as_ref().is_some_and(|a| a != &anchors) {
            return Err("not all registered public anchors are present".into());
        }
        let mut claims = Vec::new();
        let mut listings = Vec::new();
        let mut adverse = Vec::new();
        let mut favorable = Vec::new();
        for key in population {
            match self.member(view, &b, &key, end, plan.require_trigger) {
                Ok((listing, low, high)) => {
                    favorable.push(high);
                    claims.push(key);
                    listings.push(Some(listing));
                    adverse.push(low);
                }
                Err(reason) => report
                    .push(json!({"stage":"membership","listing":key,"refused":reason.reason()})),
            }
        }
        if claims.is_empty() {
            return Err("no current publication for the registered public portfolio".into());
        }
        let image = if plan.require_trigger {
            Some(
                b.publication(&claims)?
                    .ok_or("no joint publication for selected members")?,
            )
        } else {
            None
        };
        // Without joint source evidence only the event "all attained the
        // favorable endpoint" is scored. The residual grade is the worst
        // vector, never a prediction of the individual settlement amounts.
        let ordinary = match &image {
            Some(t) => t.ordinary.clone(),
            None => vec![favorable],
        };
        // Scoring cells never enter the cash solver. For a native mandate
        // use the original per-member support and require a source projection.
        let residual = plan.payouts.is_empty().then_some(ordinary.len());
        let payouts = if residual.is_some() {
            if ordinary.contains(&adverse) {
                return Err("ordinary and adverse grade overlap".into());
            }
            ordinary
                .iter()
                .chain(std::iter::once(&adverse))
                .map(|row| row.iter().map(ratio).collect())
                .collect()
        } else {
            plan.payouts.clone()
        };
        let domain = plan.coordinates(view, listings, &payouts)?;
        if !domain.payouts()?.contains(&adverse) {
            return Err("missing adverse native support".into());
        }
        let mut selection = Selection::unconditioned(domain);
        if let Some(t) = &image {
            selection.condition(t, view.cut_u64())?;
        } else {
            selection.permitted.extend(0..payouts.len());
        }
        let mut candidates = Vec::new();
        let registration = self.registration(plan)?;
        for (claim, key) in claims.iter().enumerate() {
            let previous = candidates.len();
            for (origin, slots) in b.registrations(key, registration) {
                let slots = match slots {
                    Ok(slots) => slots,
                    Err(reason) => {
                        report.push(json!({"stage":"offer","listing":key,"origin":origin,"refused":reason}));
                        continue;
                    }
                };
                let Some((request, book_seq)) = slots.into_iter().find(|(r, _)| {
                    (r.side == Side::Buy) == self.buy
                }) else { continue };
                let quantity = &request.quantity;
                let bound = match b.roster(std::slice::from_ref(&request), registration.mode) {
                    Ok(r) => r,
                    Err(reason) => {
                        report.push(json!({"stage":"offer","listing":key,"origin":origin,"refused":reason}));
                        continue;
                    }
                };
                let terms = b.terms(origin, key)?;
                let cash = bound.debits.values().next().ok_or("missing order debit")?;
                let complement = if self.buy {
                    None
                } else {
                    Some(terms.binary_unit()?)
                };
                let margin = ordinary
                    .iter()
                    .map(|row| {
                        let unit = match complement {
                            None => row[claim].clone(),
                            Some(full) => full.sub(&row[claim]),
                        };
                        quantity.mul(&unit).sub(cash)
                    })
                    .reduce(|a, b| a.min(&b))
                    .ok_or("empty public image")?;
                let order = PublicOrder {
                    claim,
                    origin: request.origin.clone(),
                    buy: self.buy,
                    quantity: ratio(quantity),
                    limit: ratio(&request.limit),
                    book_seq,
                };
                candidates.push(Candidate {
                    request,
                    order,
                    margin,
                });
            }
            if previous == candidates.len() {
                report.push(json!({"stage":"offer","listing":key,"refused":"no authoritative depth at registered quantity","settlement_member":true}));
            }
        }
        selection.menu =
            Some(self.menu(&b, candidates, &mut selection.records, report, residual)?);
        Ok(selection)
    }
    /// Predeclare singletons and feasible cumulative sweeps in descending
    /// ordinary after-fee cash order. No assumption that these margins add
    /// under partial execution; each basket has a distinct evidence panel.
    fn menu(
        &self,
        b: &Binder<'_>,
        mut candidates: Vec<Candidate>,
        records: &mut Vec<u64>,
        report: &mut Vec<Value>,
        residual_grade: Option<usize>,
    ) -> Result<PublicMenu, String> {
        candidates.sort_by(|a, b| {
            proposer::qmath::q_cmp(&b.margin, &a.margin)
                .then_with(|| a.order.claim.cmp(&b.order.claim))
                .then_with(|| a.order.origin.cmp(&b.order.origin))
        });
        let mode = intake::admission::LimitMode::parse(&self.condition)?;
        let mut prefix = Vec::new();
        let mut indices = Vec::new();
        let mut orders = Vec::new();
        let mut alternatives = Vec::new();
        for (i, c) in candidates.into_iter().enumerate() {
            let single = b.roster(std::slice::from_ref(&c.request), mode)?;
            records.extend(single.evidence);
            report.push(json!({"index":i,"native":single.receipt,"ordinary_net":ratio(&c.margin)}));
            orders.push(c.order);
            alternatives.push(vec![i]);
            prefix.push(c.request);
            match b.roster(&prefix, mode) {
                Ok(roster) => {
                    records.extend(roster.evidence);
                    indices.push(i);
                    if indices.len() > 1 {
                        alternatives.push(indices.clone());
                    }
                }
                Err(reason) => {
                    prefix.pop();
                    report.push(json!({"stage":"combination","prefix":indices,"excluded":i,"refused":reason}));
                }
            }
        }
        Ok(PublicMenu {
            deliveries: vec![],
            residual_grade,
            orders,
            alternatives,
            refusals: report
                .iter()
                .filter(|r| r.get("refused").is_some() || r.get("excluded").is_some())
                .cloned()
                .collect(),
        })
    }
}
