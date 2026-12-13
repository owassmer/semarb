//! Joint-law valuation on the canonical native action and funding problem.
//!
//! A forecast's finite integration coordinates are a conditional probability model,
//! not a replacement for constitutive support. The original factored support constraints
//! remain intact and their exact worst-wealth row has probability zero in every law.
//! Consequently an interior payout is valued at its actual amount, and an omitted or
//! probability-zero outcome cannot disappear from hard solvency. For static valuation
//! only, the inner expectation over a union equals that over its convex hull. Persistent
//! hypothesis IDs are retained separately; this convexification is never a transition law.

#[path = "economic_crossing.rs"]
mod separation;
pub use separation::{crossing, Crossing};

use super::*;
use crate::decide::ShadowAssessment;
use crate::settlement::calibration::Survivor;
use exact::name::{Scoped, Source};
use intake::forecast::{NativeDomain, NativeFactor, SourceVersion};

/// The quotation multiplier and the upper bound on a settlement are
/// different dimensions. In particular a call's finite premium and
/// multiplier imply no upper bound on its cash award.
#[derive(Clone, PartialEq, Eq)]
pub struct Settlement {
    pub asset: Asset,
    pub unit: Q,
    pub full: Option<Q>,
    pub measured: Option<Box<view::terms::MeasuredAward>>,
    pub binary: bool,
}

impl Settlement {
    pub(super) fn award_funding(&self) -> Result<exact::funding::AwardFunding, String> {
        use exact::funding::AwardFunding;
        if self.binary {
            return Ok(AwardFunding::Complement { full: self.binary_unit()?.clone() });
        }
        if self.measured.is_none() {
            return Err("missing funded cash award".into());
        }
        Ok(AwardFunding::Premium { multiplier: self.unit.clone() })
    }

    pub fn contains(&self, amount: &Q) -> bool {
        if let Some(m) = &self.measured {
            return m.contains(amount);
        }
        self.full.as_ref().is_some_and(|cap| !amount.is_negative() && !q_lt(cap, amount))
    }

    pub fn binary_unit(&self) -> Result<&Q, String> {
        self.full.as_ref().filter(|_| self.binary).ok_or_else(|| {
            "this intervention requires a funded complementary claim".to_owned()
        })
    }
}

/// Public, source-checked support, independent of custody and forecasts.
pub fn settlement(view: &View, listing: &Listing) -> Result<Settlement, String> {
    use reading::outcome::{Compiler, Law};
    // Cache the checked passages, never the live authority or listing. The
    // same grade-to-award compiler is used by markout and valuation.
    thread_local! {
        static COMPILER: std::cell::RefCell<Compiler> = std::cell::RefCell::default();
    }
    let contract = COMPILER.with_borrow_mut(|c| c.compile(view, listing))?;
    let asset = contract.asset;
    match contract.law {
        Law::Complement { full, measured } => Ok(Settlement {
            asset,
            unit: if measured.is_some() {
                contract.quotation_multiplier.ok_or("missing quotation multiplier")?
            } else {
                full.clone()
            },
            full: Some(full),
            measured,
            binary: true,
        }),
        Law::Premium { multiplier, measured } => Ok(Settlement {
            asset,
            unit: multiplier,
            full: measured.upper.clone(),
            measured: Some(measured),
            binary: false,
        }),
        Law::Exchange(_) => Err("physical delivery is not a terminal cash claim".into()),
    }
}

/// The test tape must carry the same declarations and publisher versions
/// that the market is measured against. Never load a later local bundle at replay.
#[cfg(test)]
pub(crate) fn settlement_frames(venue: &str) -> Vec<intake::provenance::SourceFrame> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = intake::provenance::load_scoped_bundle(&root, |_| false).unwrap();
    let mut sources = std::collections::BTreeSet::new();
    for event in &bundle.declarations {
        let view::Event::VenueTermDeclared(t) = event else { continue; };
        if t.origin == venue && matches!(t.rule, view::VenueTermRule::ContractSpec(_)) {
            sources.extend(t.provenance.iter().map(|c| view::scoped_key(c.version.source.id())));
        }
    }
    assert!(!sources.is_empty());
    bundle.frames.into_iter().filter(|frame| {
        frame.origin == venue || sources.contains(&(frame.origin.as_bytes().to_vec(), frame.channel.as_bytes().to_vec()))
    }).collect()
}

pub(crate) fn public_payout(view: &View, listing: &Listing) -> Result<(Asset, Q), String> {
    let s = settlement(view, listing)?;
    let full = s.binary_unit()?.clone();
    Ok((s.asset, full))
}

/// One selection rule for both the numerical scale and its warrant.
/// Returning the actual selected declaration avoids inferring authority
/// from a matching number on a different contract.
pub(super) fn public_spec<'a>(
    view: &'a View,
    listing: &Listing,
) -> Result<Option<(&'a view::VenueTermRecord, &'a view::ContractSpecRule)>, String> {
    let specification = view.public_spec(listing)?;
    if let Some((term,_)) = specification {
        super::policy::current_contract(view, term)?;
    }
    Ok(specification)
}

pub use intake::forecast::Delivery;

pub fn delivery(view: &View, listing: &Listing) -> Result<Option<Delivery>, String> {
    let Some(exchange) = intake::forecast::delivery(view, listing)? else {
        return Ok(None);
    };
    let term = view.venue_terms()
        .get(&(exchange.origin.clone(), exchange.term_id.clone()))
        .ok_or("retired exchange term")?;
    super::policy::current_contract(view, term)?;
    Ok(Some(exchange))
}

/// Distinct listing aliases can share an authority, a unified order book,
/// or both. A later bridge joins earlier components, including tickets
/// whose own declarations mention only one identity.
pub(crate) fn book_groups(books: &[(String, NameKey, Option<NameKey>)]) -> Vec<usize> {
    fn root(parent: &mut [usize], mut i: usize) -> usize {
        while parent[i] != i {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        i
    }
    let mut parent = Vec::with_capacity(books.len());
    let mut physical = BTreeMap::new();
    let mut unified = BTreeMap::new();
    for (i, (origin, authority, declared)) in books.iter().enumerate() {
        parent.push(i);
        let a = *physical.entry((origin, authority)).or_insert(i);
        let first = root(&mut parent, a);
        parent[i] = first;
        if let Some(book) = declared {
            let b = *unified.entry(book).or_insert(i);
            let second = root(&mut parent, b);
            parent[first.max(second)] = first.min(second);
        }
    }
    let mut ids = BTreeMap::new();
    (0..books.len()).map(|i| {
        let n = ids.len();
        *ids.entry(root(&mut parent, i)).or_insert(n)
    }).collect()
}

/// Marketable limits consume one canonical book. Resting orders
/// originate strictly on their own side, so a bid and an ask can stand
/// together. Mirrored claims must be compared in physical coordinates.
pub(crate) fn book_choice(
    group: usize, passive: bool, native_buy: bool, mirrored: bool,
) -> Result<usize, String> {
    if !passive {
        return Ok(group);
    }
    group.checked_mul(2)
        .and_then(|base| base.checked_add(usize::from(native_buy != mirrored)))
        .ok_or_else(|| "physical side index overflow".to_owned())
}

#[test]
fn a_late_shared_book_declaration_joins_both_prior_ladders() {
    let key = |x| (b"book".to_vec(), vec![x]);
    let leg = |venue: &str, name, shared: Option<u8>| {
        (venue.to_owned(), key(name), shared.map(key))
    };
    let books = [
        leg("a", 1, None),
        leg("b", 1, None),
        leg("a", 2, Some(10)),
        leg("b", 3, Some(11)),
        leg("a", 1, Some(11)),
        leg("a", 2, Some(11)),
        leg("c", 4, Some(10)),
        leg("a", 4, None),
    ];
    assert_eq!(book_groups(&books), [0, 1, 0, 0, 0, 0, 0, 2]);
}

fn public_authority(
    view: &View,
    listings: &[Listing],
    claimed: &SourceVersion,
) -> Result<SourceVersion, String> {
    if claimed.seq >= view.cut_u64() {
        return Err("public authority is outside the economic cut".into());
    }
    let id = Source::of(Scoped::of(&claimed.registry, &claimed.code));
    let referred = listings.iter().any(|l| {
        l.constituting_source == id || l.params.iter().any(|p| {
            matches!(&p.value, ParamValue::Source { source } | ParamValue::Inline { source, .. } if *source == id)
        })
    });
    if !referred {
        return Err("native authority is not a public governing source of its factor".into());
    }
    if let Some(line) = view.source_lineage(&id) {
        if let Some(r) = line.revisions.iter().find(|r| {
            r.has_body()
                && r.observed_cut == claimed.seq
                && r.version.digest.bytes() == claimed.sha256
        }) {
            return Ok(SourceVersion {
                registry: r.version.source.id().registry().to_vec(),
                code: r.version.source.id().code().to_vec(),
                sha256: r
                    .version
                    .digest
                    .bytes()
                    .try_into()
                    .map_err(|_| "public source digest size")?,
                seq: r.observed_cut,
            });
        }
    }
    for listing in listings {
        for parameter in &listing.params {
            if let ParamValue::Inline { source, text } = &parameter.value {
                let digest = tape::blob::sha256_bytes(text.bytes());
                if *source == id
                    && digest == claimed.sha256
                    && view.has_inline_source_receipt(source, &digest, claimed.seq)
                {
                    return Ok(SourceVersion {
                        registry: source.id().registry().to_vec(),
                        code: source.id().code().to_vec(),
                        sha256: digest,
                        seq: claimed.seq,
                    });
                }
            }
        }
    }
    Err("native authority has no matching public receipt and retained bytes".into())
}

/// Compile a proposed set of integration coordinates against public native declarations.
/// The proposal chooses coordinates, never their governing identity, currency, admissible
/// range, or source bytes. Its joint rows describe K; complete Γ is compiled independently
/// by `compile_view` and is preserved by `condition_problem` below, including its interior.
pub fn native_domain(
    view: &View,
    _corpus: &Corpus,
    proposal: &NativeDomain,
) -> Result<NativeDomain, String> {
    let payouts = proposal.payouts()?;
    let mut laws = Vec::new();
    let mut factors = Vec::new();
    for factor in &proposal.factors {
        let listings = factor
            .claims
            .iter()
            .map(|(registry, code)| {
                view.listing(&Agreement::of(Scoped::of(registry, code)))
                    .ok_or_else(|| "forecast names an undeclared native claim".to_owned())
            })
            .collect::<Result<Vec<_>, _>>()?;
        let declarations = listings
            .iter()
            .map(|l| settlement(view, l))
            .collect::<Result<Vec<_>, _>>()?;
        if declarations
            .iter()
            .any(|s| scoped_key(s.asset.id()) != factor.asset)
        {
            return Err("forecast payout unit differs from the public native currency".into());
        }
        if factor.authority.is_empty() {
            return Err("native factor requires public governing authority".into());
        }
        let mut publications = Vec::new();
        for (listing, settlement) in listings.iter().zip(&declarations) {
            if settlement.measured.is_some() {
                let (term, _) = view.public_spec(listing)?.ok_or("missing fixing authority")?;
                publications.extend(intake::forecast::contract_sources(view, term)?);
            }
        }
        if publications.iter().any(|p| !factor.authority.contains(p)) {
            return Err("forecast omits a governing measurement publication".into());
        }
        let authority = factor
            .authority
            .iter()
            .map(|a| match publications.iter().find(|p| *p == a) {
                Some(v) => Ok(v.clone()),
                None => public_authority(view, &listings, a),
            })
            .collect::<Result<Vec<_>, _>>()?;
        factors.push(NativeFactor {
            grading: factor.grading.clone(),
            id: factor.id.clone(),
            asset: scoped_key(declarations[0].asset.id()),
            claims: listings
                .iter()
                .map(|l| scoped_key(l.agreement.id()))
                .collect(),
            outcomes: factor.outcomes.clone(),
            authority,
        });
        laws.extend(declarations);
    }
    let support = super::fixing::Support::new(&laws)?;
    if payouts.iter().any(|row| !support.accepts(row, true)) {
        return Err("forecast payout lies outside the public native domain".into());
    }
    Ok(NativeDomain {
        factors,
        rows: proposal.rows.clone(),
    })
}

/// Monetary image of every issued score. In particular the last score of
/// a composite prediction means *any* vector outside the exact ordinary
/// rows. Its placeholder outcome has no authority over custody balances.
pub(super) struct Payments<'a> {
    pub domain: &'a NativeDomain,
    pub rows: Arc<[Vec<intake::forecast::measured::Cash>]>,
}

impl<'a> Payments<'a> {
    pub(super) fn at(
        view: &View,
        domain: &'a NativeDomain,
        menu: Option<&intake::forecast::PublicMenu>,
    ) -> Result<Self, String> {
        let mut rows = domain.cash_bounds()?;
        if let Some(slot) = menu.and_then(|m| m.residual_grade) {
            if slot == 0 || slot.checked_add(1) != Some(rows.len())
                || domain.factors.iter().any(|f| f.grading.is_some())
            {
                return Err("invalid composite scoring cell".into());
            }
            for (cash, id) in rows[slot].iter_mut().zip(domain.claims()) {
                let listing = view.listing(&id).ok_or("unbound composite claim")?;
                let law = settlement(view, &listing)?;
                cash.low = Q::zero();
                cash.high = law.full;
            }
        }
        Ok(Self { domain, rows: rows.into() })
    }

    pub(super) fn issued(a: &'a ShadowAssessment) -> Result<Self, String> {
        let m = &a.issue().manifest;
        Self::at(a.view(), &m.domain, m.observation.as_ref().and_then(|o| o.menu.as_ref()))
    }
}

pub(super) struct JointValuation<'a> {
    pub payments: Payments<'a>,
    pub survivors: &'a [Survivor],
}

pub(super) fn identify(decision: &mut EconomicDecision) {
    decision.input_identity["native_domain"]["probability_family"] =
        json!("union of persistent joint hypotheses; convexified only for static expectation");
    decision.input_identity["credal_scope"] = json!(
        "joint law conditioned on the issued hypothesis family; unchanged hard native support; no time-normalized rate is inferred"
    );
}

/// Homogenize each surviving lifted polytope with its own nonnegative mixture weight.
/// This is the convex hull of the union for one static inner expectation, not a Cartesian
/// product of marginals. Row zero is the independent hard-support solvency certificate.
fn static_domain(survivors: &[Survivor], outcomes: usize) -> Result<ProjectedCredalDomain, String> {
    if survivors.is_empty() {
        return Err("no surviving conditional law".into());
    }
    let mut widths = Vec::new();
    for h in survivors {
        let width = h.domain.projection.first().ok_or("empty joint law")?.len();
        if width == 0
            || h.domain.projection.len() != outcomes
            || h.domain.projection.iter().any(|r| r.len() != width)
            || h.domain.a.len() != h.domain.b.len()
            || h.domain.a.iter().any(|r| r.len() != width)
        {
            return Err("joint-law lift dimensions disagree".into());
        }
        widths.push(width);
    }
    let total = widths.iter().sum::<usize>() + survivors.len();
    let mut a = Vec::new();
    let mut b = Vec::new();
    let mut projection = vec![vec![Q::zero(); total]; outcomes + 1];
    let mut mixture = vec![Q::zero(); total];
    let mut offset = 0;
    for (h, width) in survivors.iter().zip(widths) {
        let scale = offset + width;
        mixture[scale] = Q::one();
        for (r, rhs) in h.domain.a.iter().zip(&h.domain.b) {
            let mut row = vec![Q::zero(); total];
            row[offset..offset + width].clone_from_slice(r);
            row[scale] = rhs.neg();
            a.push(row);
            b.push(Q::zero());
        }
        for (i, row) in h.domain.projection.iter().enumerate() {
            projection[i + 1][offset..offset + width].clone_from_slice(row);
        }
        offset += width + 1;
    }
    a.push(mixture);
    b.push(Q::one());
    Ok(ProjectedCredalDomain { a, b, projection })
}

pub(super) fn condition_problem(
    input: &EconomicInput,
    problem: &mut CompiledProblem,
    law: &JointValuation<'_>,
) -> Result<(), String> {
    let payouts = &law.payments.rows;
    let columns: BTreeMap<_, _> = law
        .payments
        .domain
        .claims()
        .enumerate()
        .map(|(i, c)| (scoped_key(c.id()), i))
        .collect();
    let Objective::Growth(growth) = &mut problem.objective else {
        return Err("joint log-growth needs positive opening cash".into());
    };
    let original_base = growth.base_cash[0].clone();
    let original_flow = growth.cash_flow[0].clone();
    for world in payouts.iter() {
        let mut base = original_base.clone();
        let mut flow = original_flow.clone();
        for (i, factor) in input.factors.iter().enumerate() {
            let covered = factor
                .claims
                .iter()
                .map(|c| columns.get(&scoped_key(c.id())).copied())
                .collect::<Option<Vec<_>>>();
            let Some(covered) = covered else {
                continue;
            };
            if input.declarations.iter().any(|a| a.factor_id == factor.id) {
                return Err(
                    "joint-law valuation requires the declared action's native payoff map".into(),
                );
            }
            base = base.sub(&problem.factor_baseline[i]);
            for (held, &col) in factor.holdings.iter().zip(&covered) {
                let side = if held.quantity.is_negative() { Side::Sell } else { Side::Buy };
                base = base.add(&claim_value(held, world[col].adverse(side)?));
            }
            let (positive, negative) = problem.factor_columns[i];
            flow[positive] = Q::zero();
            flow[negative] = Q::zero();
            for &j in &problem.orders_by_factor[i] {
                let order = &input.orders[j];
                let change = checked(order.terms.award_funding()?.position(order.side, &Q::one()))?;
                let payoff = claim_value(&change, world[covered[order.claim_index()?.1]].adverse(order.side)?);
                for &column in &problem.order_columns[j].levels {
                    flow[column] = flow[column].add(&payoff);
                }
            }
        }
        growth.base_cash.push(base);
        growth.cash_flow.push(flow);
        growth.fixed_cost.push(Q::zero());
        growth
            .unit_cost
            .push(vec![Q::zero(); growth.portfolio_a.columns]);
        growth.continuation.push(Q::zero());
    }
    growth.credal = static_domain(law.survivors, payouts.len())?;
    Ok(())
}

/// Statistical evidence at the exclusive economic cut, never trading capital.
/// Commit the same coordinates in the shadow input and the paired receipt.
pub(crate) fn survivor_evidence(survivors: &[Survivor]) -> Vec<Value> {
    survivors
        .iter()
        .map(|h| {
            json!({
                "id": h.id,
                "wealth": qs(&h.wealth),
                "pending_stake": qs(&h.pending_stake),
                "settled_stakes": h.settled_stakes,
            })
        })
        .collect()
}

pub(crate) fn decide(
    view: &View,
    corpus: &Corpus,
    input: &EconomicInput,
    assessment: &ShadowAssessment,
) -> Result<EconomicDecision, String> {
    let issue = assessment.issue();
    if input.cut != issue.manifest.cut || view.cut_u64() != input.cut {
        return Err("assessment and economic input cuts disagree".into());
    }
    let domain = native_domain(view, corpus, &issue.manifest.domain)?;
    if domain != issue.manifest.domain {
        return Err("assessment differs from the compiled public native domain".into());
    }
    let law = JointValuation {
        payments: Payments::issued(assessment)?,
        survivors: assessment.survivors(),
    };
    let mut decision = super::decide_input_conditioned(input, Some(&law));
    if let Some(response) = crate::settlement::response::committed(assessment)? {
        let mut population = super::release::intervention_at(view, input, &response)?;
        if population.alternatives.len() == 1 && population.excluded.is_empty() {
            decision.intervention = population.alternatives.pop().map(Arc::new);
        } else {
            decision.input_identity["interventions"] = population.receipt();
        }
    }
    decision.input_identity["source_identity_sha256"] =
        json!(crate::persistence::input_identity_digest(&input.identity)?);
    decision.input_identity["assessment"] = json!({
        "tape":issue.tape,"issued_sequence":issue.seq,"cut":issue.manifest.cut,
        "manifest_sha256":issue.manifest_sha256,"protocol":issue.manifest.calibration.as_ref().map(|c|c.protocol),
        "survivors":survivor_evidence(law.survivors),
        "native_domain":domain,"hard_support":"unchanged complete factored native support; independent zero-mass solvency row",
        "static_law":"convex hull of the union of surviving joint domains; persistent identities retained for continuation"
    });
    Ok(decision)
}

#[cfg(test)]
#[path = "economic_shadow_tests.rs"]
pub(super) mod tests;
