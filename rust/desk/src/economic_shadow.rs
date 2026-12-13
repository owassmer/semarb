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
use intake::forecast::{number, NativeDomain, NativeFactor, SourceVersion};
use view::terms::{build_term_context, is_term_active_at, scope_specificity};
use view::VenueTermRule;

/// Read the public contract's unit and bounded payout independently of our accounts,
/// books, holdings, fee tier, or authorization. A contract-class rule is selected only
/// by its declared public scope and recorded effective time.
pub(crate) fn public_payout(view: &View, listing: &Listing) -> Result<(Asset, Q), String> {
    let asset = quote_asset(listing).ok_or("public native settlement currency is missing")?;
    let mut full = None;
    let mut binary = listing.params.iter().any(|p| {
        p.quantity.id().code() == b"market type"
            && matches!(&p.value, ParamValue::Quantity { quantity } if quantity.id().code() == b"binary")
    });
    for p in &listing.params {
        if matches!(
            p.quantity.id().code(),
            b"full_payout" | b"notional value" | b"payout_scale"
        ) {
            let ParamValue::Scalar { value } = &p.value else {
                return Err("public payout amount is not scalar".into());
            };
            if !value.is_positive() || full.as_ref().is_some_and(|old| old != value) {
                return Err("public payout amount is invalid or conflicting".into());
            }
            full = Some(value.clone());
        }
    }
    if let Some((_, spec)) = public_spec(view, listing)? {
        binary = spec.is_binary && !spec.short_unbounded;
        if let (Some(declared), Some(unit)) = (&full, &spec.full_payout) {
            if declared != unit {
                return Err("conflicting native payout scales".into());
            }
        }
        if full.is_none() {
            full = spec.full_payout.clone();
        }
    }
    if !binary {
        return Err("public native payoff requires its complete declared support".into());
    }
    let full = full
        .filter(Q::is_positive)
        .ok_or("public payout scale is missing")?;
    Ok((asset, full))
}

/// One selection rule for both the numerical scale and its warrant.
/// Returning the actual selected declaration avoids inferring authority
/// from a matching number on a different contract.
pub(super) fn public_spec<'a>(
    view: &'a View,
    listing: &Listing,
) -> Result<Option<(&'a view::VenueTermRecord, &'a view::ContractSpecRule)>, String> {
    let code = String::from_utf8_lossy(listing.agreement.id().code());
    let context = build_term_context(&code, Some(listing), &[]);
    let at = view
        .current_utc()
        .ok_or("public payout has no recorded time")?;
    let mut specifications = Vec::new();
    for ((origin, _), term) in view.venue_terms() {
        let VenueTermRule::ContractSpec(spec) = &term.rule else {
            continue;
        };
        if !is_term_active_at(term, &at)
            || view
                .resolved_listing_by_code(origin, &code)
                .is_none_or(|l| l.agreement != listing.agreement)
        {
            continue;
        }
        if let Some(score) = scope_specificity(&term.scope, None, &context) {
            specifications.push((score, term, spec));
        }
    }
    if let Some(best) = specifications.iter().map(|(score, _, _)| *score).max() {
        specifications.retain(|(score, _, _)| *score == best);
        if specifications.len() != 1 {
            return Err("public contract specification is ambiguous".into());
        }
        let (_, term, spec) = specifications[0];
        super::policy::current_contract(view, term)?;
        return Ok(Some((term, spec)));
    }
    Ok(None)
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
    proposal.payouts()?;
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
            .map(|l| public_payout(view, l))
            .collect::<Result<Vec<_>, _>>()?;
        if declarations
            .iter()
            .any(|(asset, _)| scoped_key(asset.id()) != factor.asset)
        {
            return Err("forecast payout unit differs from the public native currency".into());
        }
        for outcome in &factor.outcomes {
            for (raw, (_, full)) in outcome.iter().zip(&declarations) {
                let payout = number(raw)?;
                if payout.is_negative() || q_lt(full, &payout) {
                    return Err("forecast payout lies outside the public native domain".into());
                }
            }
        }
        if factor.authority.is_empty() {
            return Err("native factor requires public governing authority".into());
        }
        let authority = factor
            .authority
            .iter()
            .map(|a| public_authority(view, &listings, a))
            .collect::<Result<Vec<_>, _>>()?;
        factors.push(NativeFactor {
            id: factor.id.clone(),
            asset: scoped_key(declarations[0].0.id()),
            claims: listings
                .iter()
                .map(|l| scoped_key(l.agreement.id()))
                .collect(),
            outcomes: factor.outcomes.clone(),
            authority,
        });
    }
    Ok(NativeDomain {
        factors,
        rows: proposal.rows.clone(),
    })
}

pub(super) struct JointValuation<'a> {
    pub domain: &'a NativeDomain,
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
    let payouts = law.domain.payouts()?;
    let columns: BTreeMap<_, _> = law
        .domain
        .claims()
        .enumerate()
        .map(|(i, c)| (scoped_key(c.id()), i))
        .collect();
    let original_base = problem.growth.base_cash[0].clone();
    let original_flow = problem.growth.cash_flow[0].clone();
    for world in &payouts {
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
                base = base.add(&claim_value(held, &world[col]));
            }
            let (positive, negative) = problem.factor_columns[i];
            flow[positive] = Q::zero();
            flow[negative] = Q::zero();
            for &j in &problem.orders_by_factor[i] {
                let order = &input.orders[j];
                let change = checked(funded_binary_claim(
                    order.side,
                    &Q::one(),
                    &order.terms.full_payout,
                ))?;
                let payoff = claim_value(&change, &world[covered[order.claim]]);
                for &column in &problem.order_columns[j].levels {
                    flow[column] = flow[column].add(&payoff);
                }
            }
        }
        problem.growth.base_cash.push(base);
        problem.growth.cash_flow.push(flow);
        problem.growth.fixed_cost.push(Q::zero());
        problem
            .growth
            .unit_cost
            .push(vec![Q::zero(); problem.growth.portfolio_a.columns]);
        problem.growth.continuation.push(Q::zero());
    }
    problem.growth.credal = static_domain(law.survivors, payouts.len())?;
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
        domain: &domain,
        survivors: assessment.survivors(),
    };
    let intervention = crate::settlement::response::committed(assessment)?
        .map(|r| super::release::intervention(input, &r).map(Arc::new))
        .transpose()?;
    let mut decision = super::decide_input_conditioned(input, Some(&law));
    decision.intervention = intervention;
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
mod tests;
