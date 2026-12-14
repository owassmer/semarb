//! System One's fold over a whole tape, read-only: every listing read from its declaration, every
//! construction's programs compiled from the determinations the tape records, the hypergraph
//! lowered, and every joint factor held to the determinations of its claims (`ACCEPTANCE.md` D4).
//! No order, keeper or account record is read.
use desk::Desk;
use exact::unit::{Denominator, Dimension};
use reading::semantic::egraph::{ClaimKey, JointFactor, Unlowered, WallAuthority};
use reading::semantic::live::SystemOne;
use reading::semantic::relation::check_factors;
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};

// classified(objective_output): how many violations a report names whole; the count is always whole
const EXAMPLES: usize = 20;

fn utf8(bytes: &[u8]) -> Result<String, String> {
    String::from_utf8(bytes.to_vec()).map_err(|_| "a name that is not UTF-8".to_owned())
}

fn factors_json(factors: &[JointFactor]) -> Value {
    let mut sizes = BTreeMap::<usize, usize>::new();
    let mut kinds = BTreeMap::<String, usize>::new();
    for f in factors {
        *sizes.entry(f.claims.len()).or_default() += 1;
        for a in &f.authorities {
            let kind = match a {
                WallAuthority::VenueEnforced { .. } => "venue enforced".to_owned(),
                WallAuthority::Compiled { compiler, .. } => format!("compiled by {compiler}"),
                WallAuthority::Inferred { kind, .. } => format!("inferred: {kind}"),
            };
            *kinds.entry(kind).or_default() += 1;
        }
    }
    json!({ "factors": factors.len(), "by_claims": sizes, "authority_kinds": kinds.len() })
}

fn main() -> Result<(), String> {
    let path = std::env::args_os().nth(1).ok_or("expected tape path")?;
    let mut desk =
        Desk::open_with_rolling_limit(Path::new(&path), 0).map_err(|e| e.to_string())?;
    desk.catch_up().map_err(|e| e.to_string())?;
    let view = desk.view();
    let listings = view.resolved_listings().len();
    let started = std::time::Instant::now();
    let mut one = SystemOne::new("system-one census")?;
    one.read_view(view)?;
    let fold_seconds = started.elapsed().as_secs_f64();
    let started = std::time::Instant::now();
    let lowered = one.lowered()?;
    let mut by_size: Vec<(usize, &str)> = one.constructions().map(|(name, n)| (n, name)).collect();
    by_size.sort_by(|a, b| b.cmp(a));
    let singles = by_size.iter().filter(|(n, _)| *n == 1).count();
    let largest: Vec<Value> = by_size
        .iter()
        .take(EXAMPLES)
        .map(|(n, name)| json!({ "listings": n, "construction": name }))
        .collect();
    let smallest: Vec<&str> = by_size.iter().rev().take(EXAMPLES).map(|(_, name)| *name).collect();
    let lower_seconds = started.elapsed().as_secs_f64();
    // What one contract of each determined listing paid, in its asset.
    let mut paid = BTreeMap::new();
    for fix in view.payout_fixes().values() {
        if fix.disputed {
            continue;
        }
        let per_contract = matches!(
            (fix.unit.numerator(), fix.unit.denominator()),
            (
                Dimension::Asset { .. },
                Denominator::Of {
                    dimension: Dimension::Count
                }
            )
        );
        if !per_contract {
            continue;
        }
        paid.insert(
            ClaimKey {
                registry: utf8(fix.listing.id().registry())?,
                code: utf8(fix.listing.id().code())?,
            },
            fix.unit.quantity(&fix.value),
        );
    }
    // D4 on the declared path: each determined listing whose declared terms compile a measured
    // program, evaluated at the value the venue states it settled on, against what it paid.
    let mut compiler = reading::outcome::Compiler::default();
    let mut declared = BTreeMap::<String, usize>::new();
    let mut declared_violations: Vec<Value> = Vec::new();
    for fix in view.payout_fixes().values() {
        let Some(listing) = view.listing(&fix.listing) else {
            *declared.entry("retired listing".into()).or_default() += 1;
            continue;
        };
        let law = match compiler.compile(view, &listing) {
            Ok(law) => law,
            Err(why) => {
                *declared.entry(format!("not compiled: {why}")).or_default() += 1;
                continue;
            }
        };
        let Some(measured) = law.measurement() else {
            *declared.entry("no measured program".into()).or_default() += 1;
            continue;
        };
        let Some(stated) = fix.stated_underlying.as_ref().and_then(|s| s.value.clone()) else {
            *declared.entry("no stated number".into()).or_default() += 1;
            continue;
        };
        // What one contract's award is at the stated value, by the declared program, against what
        // the venue determined it is.
        let program = measured.normal.amount(&stated);
        let venue = fix.unit.quantity(&fix.value);
        if program == venue {
            *declared.entry("reproduced".into()).or_default() += 1;
        } else {
            *declared.entry("discrepancy".into()).or_default() += 1;
            if declared_violations.len() < EXAMPLES {
                declared_violations.push(json!({
                    "listing": utf8(fix.listing.id().code())?,
                    "stated": reading::semantic::determination::number_text(&stated),
                    "program_pays": reading::semantic::determination::number_text(&program),
                    "venue_paid": reading::semantic::determination::number_text(&venue),
                }));
            }
        }
    }
    let certified = check_factors(&lowered.factors, &paid);
    let credal = check_factors(&lowered.credal_factors, &paid);
    let mut unlowered = BTreeMap::<String, usize>::new();
    for (_, why) in &lowered.unlowered {
        let key = match why {
            Unlowered::WordObservation => "word observation".to_owned(),
            Unlowered::ForeignInput(_) => "foreign input".to_owned(),
            Unlowered::UnwrittenSlot(_) => "unwritten slot".to_owned(),
            Unlowered::NotPiecewise(why) => format!("not piecewise: {why}"),
            Unlowered::OneOutcome => "one outcome".to_owned(),
        };
        *unlowered.entry(key).or_default() += 1;
    }
    let mut classes = BTreeMap::<usize, usize>::new();
    for members in lowered.coordinate_classes.values() {
        if members.len() > 1 {
            *classes.entry(members.len()).or_default() += 1;
        }
    }
    let violations = |v: &[(Vec<ClaimKey>, Vec<exact::num::Q>)]| -> Value {
        v.iter()
            .take(EXAMPLES)
            .map(|(claims, paid)| {
                json!({
                    "claims": claims.iter().map(|c| c.code.clone()).collect::<Vec<_>>(),
                    "paid": paid.iter().map(reading::semantic::determination::number_text).collect::<Vec<_>>(),
                })
            })
            .collect()
    };
    let census = one.census();
    println!(
        "{}",
        json!({
            "tape": path.to_string_lossy(),
            "cut": view.cut_u64(),
            "view_listings": listings,
            "determinations_in_view": view.payout_fixes().len(),
            "fold_seconds": fold_seconds,
            "lower_seconds": lower_seconds,
            "census": {
                "listings": census.listings,
                "unread": census.unread,
                "determinations": census.determinations,
                "trials": census.trials,
                "untried": census.untried,
                "constructions": census.constructions,
                "explained_constructions": census.explained_constructions,
                "unexplained_constructions": census.unexplained_constructions.len(),
                "unexplained_by_why": census.unexplained_constructions,
                "readings": census.readings,
                "tick_zero_readings": census.tick_zero_readings,
                "without_candidates": census.without_candidates,
                "weighed_readings": census.weighed_readings,
                "unweighed_readings": census.unweighed_readings,
                "governing_pages": census.governing_pages,
                "unreadable_governing": census.unreadable_governing,
                "tick_zero_settled": census.tick_zero_settled,
                "lessons": census.lessons,
                "largest_constructions": largest,
                "single_listing_constructions": singles,
                "single_listing_examples": smallest,
                "combinations": census.combinations,
                "combination_factors": census.combination_factors,
                "undeclared": census.undeclared,
                "declared_readings": census.declared_readings,
                "contradicted": census.contradicted,
                "without_program": census.without_program,
                "unexplained": census.unexplained,
                "refuted_kinds": census.refuted_kinds,
            },
            "lowered": {
                "claims": lowered.claims.len(),
                "certified_classes_by_size": classes,
                "certified": factors_json(&lowered.factors),
                "credal": factors_json(&lowered.credal_factors),
                "unlowered": unlowered,
            },
            "declared_programs": { "by_outcome": declared, "discrepancies": declared_violations },
            "reproduction": {
                "certified_checked": certified.checked,
                "certified_violations": certified.violations.len(),
                "certified_examples": violations(&certified.violations),
                "credal_checked": credal.checked,
                "credal_violations": credal.violations.len(),
                "credal_examples": violations(&credal.violations),
            },
        })
    );
    Ok(())
}
