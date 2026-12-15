//! System One's fold over a whole tape, read-only, record by record: every listing read from its declaration, every
//! construction's programs compiled from the determinations the tape records, the hypergraph
//! lowered, and every joint factor held to the determinations of its claims (`ACCEPTANCE.md` D4).
//! No order, keeper or account record is read.
use intake::Fold as Intake;
use exact::unit::{Denominator, Dimension};
use reading::semantic::egraph::{ClaimKey, JointFactor, Unlowered, WallAuthority};
use reading::semantic::live::{Standing, SystemOne};
use reading::semantic::relation::check_factors;
use serde_json::{json, Value};
use std::{collections::BTreeMap, path::Path};
use tape::store::TapeReader;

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

/// This process's peak resident set, in kB, as Linux states it (`VmHWM` in /proc/self/status);
/// none where the system states no such line.
fn peak_rss_kb() -> Option<u64> {
    let Ok(status) = std::fs::read_to_string("/proc/self/status") else {
        return None;
    };
    for line in status.lines() {
        let mut words = line.split_whitespace();
        if words.next() == Some("VmHWM:") {
            return match words.next().map(str::parse::<u64>) {
                Some(Ok(kb)) => Some(kb),
                Some(Err(_)) | None => None,
            };
        }
    }
    None
}

fn main() -> Result<(), String> {
    let path = std::env::args_os().nth(1).ok_or("expected tape path")?;
    // The tape record by record, as the decider meets it: each record's events applied to the
    // view, then folded into System One. A series a venue relays reaches the fold this way only.
    let mut reader = TapeReader::open(Path::new(&path)).map_err(|e| e.to_string())?;
    // A tape cut from a recorded one refers to bodies the recorded tape's blob store holds: a
    // second argument names that tape.
    let blobs = match std::env::args_os().nth(2) {
        Some(source) => TapeReader::open(Path::new(&source))
            .map_err(|e| e.to_string())?
            .blob_store(),
        None => reader.blob_store(),
    };
    let bodies = desk::tape_bodies(blobs.clone());
    let mut desk = Intake::with_blob_store(blobs);
    let mut one = SystemOne::new("system-one census")?.with_bodies(std::sync::Arc::clone(&bodies));
    // A recording whose recorder kept no copy of the documents its settlement terms cite compiles
    // them from the pinned archive possessed before it, as zstar-state's --prior takes it:
    // SEMARB_PRIOR names the archive, SEMARB_PRIOR_SHA256 its pin's digest and
    // SEMARB_PRIOR_BEFORE_NS the recording's boundary.
    let mut prior_sha256: Option<String> = None;
    let mut prior: Option<std::sync::Arc<reading::archive::Prior>> = None;
    if let Some(dir) = std::env::var_os("SEMARB_PRIOR") {
        let before: u64 = std::env::var("SEMARB_PRIOR_BEFORE_NS")
            .map_err(|_| "SEMARB_PRIOR needs SEMARB_PRIOR_BEFORE_NS")?
            .parse()
            .map_err(|_| "SEMARB_PRIOR_BEFORE_NS is a count of nanoseconds")?;
        let stated = std::env::var("SEMARB_PRIOR_SHA256").map_err(|_| "SEMARB_PRIOR needs SEMARB_PRIOR_SHA256")?;
        let opened = std::sync::Arc::new(reading::archive::Prior::open(Path::new(&dir), before)?);
        let digest: String = opened.digest().iter().map(|b| format!("{b:02x}")).collect();
        if digest != stated {
            return Err(format!("the prior archive's pin is {digest}, not {stated}"));
        }
        one = one.with_prior(std::sync::Arc::clone(&opened));
        prior = Some(opened);
        prior_sha256 = Some(digest);
    }
    // A third argument stops the fold after that many records.
    let limit: Option<u64> = match std::env::args().nth(3) {
        Some(n) => Some(n.parse().map_err(|_| "a record count")?),
        None => None,
    };
    // A fourth argument names where each listing's placement and each family's coordinates go,
    // one JSON object a line: `<it>.placements.jsonl` and `<it>.families.jsonl`. Two folds of one
    // tape then compare listing by listing: which determinations each explains, not only how many.
    let placements_to: Option<String> = std::env::args().nth(4);
    let mut fold_seconds = 0.0;
    // The fold's time by what a transition carries: none of what System One reads (book updates,
    // prints, account records), or some of it. Each: transitions, records, seconds.
    let mut by_kind = BTreeMap::<&str, (u64, f64)>::new();
    let mut records = 0u64;
    // With SEMARB_CENSUS_VIEW_ONLY set, the view alone folds the tape: the same records' memory
    // and time without System One, so a census beside it reads System One's share as the difference.
    let view_only = std::env::var_os("SEMARB_CENSUS_VIEW_ONLY").is_some();
    let began = std::time::Instant::now();
    let mut decode_errors = BTreeMap::<String, usize>::new();
    while let Some(env) = reader.read_next().map_err(|e| e.to_string())? {
        let out = desk.take(&env);
        if let Some(error) = &out.decode_error {
            *decode_errors
                .entry(format!("{}:{}", error.origin, error.channel))
                .or_default() += 1;
        }
        let read = out.transition.events().any(|e| {
            matches!(
                e,
                view::Event::ListingDeclared { .. }
                    | view::Event::AgreementTerms { .. }
                    | view::Event::Determination { .. }
                    | view::Event::SettlementFinalized { .. }
                    | view::Event::SourceServed { .. }
                    | view::Event::StreamTick { .. }
            )
        });
        let started = std::time::Instant::now();
        if !view_only {
            one.apply_transition(desk.view(), out.transition.events())?;
        }
        let took = started.elapsed().as_secs_f64();
        fold_seconds += took;
        let kind = if read { "carries what System One reads" } else { "carries nothing System One reads" };
        let entry = by_kind.entry(kind).or_insert((0, 0.0));
        entry.0 += 1;
        entry.1 += took;
        records += 1;
        // A growth curve as the fold goes: records, seconds, System One's seconds and the peak
        // resident set so far, every ten thousand records.
        // classified(objective_output): one progress line per ten thousand records
        if records % 10_000 == 0 {
            eprintln!(
                "{}",
                json!({
                    "records": records,
                    "seconds": began.elapsed().as_secs_f64(),
                    "system_one_seconds": fold_seconds,
                    "peak_rss_kb": peak_rss_kb(),
                    "view_only": view_only,
                })
            );
        }
        if limit.is_some_and(|n| records >= n) {
            break;
        }
    }
    eprintln!("{}", json!({ "records": records, "fold_seconds_by_transition_kind": by_kind }));
    let view = desk.view();
    let listings = view.resolved_listings().len();
    // Each claim's fixing, by the term it reads and what establishes it.
    let mut terms = BTreeMap::<String, usize>::new();
    for listing in view.resolved_listings() {
        let claim = ClaimKey {
            registry: utf8(listing.agreement.id().registry())?,
            code: utf8(listing.agreement.id().code())?,
        };
        let Some(term) = one.observation_term(&claim) else {
            *terms.entry("none".into()).or_default() += 1;
            continue;
        };
        let term = &term;
        let mut said = term.fixing.series.id.clone();
        for op in &term.fixing.operators {
            said.push_str(&format!(" | {}", utf8(&op.op.1)?));
            for (name, value) in &op.params {
                let stated = match value {
                    exact::schema::ParamValue::Scalar { value } => {
                        reading::semantic::determination::number_text(value)
                    }
                    exact::schema::ParamValue::Quantity { quantity } => utf8(quantity.id().code())?,
                    exact::schema::ParamValue::Instant { .. } => "<its instant>".to_owned(),
                    exact::schema::ParamValue::Asset { .. }
                    | exact::schema::ParamValue::Flag { .. }
                    | exact::schema::ParamValue::Legs { .. }
                    | exact::schema::ParamValue::Agreement { .. }
                    | exact::schema::ParamValue::Source { .. }
                    | exact::schema::ParamValue::Inline { .. } => "<other>".to_owned(),
                };
                said.push_str(&format!(" {}={stated}", utf8(&name.1)?));
            }
        }
        let basis = match &term.basis {
            Some(WallAuthority::Inferred { kind, .. }) => {
                kind.split(" of ").next().map(str::to_owned).ok_or("a kind")?
            }
            Some(WallAuthority::VenueEnforced { .. } | WallAuthority::Compiled { .. }) => "certified".to_owned(),
            None => "tick zero, no settled listing yet".to_owned(),
        };
        *terms.entry(format!("{said} [{basis}]")).or_default() += 1;
    }
    let observed = one.census().observed;
    let observation = json!({
        "series": observed.series,
        "values": observed.values,
        "groups": observed.groups,
        "explained": observed.explained,
        "ambiguous": observed.ambiguous,
        "chosen_by_issuer": observed.chosen_by_issuer,
        "refuted": observed.refuted,
        "untested": observed.untested,
        "determinations": observed.determinations,
        "unheld_determinations": observed.unheld_determinations,
        "tick_zero_settled": observed.tick_zero_settled,
        "listings_by_term": terms,
    });
    // Stated before the hypergraph is lowered, which is the longer step.
    eprintln!("{}", json!({ "fold_seconds": fold_seconds, "observation": observation }));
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
    // The lowering as the catalog writes it (each program once, each use its digest), against
    // what it would take with each use carrying its program's graph.
    let written = reading::semantic::wire::relation_bytes(&lowered).len();
    let held = lowered.programs();
    let graph_bytes = |id: &[u8; 32]| {
        use view::encoding::Encoded as _;
        let mut out = Vec::new();
        if let Some(p) = held.get(id) {
            p.graph().encode(&mut out);
        }
        out.len()
    };
    let mut uses = 0usize;
    let mut by_value = written;
    let mut table = 0usize;
    for id in held.keys() {
        table += graph_bytes(id) + id.len();
    }
    by_value -= table;
    for c in &lowered.claims {
        let read: Vec<&reading::formula::Program> = match &c.reading {
            reading::semantic::egraph::LoweredReading::Collapsed { program } => vec![program],
            reading::semantic::egraph::LoweredReading::Competing { alternatives, .. } => {
                alternatives.iter().map(|a| &a.program).collect()
            }
        };
        for p in c.programs.iter().chain(read) {
            uses += 1;
            by_value = by_value - p.id().len() + graph_bytes(p.id());
        }
    }
    let functions = lowered
        .factors
        .iter()
        .chain(&lowered.credal_factors)
        .filter_map(|f| match &f.allowed {
            reading::semantic::egraph::Allowed::Function { program } => Some(program),
            reading::semantic::egraph::Allowed::Rows(_) => None,
        });
    for p in functions.chain(lowered.normative_programs.iter().map(|(_, _, p)| p)) {
        by_value = by_value - p.id().len() + graph_bytes(p.id());
    }
    let wire = json!({
        "bytes": written,
        "programs_held": held.len(),
        "program_uses_by_claims": uses,
        "bytes_with_each_use_carrying_its_program": by_value,
    });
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
    // With the same archive System One compiled with, where one is given.
    let mut compiler = match &prior {
        Some(p) => reading::outcome::Compiler::historical(std::sync::Arc::clone(p)),
        None => reading::outcome::Compiler::default(),
    }
    .with_bodies(Some(bodies));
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
    // Credal factors that rest on listings reproducing one fixing, by how many claims they
    // couple: the structure the observation term adds across constructions.
    let mut on_one_fixing = BTreeMap::<usize, usize>::new();
    for f in &lowered.credal_factors {
        let rests = f.authorities.iter().any(|a| match a {
            WallAuthority::Inferred { kind, .. } => kind.split("reproduce one fixing").count() > 1,
            WallAuthority::VenueEnforced { .. } | WallAuthority::Compiled { .. } => false,
        });
        if rests {
            *on_one_fixing.entry(f.claims.len()).or_default() += 1;
        }
    }
    let census = one.census();
    println!(
        "{}",
        json!({
            "tape": path.to_string_lossy(),
            "prior_sha256": prior_sha256,
            "cut": view.cut_u64(),
            "view_listings": listings,
            "footprint": one
                .footprint()
                .into_iter()
                .map(|(name, (entries, bytes))| (name.to_owned(), json!({ "entries": entries, "bytes": bytes })))
                .collect::<serde_json::Map<String, Value>>(),
            "lowered_bytes": wire,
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
                "unaligned_texts": census.unaligned_texts,
            },
            "decode_errors": decode_errors,
            "observation": observation,
            "lowered": {
                "claims": lowered.claims.len(),
                "certified_classes_by_size": classes,
                "certified": factors_json(&lowered.factors),
                "credal": factors_json(&lowered.credal_factors),
                "credal_on_one_fixing_by_claims": on_one_fixing,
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
    if let Some(prefix) = placements_to {
        let placements = one.placements()?;
        write_lines(
            &format!("{prefix}.placements.jsonl"),
            placements.iter().map(|p| {
                let (standing, why) = match p.standing {
                    Standing::Explained => ("explained", None),
                    Standing::Unexplained(why) => ("unexplained", Some(why)),
                    Standing::WithoutProgram => ("without program", None),
                };
                json!({
                    "registry": p.claim.registry,
                    "code": p.claim.code,
                    "construction": p.construction,
                    "standing": standing,
                    "why": why,
                    "determined": p.determined,
                })
            }),
        )?;
        write_lines(
            &format!("{prefix}.families.jsonl"),
            one.family_coordinates().iter().map(|f| {
                json!({
                    "pool": f.pool,
                    "terms": f.terms,
                    "listings": f.listings,
                    "members": f.members,
                    "coordinates": f
                        .coordinates
                        .iter()
                        .map(|(name, declaring, writing)| json!([name, declaring, writing]))
                        .collect::<Vec<_>>(),
                })
            }),
        )?;
    }
    Ok(())
}

/// Write each value as one line of JSON to `path`.
fn write_lines(path: &str, lines: impl Iterator<Item = Value>) -> Result<(), String> {
    use std::io::Write;
    let file = std::fs::File::create(path).map_err(|e| format!("{path}: {e}"))?;
    let mut out = std::io::BufWriter::new(file);
    for line in lines {
        writeln!(out, "{line}").map_err(|e| format!("{path}: {e}"))?;
    }
    out.flush().map_err(|e| format!("{path}: {e}"))
}
