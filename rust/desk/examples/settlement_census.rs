//! Read-only census of the permanent prefix. Count all resolved listings,
//! not just orders, open books, successful parses or funded scopes. No
//! individual order, keeper or public document content leaves the fold.
use desk::Desk;
use exact::{num::Q, schema::Side};
use reading::outcome::{Compiler, Law};
use serde_json::json;
use std::{collections::BTreeMap, path::Path};

type Counts = BTreeMap<String, usize>;
fn add(counts: &mut Counts, name: &str) {
    *counts.entry(name.into()).or_default() += 1;
}

fn main() -> Result<(), String> {
    let path = std::env::args_os().nth(1).ok_or("expected tape path")?;
    let mut desk =
        Desk::open_with_rolling_limit(Path::new(&path), 0).map_err(|e| e.to_string())?;
    desk.catch_up().map_err(|e| e.to_string())?;
    let view = desk.view();
    let count = desk.counts();
    let listings = view.resolved_listings().len();
    let prefix = json!({"cut":view.cut_u64(),"ledger_records":count.records,"listings":listings,"decode_errors":count.decode_errors,"fixes":view.payout_fixes().len()});
    eprintln!("{prefix}");
    let blobs = tape::store::TapeReader::open(Path::new(&path)).map_err(|e| e.to_string())?.blob_store();
    let mut compiler = Compiler::default().with_bodies(Some(desk::tape_bodies(blobs)));
    let mut populations = BTreeMap::<String, Counts>::new();
    let mut refusals = BTreeMap::<String, Counts>::new();
    let mut checks = BTreeMap::<String, Counts>::new();
    let mut compiled = 0;
    for listing in view.resolved_listings() {
        // The full scoped registry is a report grouping, not a dispatch key.
        let name = std::str::from_utf8(listing.agreement.id().registry())
            .map_err(|_| "non UTF-8 registry")?
            .to_owned();
        let p = populations.entry(name.clone()).or_default();
        add(p, "listings");
        if !listing.obligations.is_empty() {
            add(p, "open_acquisition");
        }
        let fix = view.payout_fix(&listing.agreement);
        if fix.is_some() {
            add(p, "determinations");
        }
        let law = match compiler.compile(view, &listing) {
            Ok(s) => s,
            Err(e) => {
                add(refusals.entry(name).or_default(), &e);
                continue;
            }
        };
        compiled += 1;
        add(p, "compiled");
        match &law.law {
            Law::Exchange(_) => add(p, "exchange"),
            Law::Premium { .. } => add(p, "measured_premium"),
            Law::Complement {
                measured: Some(_), ..
            } => add(p, "measured_complement"),
            Law::Complement { measured: None, .. } => add(p, "conditional_complement"),
        }
        if listing.obligations.is_empty() {
            add(p, "compiled_without_acquisition_gap");
        }
        if law.schedule.payment_business_days.is_some()
            || law.schedule.settlement_timer_seconds.is_some()
        {
            add(p, "declared_delay");
        }
        if let Some(f) = fix {
            let tier = if f.disputed {
                "disputed"
            } else if f.preliminary {
                "preliminary"
            } else {
                "final"
            };
            let result = checks.entry(name).or_default();
            for side in [Side::Buy, Side::Sell] {
                let label = match law.observed(f, side, &Q::one()) {
                    Ok(_) => "amount_in_domain".to_owned(),
                    Err(e) => e,
                };
                let side = if side == Side::Buy { "buy" } else { "sell" };
                add(result, &format!("{tier}/{side}/{label}"));
            }
        }
    }
    let rejected: usize = refusals.values().flat_map(|r| r.values()).sum();
    if compiled + rejected != listings {
        return Err("incomplete census".into());
    }
    println!(
        "{}",
        json!({"prefix":prefix,"compiled":compiled,"refused":rejected,"by_registry":populations,"refusals":refusals,"grade_domain_checks":checks})
    );
    Ok(())
}
