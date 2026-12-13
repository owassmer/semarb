//! Read-only cut census. No supplied claim list, relationship, portfolio or outcome.
//! Optional TWS exploration roster is not an order, a quote or a profit estimate.
use desk::{
    economic::{self, valuation::Valuation},
    Desk,
};
use latent::discovery::{Domain, Kind};
use reading::corpus::{Corpus, Rulebook};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};
use view::scoped_key;

#[path = "discovery_frontier/demand.rs"]
mod demand;

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [dir, options @ ..] = args.as_slice() else {
        return Err("TAPE [TOP DEPTH EPOCH OUTPUT]".into());
    };
    let mut desk = Desk::open_view_only(Path::new(dir)).map_err(|e| format!("{e:?}"))?;
    desk.catch_up().map_err(|e| format!("{e:?}"))?;
    let view = desk.view();
    let counts = desk.counts();
    let at = view.current_utc().ok_or("missing time")?;
    let gaps = view.acquisition_gap_summary();
    println!(
        "{}",
        json!({"cut":view.cut_u64(),"records":counts.records,"events":counts.events,"origins":counts.by_origin,"decode_errors":counts.decode_errors,"public_agreements":view.public_agreements().count(),"missing_parents":gaps.parent_agreements_missing,"unfetched":gaps.governing_sources_unfetched,"missing_bodies":gaps.governing_bodies_missing,"listings":view.resolved_listings().len(),"books":view.books().len(),"tops":view.top_quotes().len()})
    );
    if !options.is_empty() {
        if let Some(reason) = desk.stopped_reason() {
            return Err(reason.to_owned());
        }
        if counts.decode_errors != 0 {
            return Err("refusing demand from a tape with decode errors".into());
        }
        demand::publish(view, options)?;
    }
    let blobs = desk.blob_store();
    let corpus = Corpus::from_view_with_loader(view, |digest| blobs.get_verified(digest))?;
    let mut domain = Domain::from_view(view);
    let mut closed = 0usize;
    let mut claims = Vec::new();
    for book in Rulebook::listings(view) {
        let closure = book.close(&corpus);
        if closure.owed.is_empty() && closure.unread.is_empty() && closure.disputed.is_empty() {
            closed += 1;
        }
        claims.push(book.listing.agreement.clone());
    }
    let mut valuation = Valuation::default();
    valuation.refresh(view, &corpus, &claims, &[])?;
    let mut reasons = BTreeMap::new();
    for reason in valuation.faults().values() {
        *reasons.entry(reason).or_insert(0usize) += 1;
    }
    println!("{}", json!({"graph_faults_by_reason":reasons}));
    let mut graphs = 0usize;
    let mut filed = 0usize;
    for id in &claims {
        let key = scoped_key(id.id());
        if valuation.filed().get(&key).is_some() {
            filed += 1;
        }
        if let Some(graph) = valuation.graph(&key) {
            graphs += 1;
            for port in graph.ports() {
                domain.measurement(&key, port, true);
            }
        }
    }
    // Retain singleton claims. A missing neighbor is not permission to drop one.
    let emit = std::env::var_os("SEMARB_EMIT_INCIDENCE").is_some();
    let mut distribution = BTreeMap::new();
    for (anchor, members) in &domain.groups {
        *distribution
            .entry(format!("{:?}/{}", anchor.kind, members.len()))
            .or_insert(0usize) += 1;
        if emit {
            println!(
                "{}",
                json!({"anchor":tape::blob::digest_hex(&anchor.id()),"kind":format!("{:?}",anchor.kind),"key":anchor.key,"members":members})
            );
        }
    }
    if domain
        .groups
        .keys()
        .filter(|a| a.kind == Kind::Listing)
        .count()
        != view.resolved_listings().len()
        || claims.len() != view.resolved_listings().len()
    {
        return Err("listing census mismatch".into());
    }
    println!(
        "{}",
        json!({"rulebooks":claims.len(),"without_open_references":closed,"graphs_including_exploratory":graphs,"filed":filed,"faults":valuation.faults().len(),"groups_by_kind_and_arity":distribution})
    );
    drop((domain, valuation, claims));
    let inventory = view.liquidity_inventory(&at);
    println!(
        "{}",
        json!({"eligible_listings":inventory.eligible_listings().count(),"resources":inventory.resources.len(),"routes":inventory.routes.len()})
    );
    drop(inventory);
    let scan = economic::interval::scan(view)?;
    println!(
        "{}",
        json!({"ordinary_interval_proposals":scan.proposals.len(),"reports":scan.reports.len()})
    );
    drop(scan);
    let input = economic::compile_view(view, &corpus, &at);
    let mut obligations = BTreeMap::new();
    for o in &input.obligations {
        *obligations.entry(&o.required).or_insert(0usize) += 1;
    }
    println!(
        "{}",
        json!({"pools":input.pools.len(),"orders":input.orders.len(),"order_listings":input.orders.iter().map(|o|scoped_key(o.listing.id())).collect::<BTreeSet<_>>().len(),"factors":input.factors.len(),"obligations":obligations})
    );
    let result = economic::decide_input_owned(input);
    println!(
        "{}",
        json!({"admitted":result.admitted,"selected":result.selected.len(),"currency_results":result.currency_results.len(),"failed":result.failure.is_some()})
    );
    if counts.decode_errors > 0 {
        return Err("incomplete decode: see cut census".into());
    }
    Ok(())
}
