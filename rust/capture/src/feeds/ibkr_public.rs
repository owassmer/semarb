//! Public calendar traversal. The broker groups marketing quotes across
//! exchanges. Only exchange-qualified component links determine where to
//! look next. No credentials, private state, prices or order capabilities.
use super::{
    gunzip_strict, percent_encode_query, record_http_body, AsyncTapeSink, FeedManifestSpec,
    KeepAlivePool, Priority, RateGovernor, StopSignal, TrustStore,
};
pub use codec::ibkr_public::CATALOG;
use codec::ibkr_public::{index, is_index, ROOT};
#[cfg(test)]
use serde_json::Value;
use std::{
    collections::{BTreeSet, VecDeque},
    sync::Arc,
    time::Duration,
};
const CONTRACTS: &str = "rest/prediction/contract/list:FORECASTX:";
#[derive(Debug, Clone, Ord, PartialOrd, Eq, PartialEq)]
enum Request {
    Index(String),
    Product(i32),
}
impl Request {
    fn route(&self) -> (String, String) {
        match self {
            Self::Index(path) => (CATALOG.to_owned(), path.clone()),
            Self::Product(id) => (
                format!("{CONTRACTS}{id}"),
                format!("{ROOT}contract/list?conid={id}&exchange=FORECASTX"),
            ),
        }
    }
    fn declared(channel: &str, path: &str) -> Result<Self, String> {
        if channel == CATALOG && is_index(path) {
            return Ok(Self::Index(path.to_owned()));
        }
        let (_, raw) = channel
            .rsplit_once(':')
            .ok_or("invalid public calendar locator")?;
        let id = raw.parse::<i32>().map_err(|e| e.to_string())?;
        if id <= 0 {
            return Err("invalid public calendar locator".into());
        }
        let product = Self::Product(id);
        let (ch, url) = product.route();
        if ch != channel || url != path {
            return Err("mismatched public calendar identity".into());
        }
        Ok(product)
    }
}
fn links(body: &[u8]) -> Result<BTreeSet<Request>, String> {
    let catalog = index(body)?;
    let mut found: BTreeSet<_> = catalog.products.into_iter().map(Request::Product).collect();
    for name in catalog.names {
        // The public search grammar accepts at most 32 characters (HTTP 400
        // at 33). Broaden only the query; keep all returned names and conids.
        let prefix: String = name.chars().take(32).collect();
        found.insert(Request::Index(format!(
            "{ROOT}product/search?prefix={}",
            percent_encode_query(&prefix)
        )));
    }
    Ok(found)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run(
    origin: String,
    stream_id: u64,
    manifest: FeedManifestSpec,
    writer: Arc<AsyncTapeSink>,
    trust: Arc<TrustStore>,
    governor: Arc<RateGovernor>,
    catalog: Arc<super::details::Catalog>,
    stop: StopSignal,
) {
    let Some(host) = manifest.public_rest_host.as_deref() else {
        stop.trigger("missing public calendar host");
        return;
    };
    let mut roots = vec![];
    for ep in &manifest.rest_endpoints {
        let request = Request::declared(&ep.channel, &ep.path);
        if origin != "ibkr-public"
            || ep.require_auth
            || ep.auth_only
            || !matches!(ep.host_kind, view::RestHostKind::Public)
            || !matches!(ep.pagination, view::PaginationSpec::Single)
        {
            stop.trigger("public calendar requires public GET");
            return;
        }
        match request {
            Ok(req) => roots.push(req),
            Err(e) => {
                stop.trigger(&e);
                return;
            }
        }
    }
    let mut pool = KeepAlivePool::new(writer.latency());
    let mut known = BTreeSet::new();
    while !stop.is_stopped() {
        let mut queue = roots.iter().chain(&known).cloned().collect::<VecDeque<_>>();
        let mut visited = BTreeSet::new();
        while let Some(req) = queue.pop_front() {
            if stop.is_stopped() {
                return;
            }
            if !visited.insert(req.clone()) {
                continue;
            }
            let (channel, path) = req.route();
            let response = pool
                .get(
                    &origin,
                    Priority::LiveDiscovery,
                    &governor,
                    host,
                    443,
                    &path,
                    &[super::Header::plain("User-Agent", "SemArb/1.0")],
                    &trust,
                    &stop,
                )
                .map_err(|e| e.to_string())
                .and_then(gunzip_strict);
            let (status, body) = match response {
                Ok(x) => x,
                Err(e) => {
                    eprintln!("capture: public calendar {path}: {e}");
                    continue;
                }
            };
            if matches!(status, 401 | 403) {
                eprintln!("capture: public calendar {path}: HTTP {status}, stopping public lane");
                return;
            }
            if status != 200 {
                eprintln!("capture: public calendar {path}: HTTP {status}");
                continue;
            }
            match req {
                Request::Index(_) => {
                    let children = links(&body);
                    if !record_http_body(pool.arrived(), 
                        &writer,
                        &stop,
                        stream_id,
                        &origin,
                        &format!("{CATALOG}:https://{host}{path}"),
                        "",
                        status,
                        body,
                    ) {
                        return;
                    }
                    let children = match children {
                        Ok(x) => x,
                        Err(e) => {
                            eprintln!("capture: public calendar {path}: {e}");
                            stop.trigger("unreadable public calendar");
                            return;
                        }
                    };
                    // Finish newly discovered native calendars immediately;
                    // breadth first through other public indexes. A cycle
                    // cannot starve existing roots or duplicate a product.
                    for child in children {
                        if !visited.contains(&child) && known.insert(child.clone()) {
                            match child {
                                Request::Index(_) => queue.push_back(child),
                                Request::Product(_) => queue.push_front(child),
                            }
                        }
                    }
                }
                Request::Product(_) => {
                    let page = codec::ibkr_public::contract_page(&channel, "", &body);
                    if !record_http_body(pool.arrived(), 
                        &writer, &stop, stream_id, &origin, &channel, "", status, body,
                    ) {
                        return;
                    }
                    match page {
                        Ok(page) => catalog.publish(&channel, page),
                        Err(error) => eprintln!("capture: public contract page {channel}: {error}"),
                    }
                }
            }
        }
        stop.sleep_interruptible(Duration::from_secs(manifest.poll_interval_secs));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn public_calendar_coverage() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let bundle = codec::provenance::load_source_bundle(&path).unwrap();
        let mut lanes = 0;
        for event in &bundle.declarations {
            let view::Event::VenueTermDeclared(term) = event else {
                continue;
            };
            if term.origin != "ibkr-public" {
                continue;
            }
            let view::VenueTermRule::FeedManifest(spec) = &term.rule else {
                continue;
            };
            lanes += 1;
            let mut declared = BTreeSet::new();
            for ep in &spec.rest_endpoints {
                assert!(!ep.require_auth && !ep.auth_only);
                let req = Request::declared(&ep.channel, &ep.path).unwrap();
                assert!(declared.insert(req));
            }
            let raw =
                |name: &str| std::fs::read(path.join("../evidence/sources").join(name)).unwrap();
            let search =
                raw("c4e707286654f3addfd73a586e624457b896c8920e64f1bebe8ac2244f1c517c.json");
            let catalog = links(&search).unwrap();
            assert!(
                catalog.contains(&Request::Product(751047542))
                    && catalog.contains(&Request::Product(758853987))
            );
            let marketing =
                raw("3a3e7f3cace2545b02452fab48df20546015ee25436946084630b7e63e9dc61b.json");
            let from_index = links(&marketing).unwrap();
            for (suffix, body) in [
                ("contract/marketing", &marketing),
                ("product/search?prefix=New", &search),
            ] {
                let route = format!("{CATALOG}:https://www.interactivebrokers.com{ROOT}{suffix}");
                assert!(codec::declared_frame("ibkr-public", &route, "", 1, body)
                    .unwrap()
                    .is_empty());
                assert!(!codec::frame_is_rolling_market_data(
                    &codec::declared().unwrap(),
                    "ibkr-public",
                    &route,
                    "",
                    200,
                    body
                ));
                assert!(codec::declared_frame("ibkr-public", &route, "private", 1, body).is_err());
                assert!(codec::declared_frame("ibkr-public", &route, "", 1, b"{}").is_err());
            }
            let index: Value = serde_json::from_slice(&marketing).unwrap();
            for c in index["contracts"].as_array().unwrap() {
                let id = i32::try_from(c["product_conid"].as_i64().unwrap()).unwrap();
                assert_eq!(
                    from_index.contains(&Request::Product(id)),
                    c["exchange"] == "FORECASTX"
                );
            }
            let bytes =
                raw("a8675efa6fb939fc283a8066cb43b40cdb87532691ff3c9364f48caff7c080e0.json");
            let (channel, target) = Request::Product(751047542).route();
            assert!(
                Request::declared(&channel, &target.replace("751047542", "758853987")).is_err()
            );
            let events = codec::declared_frame("ibkr-public", &channel, "", 1, &bytes).unwrap();
            let doc: Value = serde_json::from_slice(&bytes).unwrap();
            let expected: BTreeSet<_> = doc["complex_contracts"]
                .as_array()
                .unwrap()
                .iter()
                .flat_map(|r| r["contracts"].as_array().unwrap())
                .filter(|c| c["exchange"] == "FORECASTX")
                .flat_map(|c| [c["conid_yes"].to_string(), c["conid_no"].to_string()])
                .collect();
            let actual: BTreeSet<_> = events
                .iter()
                .filter_map(|e| {
                    if let view::Event::AgreementTerms { agreement, .. } = e {
                        if agreement.id().registry() == b"ibkr conid" {
                            Some(String::from_utf8(agreement.id().code().to_vec()).unwrap())
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                })
                .collect();
            assert!(!expected.is_empty());
            assert_eq!(actual, expected);
            println!(
                "public calendar locators={} native NHS contracts={}",
                declared.len(),
                expected.len()
            );
            assert!(codec::declared_frame("ibkr-public", &channel, "foreign", 1, &bytes).is_err());
        }
        assert_eq!(lanes, 1);
    }
}
