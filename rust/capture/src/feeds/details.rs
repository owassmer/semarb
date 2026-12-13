//! Public catalog → native security definitions. The publisher's exchange
//! identifies an occurrence, not a brokerage route. Subscriptions never
//! limit this walk. Keep the reverse relation so replacing one page cannot
//! withdraw another page's observation of the same contract.
use codec::ibkr::{ContractSpec, Request, TwsMessage};
use codec::ibkr_public::ContractPage;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Mutex;
use std::time::{Duration, Instant};

type Key = (String, i32);
type Route = Option<String>;

#[derive(Default)]
pub(crate) struct Catalog(Mutex<Index>);

#[derive(Default)]
struct Index {
    pages: BTreeMap<String, (Vec<u8>, BTreeSet<Key>)>,
    links: BTreeMap<Key, BTreeMap<String, BTreeSet<Route>>>,
    queue: VecDeque<Key>,
    queued: BTreeSet<Key>,
}

impl Index {
    fn schedule(&mut self, key: &Key) {
        if self.queued.insert(key.clone()) {
            self.queue.push_back(key.clone());
        }
    }

    fn replace(&mut self, channel: &str, digest: Vec<u8>, rows: BTreeMap<Key, BTreeSet<Route>>) {
        let keys = rows.keys().cloned().collect();
        let prior = self.pages.insert(channel.to_owned(), (digest, keys));
        if let Some((_, old)) = prior {
            for key in old {
                let sources = self.links.get_mut(&key).expect("retained product");
                sources.remove(channel);
                if sources.is_empty() {
                    self.links.remove(&key);
                } else if !rows.contains_key(&key) {
                    self.schedule(&key);
                }
            }
        }
        for (key, routes) in rows {
            self.links
                .entry(key.clone())
                .or_default()
                .insert(channel.to_owned(), routes);
            self.schedule(&key);
        }
    }
}

impl Catalog {
    pub(super) fn publish(&self, channel: &str, page: ContractPage) {
        // Each exact receipt is already on tape. Only structural revisions
        // cause new lookups; changes to the marketing quote are immaterial.
        let digest = page.declaration.digest.bytes();
        if self
            .0
            .lock()
            .expect("catalog")
            .pages
            .get(channel)
            .is_some_and(|(d, _)| d == digest)
        {
            return;
        }
        let mut rows = BTreeMap::<Key, BTreeSet<Route>>::new();
        for c in page.contracts {
            rows.entry((c.exchange, c.conid))
                .or_default()
                .insert(c.broker_exchange);
        }
        self.0
            .lock()
            .expect("catalog")
            .replace(channel, digest.to_vec(), rows);
    }

    pub(super) fn reconnect(&self) {
        let mut idx = self.0.lock().expect("catalog");
        // Put interrupted work behind contracts that have not yet had a turn.
        for key in idx.links.keys().cloned().collect::<Vec<_>>() {
            idx.schedule(&key);
        }
    }
}

struct Lookup {
    key: Key,
    sent: Instant,
    matched: bool,
}

#[derive(Default)]
pub(super) struct Session {
    requests: BTreeMap<i32, Lookup>,
    active: BTreeSet<Key>,
    revised: BTreeSet<Key>,
    retry: VecDeque<(Instant, Key)>,
}

impl Session {
    /// Nonblocking. Consume a permit only for a live, allowed, distinct
    /// request. No waits for the publisher or rate governor on the reader.
    pub(super) fn next(
        &mut self,
        catalog: &Catalog,
        excluded: &BTreeSet<String>,
        id: &mut i32,
        now: Instant,
        refresh: Duration,
        permit: impl FnOnce() -> bool,
    ) -> Result<Option<Request>, String> {
        let Ok(mut idx) = catalog.0.try_lock() else {
            return Ok(None);
        };
        while let Some((&rid, row)) = self.requests.first_key_value() {
            if now.duration_since(row.sent) < refresh {
                break;
            }
            let row = self.requests.remove(&rid).expect("first request");
            self.active.remove(&row.key);
            self.revised.remove(&row.key);
            eprintln!(
                "capture: incomplete native details req={rid} conid={}",
                row.key.1
            );
            idx.schedule(&row.key);
        }
        self.revised.retain(|key| {
            if self.active.contains(key) {
                true
            } else {
                idx.schedule(key);
                false
            }
        });
        while self.retry.front().is_some_and(|(at, _)| *at <= now) {
            let (_, key) = self.retry.pop_front().expect("due retry");
            idx.schedule(&key);
        }
        while let Some(key) = idx.queue.front().cloned() {
            let routes = idx.links.get(&key);
            if let Some(sources) =
                routes.filter(|_| !excluded.contains(&key.0) && !self.active.contains(&key))
            {
                let mut routes = sources.values().flatten().flatten();
                let exchange = routes.next().cloned();
                // Conflicting explicit routes still permit conid-only lookup;
                // never choose one of them for an order or subscription.
                let exchange = exchange.filter(|first| routes.all(|r| r == first));
                if !permit() {
                    return Ok(None);
                }
                let req_id = *id;
                *id = id.checked_add(1).ok_or("broker request id overflow")?;
                idx.queue.pop_front();
                idx.queued.remove(&key);
                let con_id = Some(key.1);
                self.active.insert(key.clone());
                self.requests.insert(
                    req_id,
                    Lookup {
                        key,
                        sent: now,
                        matched: false,
                    },
                );
                return Ok(Some(Request::ReqContractData {
                    req_id,
                    contract: ContractSpec {
                        con_id,
                        exchange,
                        ..ContractSpec::default()
                    },
                }));
            }
            if self.active.contains(&key) {
                self.revised.insert(key.clone());
            }
            idx.queue.pop_front();
            idx.queued.remove(&key);
        }
        Ok(None)
    }

    pub(super) fn matches(&self, req_id: i32, conid: i32) -> bool {
        self.requests
            .get(&req_id)
            .is_some_and(|row| row.key.1 == conid)
    }

    pub(super) fn observe(&mut self, msg: &TwsMessage, now: Instant, refresh: Duration) {
        if let TwsMessage::ContractData {
            req_id, contract, ..
        } = msg
        {
            if contract.con_id.is_some_and(|id| self.matches(*req_id, id)) {
                self.requests
                    .get_mut(req_id)
                    .expect("matched native request")
                    .matched = true;
            }
            return;
        }
        let (TwsMessage::ContractDataEnd { req_id: id }
        | TwsMessage::ErrorMessage { id: Some(id), .. }) = msg
        else {
            return;
        };
        if let Some(row) = self.requests.remove(id) {
            self.active.remove(&row.key);
            if !row.matched || matches!(msg, TwsMessage::ErrorMessage { .. }) {
                eprintln!(
                    "capture: native details refused or empty req={id} conid={}",
                    row.key.1
                );
                self.retry.push_back((now + refresh, row.key));
            }
        }
    }
}

/// A broker reply enumerates option families. Expiration, class, route
/// and multiplier jointly qualify the request. Omitted rights request
/// both sides. Shares the ordinary request budget with conId discovery.
#[derive(Default)]
pub(super) struct Options {
    pub seeds: BTreeMap<i32, (i32, view::ContractDiscoveryQuery)>,
    seen: BTreeSet<Series>,
    pending: BTreeMap<Series, view::ContractDiscoveryQuery>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Series {
    expiry: String,
    underlying: i32,
    exchange: String,
    trading_class: Option<String>,
    multiplier: Option<String>,
}

impl Options {
    pub(super) fn observe(&mut self, msg: &TwsMessage, excluded: &BTreeSet<String>) {
        let TwsMessage::SecDefOptParameter {
            req_id,
            exchange: Some(exchange),
            underlying_con_id: Some(underlying),
            trading_class,
            multiplier,
            expirations,
        } = msg
        else {
            return;
        };
        let Some((expected, seed)) = self.seeds.get(req_id) else {
            return;
        };
        if expected != underlying || exchange.is_empty() || excluded.contains(exchange) {
            return;
        }
        for expiry in expirations.iter().filter(|e| !e.is_empty()) {
            let series = Series {
                expiry: expiry.clone(),
                underlying: *underlying,
                exchange: exchange.clone(),
                trading_class: trading_class.clone().filter(|s| !s.is_empty()),
                multiplier: multiplier.clone().filter(|s| !s.is_empty()),
            };
            if self.seen.insert(series.clone()) {
                self.pending.insert(series, seed.clone());
            }
        }
    }

    pub(super) fn next(
        &mut self,
        id: &mut i32,
        queries: &mut BTreeMap<i32, view::ContractDiscoveryQuery>,
        permit: impl FnOnce() -> bool,
    ) -> Result<Option<Request>, String> {
        if self.pending.is_empty() || !permit() {
            return Ok(None);
        }
        let req_id = *id;
        *id = id.checked_add(1).ok_or("broker request id overflow")?;
        let (series, mut query) = self.pending.pop_first().expect("pending contract family");
        query.sec_type = "OPT".to_owned();
        query.exchange = series.exchange;
        query.expand_options = false;
        let contract = ContractSpec {
            symbol: Some(query.symbol.clone()),
            sec_type: Some(query.sec_type.clone()),
            exchange: Some(query.exchange.clone()),
            currency: Some(query.currency.clone()),
            last_trade_date_or_contract_month: Some(series.expiry),
            trading_class: series.trading_class,
            multiplier: series.multiplier,
            right: query.right.clone(),
            ..ContractSpec::default()
        };
        queries.insert(req_id, query);
        Ok(Some(Request::ReqContractData { req_id, contract }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use codec::ibkr_public::contract_page;
    const SOURCE: &str = "rest/prediction/contract/list:FORECASTX:751047542";
    const PAGE: &[u8] = include_bytes!("../../../../rows/evidence/sources/a8675efa6fb939fc283a8066cb43b40cdb87532691ff3c9364f48caff7c080e0.json");

    #[test]
    fn chain_walk_preserves_routes_classes_expirations_and_unspecified_rights() {
        let declarations =
            codec::terms::decode_venue_terms(include_bytes!("../../../../rows/sources/ibkr.json"))
                .unwrap();
        let query = declarations
            .iter()
            .find_map(|event| {
                let view::Event::VenueTermDeclared(term) = event else {
                    return None;
                };
                let view::VenueTermRule::FeedManifest(m) = &term.rule else {
                    return None;
                };
                m.brokerage_session
                    .as_ref()?
                    .discovery_queries
                    .iter()
                    .find(|q| q.expand_options)
            })
            .unwrap();
        let mut options = Options::default();
        options.seeds.insert(7, (137851301, query.clone()));
        let mut requests = BTreeMap::new();
        let mut id = 8;
        for route in ["IBUSOPT", "CBOE", "SMART", "SMART"] {
            let msg = TwsMessage::SecDefOptParameter {
                req_id: 7,
                exchange: Some(route.into()),
                underlying_con_id: Some(137851301),
                trading_class: Some("XSP".into()),
                multiplier: Some("100".into()),
                expirations: vec!["20261214".into(), "20281215".into()],
            };
            options.observe(&msg, &BTreeSet::new());
        }
        assert!(options
            .next(&mut id, &mut requests, || false)
            .unwrap()
            .is_none());
        assert_eq!(id, 8);
        let mut classes = BTreeSet::new();
        while let Some(req) = options.next(&mut id, &mut requests, || true).unwrap() {
            req.to_v228_payload().unwrap();
            let Request::ReqContractData { contract, req_id } = req else {
                panic!("contract request")
            };
            assert_eq!(contract.trading_class.as_deref(), Some("XSP"));
            assert_eq!(contract.multiplier.as_deref(), Some("100"));
            assert!(contract.right.is_none());
            assert_eq!(
                contract.exchange.as_ref(),
                Some(&requests[&req_id].exchange)
            );
            assert!(classes.insert((
                contract.exchange,
                contract.last_trade_date_or_contract_month
            )));
        }
        assert_eq!(classes.len(), 6);
    }

    #[test]
    fn catalog_walk_is_paced_route_aware_and_independent_of_market_lines() {
        let catalog = Catalog::default();
        let page = || contract_page(SOURCE, "", PAGE).expect("NHS public page");
        let mut expected: BTreeSet<_> = page().contracts.map(|row| row.conid).collect();
        assert!(!expected.is_empty());
        // Another publisher on a complex page is not a routing code, even
        // if its conid coincides with a key on an allowed exchange.
        let mut amended: serde_json::Value = serde_json::from_slice(PAGE).unwrap();
        let mut other = amended["complex_contracts"][0]["contracts"][0].clone();
        other["exchange"] = serde_json::json!("KALSHI");
        amended["complex_contracts"][0]["contracts"]
            .as_array_mut()
            .unwrap()
            .push(other);
        let bytes = serde_json::to_vec(&amended).unwrap();
        let read = || contract_page(SOURCE, "", &bytes).unwrap();
        let excluded = BTreeSet::from(["KALSHI".to_owned()]);
        catalog.publish(SOURCE, read());
        let mut session = Session::default();
        let now = Instant::now();
        let refresh = Duration::from_secs(60);
        let mut id = 100;
        assert!(session
            .next(&catalog, &excluded, &mut id, now, refresh, || false)
            .unwrap()
            .is_none());
        assert_eq!(id, 100);
        while let Some(req) = session
            .next(&catalog, &excluded, &mut id, now, refresh, || true)
            .unwrap()
        {
            req.to_v228_payload().unwrap();
            let Request::ReqContractData { req_id, contract } = req else {
                panic!("unexpected subscription");
            };
            assert!(contract.exchange.is_none());
            let native = contract.con_id.unwrap();
            assert!(expected.remove(&native));
            assert!(session.matches(req_id, native));
            assert!(!session.matches(req_id, 0));
            assert!(!session.matches(-1, native));
            session.observe(
                &TwsMessage::ContractData {
                    req_id,
                    contract,
                    min_tick: None,
                    details: Box::default(),
                },
                now,
                refresh,
            );
            session.observe(&TwsMessage::ContractDataEnd { req_id }, now, refresh);
            assert!(!session.matches(req_id, native));
        }
        assert!(expected.is_empty());
        catalog.publish(SOURCE, read());
        assert!(session
            .next(&catalog, &excluded, &mut id, now, refresh, || true)
            .unwrap()
            .is_none());
        catalog.reconnect();
        assert!(session
            .next(&catalog, &excluded, &mut id, now, refresh, || true)
            .unwrap()
            .is_some());
    }

    #[test]
    fn page_replacement_and_error_preserve_other_sources() {
        let catalog = Catalog::default();
        let mut session = Session::default();
        let now = Instant::now();
        let refresh = Duration::from_secs(1);
        let mut id = 1;
        let key = ("publisher".to_string(), 42);
        let rows = BTreeMap::from([(key.clone(), BTreeSet::from([None]))]);
        let replace = |ch, rows| catalog.0.lock().unwrap().replace(ch, vec![], rows);
        replace("a", rows.clone());
        replace("b", rows);
        replace("a", BTreeMap::new());
        let next = |s: &mut Session, id: &mut i32, time| {
            s.next(&catalog, &BTreeSet::new(), id, time, refresh, || true)
                .unwrap()
        };
        assert!(next(&mut session, &mut id, now).is_some());
        session.observe(&TwsMessage::ContractDataEnd { req_id: 1 }, now, refresh);
        assert!(next(&mut session, &mut id, now).is_none());
        assert!(next(&mut session, &mut id, now + refresh).is_some());
        replace("b", BTreeMap::new());
        assert!(next(&mut session, &mut id, now + refresh + refresh).is_none());
    }
}
