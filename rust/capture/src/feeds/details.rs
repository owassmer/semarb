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

    pub(super) fn observe(&mut self, msg: &TwsMessage, now: Instant, refresh: Duration) {
        if let TwsMessage::ContractData {
            req_id, contract, ..
        } = msg
        {
            if let Some(row) = self.requests.get_mut(req_id) {
                row.matched |= contract.con_id == Some(row.key.1);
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

#[cfg(test)]
mod tests {
    use super::*;
    use codec::ibkr_public::contract_page;
    const SOURCE: &str = "rest/prediction/contract/list:FORECASTX:751047542";
    const PAGE: &[u8] = include_bytes!("../../../../rows/evidence/sources/a8675efa6fb939fc283a8066cb43b40cdb87532691ff3c9364f48caff7c080e0.json");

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
            assert!(expected.remove(&contract.con_id.unwrap()));
            session.observe(
                &TwsMessage::ContractData {
                    req_id,
                    contract,
                    min_tick: None,
                },
                now,
                refresh,
            );
            session.observe(&TwsMessage::ContractDataEnd { req_id }, now, refresh);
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
