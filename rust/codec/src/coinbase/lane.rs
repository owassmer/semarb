//! A socket's footprint is an upper bound on what to invalidate, not proof
//! that the venue accepted, priced or delivered every requested product.
use super::{listing, read, DecodeError, Reader, ORIGIN};
use serde::Deserialize;
use std::{collections::BTreeSet, sync::Arc};
use view::{scoped_key, Event, Key};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Footprint {
    Barrier,
    Books(Arc<[Key]>),
}

pub struct BookLane {
    stream: u64,
    requested: BTreeSet<Key>,
    scope: Footprint,
    mixed: bool,
}

#[derive(Deserialize)]
struct Request {
    #[serde(rename = "type")]
    op: String,
    channel: String,
    product_ids: Option<Vec<String>>,
}
#[derive(Deserialize)]
struct Control {
    channel: String,
    events: Vec<ControlEvent>,
}
#[derive(Deserialize)]
struct ControlEvent {
    subscriptions: Option<Channels>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Channels {
    #[serde(rename = "heartbeats")]
    _heartbeats: Option<Vec<String>>,
    #[serde(alias = "l2_data")]
    level2: Option<Vec<String>>,
}

fn products(values: &[String]) -> Option<BTreeSet<Key>> {
    if values.is_empty() {
        return None;
    }
    let mut keys = BTreeSet::new();
    for id in values {
        if id.is_empty() || !keys.insert(scoped_key(listing(id).id())) {
            return None;
        }
    }
    Some(keys)
}

impl BookLane {
    pub fn new(stream: u64) -> Self {
        Self {
            stream,
            requested: BTreeSet::new(),
            scope: Footprint::Barrier,
            mixed: false,
        }
    }
    pub fn accepts(origin: &str, channel: &str, account: &str, kind: u16) -> bool {
        origin == ORIGIN
            && matches!(channel, "ws/market" | "ws/advanced")
            && account.is_empty()
            && kind == 1
    }
    pub fn footprint(&self) -> Footprint {
        self.scope.clone()
    }
    fn barrier(&mut self) {
        self.mixed = true;
        self.scope = Footprint::Barrier;
    }

    pub fn outbound(&mut self, payload: &[u8]) {
        self.scope = Footprint::Barrier;
        let Ok(v) = serde_json::from_slice::<Request>(payload) else {
            self.barrier();
            return;
        };
        if v.op != "subscribe" {
            self.barrier();
            return;
        }
        match v.channel.as_str() {
            "heartbeats" if v.product_ids.is_none() => (),
            "level2" => match v.product_ids.as_deref().and_then(products) {
                Some(keys) => self.requested.extend(keys),
                None => self.barrier(),
            },
            _ => self.barrier(),
        }
    }

    fn observe_control(&mut self, payload: &[u8]) {
        let Ok(v) = serde_json::from_slice::<Control>(payload) else {
            self.barrier();
            return;
        };
        if v.channel != "subscriptions" {
            return;
        }
        self.scope = Footprint::Barrier;
        let mut confirmed = BTreeSet::new();
        for event in v.events {
            let Some(sub) = event.subscriptions else {
                return;
            };
            if let Some(ids) = sub.level2 {
                let Some(keys) = products(&ids) else {
                    return;
                };
                confirmed.extend(keys);
            }
        }
        // The venue can acknowledge a strict subset (e.g. omit USDC aliases).
        // Keep the entire requested roster dirty, never alias or infer fills.
        if !self.mixed && !confirmed.is_empty() && confirmed.is_subset(&self.requested) {
            self.scope = Footprint::Books(self.requested.iter().cloned().collect());
        }
    }

    pub fn inbound(
        &mut self,
        channel: &str,
        payload: &[u8],
    ) -> (Footprint, Result<Vec<Event>, DecodeError>) {
        let events = match read(Reader::MarketWs, channel, "", self.stream, payload) {
            Ok(events) => events,
            Err(e) => {
                self.barrier();
                return (Footprint::Barrier, Err(e));
            }
        };
        let mut footprint = Footprint::Barrier;
        if events.is_empty() {
            self.observe_control(payload);
        } else if let Footprint::Books(roster) = &self.scope {
            let mut keys = BTreeSet::new();
            for event in &events {
                let (Event::BookSnapshot { listing, .. } | Event::BookUpdates { listing, .. }) =
                    event
                else {
                    keys.clear();
                    break;
                };
                let key = scoped_key(listing.id());
                if roster.binary_search(&key).is_err() {
                    keys.clear();
                    break;
                }
                keys.insert(key);
            }
            if keys.is_empty() {
                self.barrier();
            } else {
                footprint = Footprint::Books(keys.into_iter().collect());
            }
        }
        (footprint, Ok(events))
    }
}
