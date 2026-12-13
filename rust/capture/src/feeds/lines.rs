//! Replacement sets of native contracts, not order instructions. Demand can
//! change without restarting the connection or losing the account stream.
use super::{BrokerageSessionSpec, StopSignal};
use codec::ibkr::{ContractSpec, Request};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    path::PathBuf,
    sync::{Arc, Mutex},
    thread,
    time::Duration,
};

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(deny_unknown_fields)]
struct Contract {
    conid: i32,
    exchange: String,
}

#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Demand {
    top: Vec<Contract>,
    depth: Vec<Contract>,
    /// Additional generic tick codes explicitly requested on each top line.
    /// Changing the set replaces tops only; depth retains its authority.
    #[serde(default)]
    generic_ticks: Vec<u32>,
}

impl Demand {
    fn parse(bytes: &[u8], top: usize, depth: usize) -> Result<Self, String> {
        let mut desired: Self = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        desired.generic_ticks.sort_unstable();
        if desired.generic_ticks.first() == Some(&0)
            || desired.generic_ticks.windows(2).any(|w| w[0] == w[1])
        {
            return Err("invalid or duplicate generic tick code".into());
        }
        let mut ids = BTreeMap::new();
        for (rows, limit) in [(&desired.depth, depth), (&desired.top, top)] {
            let mut lines = BTreeSet::new();
            if rows.len() > limit {
                return Err("requested lines exceed broker allocation".into());
            }
            for r in rows {
                if r.conid <= 0
                    || r.exchange.trim().is_empty()
                    || !lines.insert(r.conid)
                    || ids
                        .insert(r.conid, &r.exchange)
                        .is_some_and(|e| e != &r.exchange)
                {
                    return Err("invalid or conflicting contract demand".into());
                }
            }
        }
        Ok(desired)
    }
}

/// No filesystem operations on the socket thread. Atomic replacement of the
/// file replaces the whole set; a bad plan never silently selects other lines.
#[derive(Clone)]
pub(super) struct Allocation(Arc<Mutex<Arc<Demand>>>);
impl Allocation {
    pub(super) fn watch(
        path: PathBuf,
        excluded: BTreeSet<String>,
        spec: &BrokerageSessionSpec,
        stop: StopSignal,
    ) -> Result<Self, String> {
        let (top, depth) = (spec.max_top_subs, spec.max_depth_subs);
        let read = move || {
            let desired = Demand::parse(
                &std::fs::read(&path).map_err(|e| e.to_string())?,
                top,
                depth,
            )?;
            if desired
                .top
                .iter()
                .chain(&desired.depth)
                .any(|c| excluded.contains(&c.exchange))
            {
                return Err("excluded exchange in broker demand".to_owned());
            }
            Ok(desired)
        };
        let shared = Self(Arc::new(Mutex::new(Arc::new(read()?))));
        let sender = shared.clone();
        thread::Builder::new()
            .name("broker-demand".into())
            .spawn(move || {
                while !stop.is_stopped() {
                    stop.sleep_interruptible(Duration::from_millis(100));
                    match read() {
                        Ok(set) => {
                            let mut current = sender.0.lock().expect("allocation");
                            if **current != set {
                                *current = Arc::new(set);
                            }
                        }
                        Err(e) => {
                            eprintln!("capture: broker demand: {e}");
                            stop.trigger("invalid broker demand");
                            break;
                        }
                    }
                }
            })
            .map_err(|e| e.to_string())?;
        Ok(shared)
    }
}

/// A contract keeps its turn when a hot replacement temporarily reserves
/// all lines. Only flexible lines rotate, in order of discovery.
#[derive(Default)]
struct Rotation {
    queue: VecDeque<Contract>,
    seen: BTreeSet<Contract>,
    refused: BTreeSet<Contract>,
}

impl Rotation {
    fn served(&mut self, key: &Contract) {
        if let Some(pos) = self.queue.iter().position(|k| k == key) {
            self.queue.remove(pos);
            self.queue.push_back(key.clone());
        }
    }

    fn offer(
        &mut self,
        key: &Contract,
        selected: &mut Vec<Contract>,
        limit: usize,
        reservations: &Demand,
    ) -> bool {
        if limit == 0 || !self.seen.insert(key.clone()) {
            return false;
        }
        self.queue.push_back(key.clone());
        if self.refused.contains(key)
            || selected.len() == limit
            || !reservations.allows(key, selected)
        {
            return false;
        }
        selected.push(key.clone());
        true
    }

    fn select(
        &mut self,
        selected: &mut Vec<Contract>,
        reserved: &[Contract],
        limit: usize,
        reservations: &Demand,
        rotate: bool,
        open: impl Fn(&Contract) -> bool,
    ) {
        if rotate {
            // Move just the lines served in this interval behind the waiting
            // contracts. Reserved or competing routes do not consume a turn.
            for key in selected.iter().filter(|c| !reserved.contains(c)) {
                self.served(key);
            }
        }
        let open = |key: &Contract| !self.refused.contains(key) && open(key);
        selected.clear();
        selected.extend(reserved.iter().filter(|k| open(k)).cloned());
        for key in &self.queue {
            if selected.len() == limit {
                break;
            }
            if reservations.allows(key, selected) && open(key) {
                selected.push(key.clone());
            }
        }
    }
}

impl Demand {
    fn allows(&self, key: &Contract, selected: &[Contract]) -> bool {
        !selected.iter().any(|c| c.conid == key.conid)
            && !self
                .top
                .iter()
                .chain(&self.depth)
                .any(|c| c.conid == key.conid && c != key)
    }
}

pub(super) fn expired(contract: &ContractSpec, wall_ns: u64) -> bool {
    use exact::num::{Cmp, Int, Mag, Sign};
    let Some(expiry) = contract.last_trade_date_or_contract_month.as_deref() else {
        return false;
    };
    if let Some(close) = codec::ibkr::last_trade_instant(expiry) {
        let now = Int::of(Sign::Pos, Mag::from_u64(wall_ns));
        return close.ticks_ns().compare(&now) != Cmp::Greater;
    }
    // The broker also supplies plain contract months and calendar dates.
    let today = super::utc_yyyymmdd_from_wall_ns(wall_ns);
    let digits = expiry.bytes().take_while(u8::is_ascii_digit).count();
    let len = if digits >= 8 {
        8
    } else if digits >= 6 {
        6
    } else {
        return false;
    };
    expiry[..len] < today[..len]
}

#[derive(Default)]
pub(super) struct Lines {
    reservations: Arc<Demand>,
    refill: bool,
    demand: Demand,
    top: Rotation,
    depth: Rotation,
    details: BTreeMap<Contract, ContractSpec>,
    pending: BTreeMap<i32, Contract>,
    active: BTreeMap<(bool, Contract), i32>,
    bound_ticks: Vec<u32>,
}

fn next(id: &mut i32) -> Result<i32, String> {
    let old = *id;
    *id = old.checked_add(1).ok_or("broker request id overflow")?;
    Ok(old)
}

impl Lines {
    /// 354 ends the live subscription. A partial refusal (10090) can
    /// still deliver ticks, and a late refusal belongs to its request ID.
    pub(super) fn observe(
        &mut self,
        message: &codec::ibkr::TwsMessage,
        pending: &mut VecDeque<Request>,
    ) {
        let codec::ibkr::TwsMessage::ErrorMessage {
            id: Some(id),
            error_code: Some(354),
            ..
        } = message
        else {
            return;
        };
        // Rotation can queue a cancellation before the refusal arrives.
        pending.retain(|r| !matches!(r, Request::CancelMktData { req_id } if req_id == id));
        let Some(key) = self
            .active
            .iter()
            .find_map(|((depth, key), req)| (!depth && req == id).then(|| key.clone()))
        else {
            return;
        };
        self.active.remove(&(false, key.clone()));
        self.top.served(&key);
        self.demand.top.retain(|k| k != &key);
        self.top.refused.insert(key);
        self.refill = true;
    }

    pub(super) fn discovered(
        &mut self,
        contract: ContractSpec,
        top: bool,
        depth: bool,
        spec: &BrokerageSessionSpec,
        id: &mut i32,
    ) -> Result<Vec<Request>, String> {
        let (Some(conid), Some(exchange)) = (contract.con_id, contract.exchange.clone()) else {
            return Err("unaddressable broker contract".into());
        };
        let key = Contract { conid, exchange };
        let add_top = top
            && self.top.offer(
                &key,
                &mut self.demand.top,
                spec.max_top_subs,
                &self.reservations,
            );
        let add_depth = depth
            && self.depth.offer(
                &key,
                &mut self.demand.depth,
                spec.max_depth_subs,
                &self.reservations,
            );
        self.details.entry(key).or_insert(contract);
        if add_top || add_depth {
            return self.reconcile(id);
        }
        Ok(Vec::new())
    }

    pub(super) fn update(
        &mut self,
        source: Option<&Allocation>,
        spec: &BrokerageSessionSpec,
        rotate: bool,
        id: &mut i32,
    ) -> Result<Vec<Request>, String> {
        let replacement = source
            .map(|s| s.0.lock().expect("allocation").clone())
            .filter(|d| !Arc::ptr_eq(d, &self.reservations));
        if !rotate && !self.refill && replacement.is_none() {
            return Ok(Vec::new());
        }
        self.refill = false;
        // Recheck permissions on the broker refresh, never in the
        // immediate refill triggered by the refusal itself.
        if rotate {
            self.top.refused.clear();
        }
        let wall_ns = tape::clock::now().wall_ns;
        let open = |k: &Contract| self.details.get(k).is_none_or(|c| !expired(c, wall_ns));
        // Reseat changed reservations before advancing another turn.
        let advance = rotate && replacement.is_none();
        if let Some(desired) = replacement {
            self.reservations = desired;
            self.demand
                .generic_ticks
                .clone_from(&self.reservations.generic_ticks);
        }
        let fixed = &self.reservations;
        self.top.select(
            &mut self.demand.top,
            &fixed.top,
            spec.max_top_subs,
            fixed,
            advance,
            open,
        );
        self.depth.select(
            &mut self.demand.depth,
            &fixed.depth,
            spec.max_depth_subs,
            fixed,
            advance,
            open,
        );
        self.reconcile(id)
    }

    /// Resolve conids through the broker, never through caller-provided
    /// symbol aliases. Late replies cannot resurrect withdrawn demand.
    pub(super) fn resolved(
        &mut self,
        req: i32,
        contract: &ContractSpec,
        id: &mut i32,
    ) -> Result<Option<Vec<Request>>, String> {
        let Some(key) = self.pending.remove(&req) else {
            return Ok(None);
        };
        if contract.con_id != Some(key.conid)
            || contract.exchange.as_ref() != Some(&key.exchange)
            || !contract
                .local_symbol
                .as_ref()
                .is_some_and(|v| !v.is_empty())
        {
            return Err(format!(
                "broker returned a different contract for {}",
                key.conid
            ));
        }
        let closed = expired(contract, tape::clock::now().wall_ns);
        self.details.insert(key.clone(), contract.clone());
        if closed {
            // No request for a contract whose actual broker reply proves it
            // closed. Refill from the waiting contracts on the next poll.
            self.demand.top.retain(|k| k != &key);
            self.demand.depth.retain(|k| k != &key);
            self.refill = true;
        }
        self.reconcile(id).map(Some)
    }

    pub(super) fn unresolved(&mut self, req: i32) -> bool {
        self.pending.remove(&req).is_some()
    }

    fn reconcile(&mut self, id: &mut i32) -> Result<Vec<Request>, String> {
        let mut out = Vec::new();
        let ticks_changed = self.bound_ticks != self.demand.generic_ticks;
        self.active.retain(|(depth, key), req| {
            if (*depth || !ticks_changed)
                && (if *depth {
                    &self.demand.depth
                } else {
                    &self.demand.top
                })
                .contains(key)
            {
                return true;
            }
            out.push(if *depth {
                Request::CancelMktDepth {
                    req_id: *req,
                    is_smart_depth: false,
                }
            } else {
                Request::CancelMktData { req_id: *req }
            });
            false
        });
        self.bound_ticks.clone_from(&self.demand.generic_ticks);
        let ticks = self
            .bound_ticks
            .iter()
            .map(u32::to_string)
            .collect::<Vec<_>>()
            .join(",");
        for (depth, contracts) in [(true, &self.demand.depth), (false, &self.demand.top)] {
            for key in contracts {
                if self.active.contains_key(&(depth, key.clone())) {
                    continue;
                }
                let mut contract = ContractSpec {
                    con_id: Some(key.conid),
                    exchange: Some(key.exchange.clone()),
                    ..ContractSpec::default()
                };
                let Some(details) = self.details.get(key) else {
                    if !self.pending.values().any(|p| p == key) {
                        let req_id = next(id)?;
                        self.pending.insert(req_id, key.clone());
                        out.push(Request::ReqContractData { req_id, contract });
                    }
                    continue;
                };
                contract.local_symbol = details.local_symbol.clone();
                contract.symbol = details.symbol.clone();
                contract.sec_type = details.sec_type.clone();
                contract.currency = details.currency.clone();
                let req_id = next(id)?;
                self.active.insert((depth, key.clone()), req_id);
                out.push(if depth {
                    Request::ReqMktDepth {
                        req_id,
                        contract,
                        num_rows: 10,
                        is_smart_depth: false,
                    }
                } else {
                    Request::ReqMktData {
                        req_id,
                        contract,
                        generic_tick_list: ticks.clone(),
                        snapshot: false,
                    }
                });
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn session() -> BrokerageSessionSpec {
        codec::terms::decode_venue_terms(include_bytes!("../../../../rows/sources/ibkr.json"))
            .unwrap()
            .into_iter()
            .find_map(|event| {
                let view::Event::VenueTermDeclared(term) = event else {
                    return None;
                };
                let view::VenueTermRule::FeedManifest(m) = term.rule else {
                    return None;
                };
                m.brokerage_session
            })
            .unwrap()
    }

    #[test]
    fn broker_close_frees_a_reserved_line_at_the_zoned_instant() {
        let mut spec = session();
        spec.max_top_subs = 1;
        let key = Contract {
            conid: 757582345,
            exchange: "FORECASTX".into(),
        };
        let allocation = Allocation(Arc::new(Mutex::new(Arc::new(Demand {
            top: vec![key.clone()],
            ..Demand::default()
        }))));
        let mut lines = Lines::default();
        let mut id = 100;
        lines
            .update(Some(&allocation), &spec, false, &mut id)
            .unwrap();
        let next = ContractSpec {
            con_id: Some(769643997),
            exchange: Some(key.exchange.clone()),
            local_symbol: Some("NHS_1226_990000_YES".into()),
            ..ContractSpec::default()
        };
        assert!(lines
            .discovered(next, true, false, &spec, &mut id)
            .unwrap()
            .is_empty());
        let closed = ContractSpec {
            con_id: Some(key.conid),
            exchange: Some(key.exchange),
            local_symbol: Some("NHS_1226_790000_YES".into()),
            last_trade_date_or_contract_month: Some("20241212 23:00:00 US/Central".into()),
            ..ContractSpec::default()
        };
        let end = 1_734_066_000_000_000_000;
        assert!(!expired(&closed, end - 1));
        assert!(expired(&closed, end));
        assert!(lines
            .resolved(100, &closed, &mut id)
            .unwrap()
            .unwrap()
            .is_empty());
        let filled = lines
            .update(Some(&allocation), &spec, false, &mut id)
            .unwrap();
        assert!(
            matches!(filled.as_slice(), [Request::ReqMktData{contract,..}] if contract.con_id==Some(769643997))
        );
        assert!(lines
            .update(Some(&allocation), &spec, true, &mut id)
            .unwrap()
            .is_empty());
    }

    #[test]
    fn live_refusal_releases_only_the_rejected_request() {
        let mut spec = session();
        spec.max_top_subs = 1;
        let mut lines = Lines::default();
        let mut id = 410;
        let declare = |conid, exchange: &str, symbol: &str| ContractSpec {
            con_id: Some(conid),
            exchange: Some(exchange.into()),
            local_symbol: Some(symbol.into()),
            ..ContractSpec::default()
        };
        let call = declare(942315271, "SMART", "XSP   261214C00470000");
        let event = declare(947916320, "CME", "ECNFPJ7 C-300000");
        lines
            .discovered(call.clone(), true, false, &spec, &mut id)
            .unwrap();
        lines
            .discovered(event.clone(), true, false, &spec, &mut id)
            .unwrap();
        let reply = |req, code| codec::ibkr::TwsMessage::ErrorMessage {
            id: Some(req),
            error_code: Some(code),
            error_time: None,
            error_msg: None,
        };
        // Recorded on the same connection. A partial response can arrive
        // on either side of another request's terminal refusal.
        let mut pending = VecDeque::new();
        lines.observe(&reply(410, 10090), &mut pending);
        assert!(lines
            .update(None, &spec, false, &mut id)
            .unwrap()
            .is_empty());
        lines.observe(&reply(410, 354), &mut pending);
        id = 419;
        let refill = lines.update(None, &spec, false, &mut id).unwrap();
        assert!(matches!(refill.as_slice(), [Request::ReqMktData {
            req_id: 419, contract, ..
        }] if contract.con_id == event.con_id));
        lines.observe(&reply(419, 10090), &mut pending);
        lines.observe(&reply(410, 354), &mut pending);
        assert!(lines
            .update(None, &spec, false, &mut id)
            .unwrap()
            .is_empty());
        let next = lines.update(None, &spec, true, &mut id).unwrap();
        assert!(matches!(next.as_slice(), [
            Request::CancelMktData { req_id: 419 },
            Request::ReqMktData { contract, .. }
        ] if contract.con_id == call.con_id));
        pending.extend(next);
        lines.observe(&reply(419, 10090), &mut pending);
        assert_eq!(pending.len(), 2);
        lines.observe(&reply(419, 354), &mut pending);
        assert!(matches!(
            pending.as_slices(),
            ([Request::ReqMktData { .. }], [])
        ));
    }

    #[test]
    fn spare_lines_cycle_while_pins_keep_their_request_ids() {
        let mut spec = session();
        spec.max_top_subs = 2;
        spec.max_depth_subs = 1;
        let key = |conid| Contract {
            conid,
            exchange: "FORECASTX".into(),
        };
        let a = key(757582345);
        let b = key(769643997);
        let c = key(751047542);
        let demand = Demand {
            top: vec![a.clone()],
            depth: vec![a.clone()],
            generic_ticks: vec![375],
        };
        let allocation = Allocation(Arc::new(Mutex::new(Arc::new(demand.clone()))));
        let mut lines = Lines::default();
        let mut id = 100;
        let details = |k: &Contract| ContractSpec {
            con_id: Some(k.conid),
            exchange: Some(k.exchange.clone()),
            local_symbol: Some(k.conid.to_string()),
            ..ContractSpec::default()
        };
        lines
            .update(Some(&allocation), &spec, false, &mut id)
            .unwrap();
        lines.resolved(100, &details(&a), &mut id).unwrap().unwrap();
        let pinned = lines.active.clone();
        for k in [&a, &b, &c, &b] {
            lines
                .discovered(details(k), true, true, &spec, &mut id)
                .unwrap();
        }
        assert_eq!(lines.demand.top, [a.clone(), b.clone()]);
        for next in [&c, &b, &c] {
            let changes = lines
                .update(Some(&allocation), &spec, true, &mut id)
                .unwrap();
            assert!(matches!(changes.as_slice(), [
                Request::CancelMktData {..},
                Request::ReqMktData {contract, generic_tick_list, ..}
            ] if contract.con_id == Some(next.conid) && generic_tick_list == "375"));
            assert!(pinned
                .iter()
                .all(|(key, req)| lines.active.get(key) == Some(req)));
        }
        let mut full = demand.clone();
        full.top.push(b.clone());
        *allocation.0.lock().unwrap() = Arc::new(full);
        lines
            .update(Some(&allocation), &spec, false, &mut id)
            .unwrap();
        assert!(lines
            .update(Some(&allocation), &spec, true, &mut id)
            .unwrap()
            .is_empty());
        *allocation.0.lock().unwrap() = Arc::new(demand);
        lines
            .update(Some(&allocation), &spec, false, &mut id)
            .unwrap();
        assert_eq!(lines.demand.top, [a, c]);
    }

    #[test]
    fn reallocation_cancels_first_and_never_revives_late_replies() {
        let a = Contract {
            conid: 757582345,
            exchange: "FORECASTX".into(),
        };
        let b = Contract {
            conid: 769643997,
            exchange: "FORECASTX".into(),
        };
        let allocation = Allocation(Arc::new(Mutex::new(Arc::new(Demand {
            top: vec![a.clone(), b.clone()],
            depth: vec![a.clone()],
            generic_ticks: Vec::new(),
        }))));
        let spec = session();
        let mut lines = Lines::default();
        let mut id = 100;
        assert_eq!(
            lines
                .update(Some(&allocation), &spec, false, &mut id)
                .unwrap()
                .len(),
            2
        );
        let details = |c: &Contract, s: &str| ContractSpec {
            con_id: Some(c.conid),
            exchange: Some(c.exchange.clone()),
            local_symbol: Some(s.into()),
            ..ContractSpec::default()
        };
        let add = lines
            .resolved(100, &details(&a, "NHS_1226_790000_YES"), &mut id)
            .unwrap()
            .unwrap();
        assert!(matches!(
            add.as_slice(),
            [
                Request::ReqMktDepth { req_id: 102, .. },
                Request::ReqMktData { req_id: 103, .. }
            ]
        ));
        let mut replacement = lines.demand.clone();
        replacement.generic_ticks = vec![375];
        *allocation.0.lock().unwrap() = Arc::new(replacement);
        let changed = lines
            .update(Some(&allocation), &spec, false, &mut id)
            .unwrap();
        assert!(
            matches!(changed.as_slice(),[Request::CancelMktData{req_id:103},Request::ReqMktData{req_id:104,generic_tick_list,..}] if generic_tick_list=="375")
        );
        assert!(lines
            .update(Some(&allocation), &spec, false, &mut id)
            .unwrap()
            .is_empty());
        assert!(
            Demand::parse(br#"{"top":[],"depth":[],"generic_ticks":[375,375]}"#, 0, 0).is_err()
        );
        *allocation.0.lock().unwrap() = Arc::new(Demand::default());
        let cancel = lines
            .update(Some(&allocation), &spec, false, &mut id)
            .unwrap();
        assert!(matches!(
            cancel.as_slice(),
            [
                Request::CancelMktData { req_id: 104 },
                Request::CancelMktDepth { req_id: 102, .. }
            ]
        ));
        assert!(lines
            .resolved(101, &details(&b, "NHS_1226_990000_YES"), &mut id)
            .unwrap()
            .unwrap()
            .is_empty());
        assert!(lines.active.is_empty());
        assert!(Demand::parse(
            br#"{"top":[],"depth":[{"conid":757582345,"exchange":"FORECASTX"}]}"#,
            0,
            0
        )
        .is_err());
    }
}
