//! Replacement sets of native contracts, not order instructions. Demand can
//! change without restarting the connection or losing the account stream.
use super::{BrokerageSessionSpec, StopSignal};
use codec::ibkr::{ContractSpec, Request};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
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
}

impl Demand {
    fn parse(bytes: &[u8], top: usize, depth: usize) -> Result<Self, String> {
        let desired: Self = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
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
        spec: &BrokerageSessionSpec,
        stop: StopSignal,
    ) -> Result<Self, String> {
        let (top, depth) = (spec.max_top_subs, spec.max_depth_subs);
        let read = move || {
            Demand::parse(
                &std::fs::read(&path).map_err(|e| e.to_string())?,
                top,
                depth,
            )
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

#[derive(Default)]
pub(super) struct Lines {
    demand: Arc<Demand>,
    details: BTreeMap<Contract, ContractSpec>,
    pending: BTreeMap<i32, Contract>,
    active: BTreeMap<(bool, Contract), i32>,
}

fn next(id: &mut i32) -> Result<i32, String> {
    let old = *id;
    *id = old.checked_add(1).ok_or("broker request id overflow")?;
    Ok(old)
}

impl Lines {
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
        let desired = Arc::make_mut(&mut self.demand);
        let mut changed = false;
        for (want, rows, limit) in [
            (top, &mut desired.top, spec.max_top_subs),
            (depth, &mut desired.depth, spec.max_depth_subs),
        ] {
            if want && rows.len() < limit && !rows.contains(&key) {
                rows.push(key.clone());
                changed = true;
            }
        }
        if !changed {
            return Ok(Vec::new());
        }
        self.details.insert(key, contract);
        self.reconcile(id)
    }

    pub(super) fn update(
        &mut self,
        source: &Allocation,
        id: &mut i32,
    ) -> Result<Vec<Request>, String> {
        let desired = source.0.lock().expect("allocation").clone();
        if Arc::ptr_eq(&desired, &self.demand) {
            return Ok(Vec::new());
        }
        self.demand = desired;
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
        self.details.insert(key, contract.clone());
        self.reconcile(id).map(Some)
    }

    pub(super) fn unresolved(&mut self, req: i32) -> bool {
        self.pending.remove(&req).is_some()
    }

    fn reconcile(&mut self, id: &mut i32) -> Result<Vec<Request>, String> {
        let mut out = Vec::new();
        self.active.retain(|(depth, key), req| {
            if (if *depth {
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
                        generic_tick_list: String::new(),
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
        }))));
        let mut lines = Lines::default();
        let mut id = 100;
        assert_eq!(lines.update(&allocation, &mut id).unwrap().len(), 2);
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
        *allocation.0.lock().unwrap() = Arc::new(Demand::default());
        let cancel = lines.update(&allocation, &mut id).unwrap();
        assert!(matches!(
            cancel.as_slice(),
            [
                Request::CancelMktData { req_id: 103 },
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
