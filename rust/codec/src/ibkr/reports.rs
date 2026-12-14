//! Native report lineage, separate from cash-flow coverage. TWS sends
//! tagged values in different packets, sometimes repeats each tag and the
//! final marker, and sends unsolicited changes after initial delivery.
//! A PositionEnd has no id: two outstanding enumerations cannot be paired.
use super::{
    asset, is_ibkr_unset_sentinel, listing_agreement, parse_q_str, OpenOrderMsg, Request,
    TwsMessage, ORIGIN,
};
use exact::num::Q;
use std::collections::{BTreeMap, BTreeSet};
use view::{
    scoped_key,
    state::keeper::{Delivery, Executions, Positions, Preview, Record, Report, Summary, Window},
    Key, Stamp,
};

#[derive(Default)]
pub(crate) struct Session {
    at: Option<((u64, u64), u64, Stamp)>,
    streams: BTreeMap<u64, Stream>,
    deliveries: Vec<Delivery>,
    retired: Option<u64>,
}
struct Stream {
    began: u64,
    run_id: u64,
    roster: Record,
    accounts: BTreeSet<String>,
    suspended: bool,
    cash: BTreeMap<i32, SummaryRequest>,
    subscriptions: BTreeSet<i32>,
    positions: Option<Inventory>,
    ambiguous_positions: bool,
    previews: BTreeMap<i32, (Record, Request)>,
    executions: BTreeMap<i32, ExecutionRequest>,
    execution_ids: BTreeSet<i32>,
    summary_ids: BTreeSet<i32>,
    preview_ids: BTreeSet<i32>,
}
struct ExecutionRequest {
    start: Record,
    days: i32,
    rows: BTreeMap<String, Vec<Record>>,
}
struct Inventory {
    start: Record,
    rows: BTreeMap<String, BTreeMap<Key, Record>>,
}
#[derive(Default)]
struct Field {
    value: Option<String>,
    receipts: Vec<Record>,
}
struct SummaryRequest {
    start: Record,
    tags: BTreeSet<String>,
    rows: BTreeMap<(String, String), BTreeMap<String, Field>>,
}
fn record(seq: u64, stamp: Stamp, bytes: &[u8]) -> Record {
    Record {
        seq,
        stamp,
        digest: view::source::sha256_digest(bytes),
    }
}
fn follows(a: &Record, b: &Record) -> bool {
    a.seq < b.seq && a.stamp.monotonic_ns <= b.stamp.monotonic_ns
}
fn amount(raw: &str) -> Option<Q> {
    if raw.is_empty() || is_ibkr_unset_sentinel(raw) {
        return None;
    }
    let Ok(v) = parse_q_str(ORIGIN, "tws/v228", "preview", raw) else {
        return None;
    };
    Some(v)
}
fn deliver(account: String, report: Report) -> Delivery {
    Delivery {
        origin: ORIGIN.into(),
        account,
        report,
    }
}
impl Stream {
    fn window(
        &self,
        stream: u64,
        request: &Record,
        id: Option<i32>,
        end: &Record,
    ) -> Option<Window> {
        if self.began >= self.roster.seq
            || !follows(&self.roster, request)
            || !follows(request, end)
        {
            return None;
        }
        Some(Window {
            run_id: self.run_id,
            began: self.began,
            stream,
            roster: self.roster.clone(),
            request: request.clone(),
            id,
            end: end.clone(),
        })
    }
    fn balances(&mut self, stream: u64, id: i32, end: Record, out: &mut Vec<Delivery>) {
        let Some(batch) = self.cash.remove(&id) else {
            return;
        };
        let Some(window) = self.window(stream, &batch.start, Some(id), &end) else {
            return;
        };
        for ((account, ccy), fields) in batch.rows {
            if !fields.keys().eq(batch.tags.iter())
                || fields
                    .values()
                    .flat_map(|f| &f.receipts)
                    .any(|r| !follows(&batch.start, r) || !follows(r, &end))
            {
                continue;
            }
            let last = |tag: &str| fields.get(tag)?.receipts.last().cloned();
            let (Some(total), Some(available)) = (last("TotalCashValue"), last("AvailableFunds"))
            else {
                continue;
            };
            let summary = Summary {
                window: window.clone(),
                total,
                available,
                net_liquidation: last("NetLiquidation"),
                fields: fields.into_iter().map(|(k, v)| (k, v.receipts)).collect(),
            };
            self.subscriptions.insert(id);
            out.push(deliver(
                account,
                Report::Summary {
                    asset: scoped_key(asset(&ccy).id()),
                    summary: Box::new(summary),
                },
            ));
        }
    }
    fn inventory(&mut self, stream: u64, end: Record, out: &mut Vec<Delivery>) {
        let Some(batch) = self.positions.take() else {
            return;
        };
        let Some(window) = self.window(stream, &batch.start, None, &end) else {
            return;
        };
        if batch
            .rows
            .values()
            .flat_map(|r| r.values())
            .any(|r| !follows(&batch.start, r) || !follows(r, &end))
        {
            return;
        }
        // Only the identified managed population was queried. An omitted
        // account on this complete enumeration has affirmatively no rows.
        for (account, rows) in batch.rows {
            out.push(deliver(
                account,
                Report::Positions(Positions {
                    window: window.clone(),
                    rows,
                }),
            ));
        }
    }
    fn preview(&mut self, stream: u64, oo: &OpenOrderMsg, end: Record) -> Option<Delivery> {
        let o = &oo.order;
        let id = oo.order_id?;
        let (start, req) = self.previews.remove(&id)?;
        let window = self.window(stream, &start, Some(id), &end)?;
        let Request::PlaceOrder {
            contract,
            account,
            action,
            order_type,
            total_quantity_decimal,
            limit_price_decimal: Some(limit),
            tif,
            order_ref,
            what_if: true,
            ..
        } = req
        else {
            return None;
        };
        let response = o.account.as_ref().filter(|a| self.accounts.contains(*a))?;
        let address = contract.con_id.filter(|c| *c > 0)?;
        let exchange = contract.exchange.filter(|x| !x.is_empty())?;
        let currency = contract.currency.filter(|x| !x.is_empty())?;
        let quantity = amount(&total_quantity_decimal)?;
        let limit = amount(&limit)?;
        if !o.what_if
            || oo.is_completed
            || o.order_id.is_some_and(|i| i != id)
            || !quantity.is_positive()
            || !limit.is_positive()
            || account.as_ref().is_some_and(|a| a != response)
            || (account.is_none() && self.accounts.len() != 1)
            || oo.contract.con_id != Some(address)
            || oo.contract.exchange.as_ref() != Some(&exchange)
            || oo.contract.currency.as_ref() != Some(&currency)
            || !contract.combo_legs.is_empty()
            || !oo.contract.combo_legs.is_empty()
            || o.action.as_deref() != Some(action.as_str())
            || order_type != "LMT"
            || o.order_type.as_ref() != Some(&order_type)
            || o.tif.as_ref() != Some(&tif)
            || o.order_ref != order_ref
            || amount(o.total_quantity.as_deref()?)? != quantity
            || amount(o.limit_price.as_deref()?)? != limit
        {
            return None;
        }
        let state = &oo.order_state;
        let preview = Preview {
            window,
            listing: scoped_key(listing_agreement(&oo.contract.listing_code()?).id()),
            contract: address,
            exchange,
            asset: scoped_key(asset(&currency).id()),
            side: action.to_side(),
            quantity,
            limit,
            tif,
            initial: state.init_margin_change.as_deref().and_then(amount),
            maintenance: state.maint_margin_change.as_deref().and_then(amount),
            equity_with_loan: state.equity_with_loan_change.as_deref().and_then(amount),
            fee: state.commission_and_fees.as_deref().and_then(amount),
            fee_currency: state
                .commission_currency
                .as_deref()
                .filter(|c| !c.is_empty())
                .map(|c| scoped_key(asset(c).id())),
        };
        Some(deliver(
            response.clone(),
            Report::Preview(Box::new(preview)),
        ))
    }
}

impl Session {
    pub(crate) fn at(&mut self, run: Option<(u64, u64)>, seq: u64, stamp: Stamp) {
        self.retired = None;
        self.at = run.map(|r| (r, seq, stamp));
        self.deliveries.clear();
    }
    pub(crate) fn take(&mut self) -> (Option<u64>, Vec<Delivery>) {
        self.at = None;
        (self.retired.take(), std::mem::take(&mut self.deliveries))
    }
    pub(super) fn close(&mut self, stream: u64) {
        self.streams.remove(&stream);
    }
    pub(super) fn interrupt(&mut self, stream: u64) {
        self.retired = Some(stream);
        if let Some(s) = self.streams.get_mut(&stream) {
            // An interruption may precede another roster on the same socket.
            // Retire eligibility, never the set of already issued request IDs.
            s.accounts.clear();
            s.cash.clear();
            s.subscriptions.clear();
            s.previews.clear();
            s.executions.clear();
            s.ambiguous_positions |= s.positions.take().is_some();
        }
        self.deliveries.clear();
    }
    pub(super) fn request(&mut self, stream: u64, req: &Request, bytes: &[u8]) {
        let Some(((began, run), seq, stamp)) = self.at else {
            return;
        };
        let Some(s) = self
            .streams
            .get_mut(&stream)
            .filter(|s| s.began == began && s.run_id == run)
        else {
            return;
        };
        let receipt = || record(seq, stamp, bytes);
        // Consume IDs during an outage, but only open requests while connected.
        if let Request::ReqAccountSummary {
            req_id,
            group,
            tags,
        } = req
        {
            let mut fields = BTreeSet::new();
            if !s.summary_ids.insert(*req_id)
                || s.suspended
                || *req_id < 0
                || group != "All"
                || !tags
                    .split(',')
                    .all(|k| !k.trim().is_empty() && fields.insert(k.trim().to_owned()))
            {
                s.cash.remove(req_id);
                s.subscriptions.remove(req_id);
                return;
            }
            s.cash.insert(
                *req_id,
                SummaryRequest {
                    start: receipt(),
                    tags: fields,
                    rows: BTreeMap::new(),
                },
            );
        }
        if let Request::CancelAccountSummary { req_id } = req {
            s.cash.remove(req_id);
            s.subscriptions.remove(req_id);
        }
        if let Request::ReqExecutions {
            req_id,
            acct_code: None,
            symbol: None,
            sec_type: None,
            exchange: None,
            last_n_days: Some(days),
        } = req
        {
            if s.execution_ids.insert(*req_id)
                && !s.suspended
                && *req_id >= 0
                && (1..=7).contains(days)
            {
                s.executions.insert(
                    *req_id,
                    ExecutionRequest {
                        start: receipt(),
                        days: *days,
                        rows: s
                            .accounts
                            .iter()
                            .cloned()
                            .map(|a| (a, Vec::new()))
                            .collect(),
                    },
                );
            } else {
                s.executions.remove(req_id);
            }
        } else if let Request::ReqExecutions { req_id, .. } = req {
            s.execution_ids.insert(*req_id);
            s.executions.remove(req_id);
        }
        if matches!(req, Request::ReqPositions) && !s.suspended {
            if s.positions.is_some() {
                s.ambiguous_positions = true;
                s.positions = None;
            }
            if !s.ambiguous_positions {
                s.positions = Some(Inventory {
                    start: receipt(),
                    rows: s
                        .accounts
                        .iter()
                        .cloned()
                        .map(|a| (a, BTreeMap::new()))
                        .collect(),
                });
            }
        }
        if matches!(req, Request::CancelPositions) {
            s.ambiguous_positions |= s.positions.take().is_some();
        }
        if let Request::PlaceOrder {
            order_id, what_if, ..
        } = req
        {
            if s.preview_ids.insert(*order_id) && !s.suspended && *what_if {
                s.previews.insert(*order_id, (receipt(), req.clone()));
            } else {
                s.previews.remove(order_id);
            }
        }
    }
    pub(super) fn receive(&mut self, stream: u64, msg: &TwsMessage, bytes: &[u8]) {
        let Some(((began, run_id), seq, stamp)) = self.at else {
            return;
        };
        let receipt = || record(seq, stamp, bytes);
        if let TwsMessage::ManagedAccounts { accounts } = msg {
            let ids = accounts.iter().cloned().collect::<BTreeSet<_>>();
            self.interrupt(stream);
            if ids.len() == accounts.len() && !ids.is_empty() && !ids.contains("") {
                let previous = self.streams.remove(&stream);
                for account in &ids {
                    self.deliveries.push(deliver(
                        account.clone(),
                        Report::Managed(view::state::keeper::Managed {
                            stream,
                            began,
                            run_id,
                            source: receipt(),
                        }),
                    ));
                }
                // Replacing a roster is not a socket close. Late replies on
                // that socket cannot be credited to a reused request id.
                let (summary_ids, execution_ids, preview_ids, ambiguous_positions) = match previous
                {
                    Some(s) => (
                        s.summary_ids,
                        s.execution_ids,
                        s.preview_ids,
                        s.ambiguous_positions || s.positions.is_some(),
                    ),
                    None => (BTreeSet::new(), BTreeSet::new(), BTreeSet::new(), false),
                };
                self.streams.insert(
                    stream,
                    Stream {
                        began,
                        run_id,
                        roster: receipt(),
                        accounts: ids,
                        suspended: false,
                        cash: BTreeMap::new(),
                        subscriptions: BTreeSet::new(),
                        positions: None,
                        ambiguous_positions,
                        previews: BTreeMap::new(),
                        execution_ids,
                        executions: BTreeMap::new(),
                        summary_ids,
                        preview_ids,
                    },
                );
            }
            return;
        }
        let Some(s) = self
            .streams
            .get_mut(&stream)
            .filter(|s| s.began == began && s.run_id == run_id)
        else {
            return;
        };
        if let TwsMessage::ErrorMessage { id, error_code, .. } = msg {
            if matches!(error_code, Some(1101 | 1300)) {
                self.interrupt(stream);
                return;
            }
            if matches!(error_code, Some(1100 | 2110 | 1102)) {
                // TWS keeps its client socket across upstream outages. Only
                // data-maintained restoration can reassert the original
                // roster. Each report must be requested again afterwards.
                self.retired = Some(stream);
                s.suspended = *error_code != Some(1102);
                s.cash.clear();
                s.subscriptions.clear();
                s.executions.clear();
                s.previews.clear();
                s.ambiguous_positions |= s.positions.take().is_some();
                if !s.suspended {
                    for account in &s.accounts {
                        self.deliveries.push(deliver(
                            account.clone(),
                            Report::Managed(view::state::keeper::Managed {
                                stream,
                                began,
                                run_id,
                                source: s.roster.clone(),
                            }),
                        ));
                    }
                }
                return;
            }
            if let Some(id) = id {
                s.cash.remove(id);
                s.subscriptions.remove(id);
                s.previews.remove(id);
                s.executions.remove(id);
            }
            if !matches!(error_code, Some(2104 | 2106 | 2107 | 2108 | 2158)) {
                s.ambiguous_positions |= s.positions.take().is_some();
            }
        }
        if let TwsMessage::AccountSummary {
            req_id,
            account,
            tag,
            value,
            currency,
        } = msg
        {
            let Some(batch) = s.cash.get_mut(req_id) else {
                if let (Some(acct), Some(ccy)) = (account, currency) {
                    if s.subscriptions.contains(req_id) && s.accounts.contains(acct) {
                        self.deliveries.push(deliver(
                            acct.clone(),
                            Report::SummaryUpdate {
                                asset: scoped_key(asset(ccy).id()),
                                stream,
                                id: *req_id,
                                row: receipt(),
                            },
                        ));
                    }
                }
                return;
            };
            let (Some(acct), Some(name), Some(v), Some(ccy)) = (account, tag, value, currency)
            else {
                s.cash.remove(req_id);
                return;
            };
            if !s.accounts.contains(acct)
                || ccy.is_empty()
                || !batch.tags.contains(name)
                || v.is_empty()
            {
                s.cash.remove(req_id);
                return;
            }
            let field = batch
                .rows
                .entry((acct.clone(), ccy.clone()))
                .or_default()
                .entry(name.clone())
                .or_default();
            if field.value.as_ref().is_some_and(|original| original != v) {
                s.cash.remove(req_id);
                return;
            }
            field.value = Some(v.clone());
            field.receipts.push(receipt());
        }
        if let TwsMessage::AccountSummaryEnd { req_id } = msg {
            s.balances(stream, *req_id, receipt(), &mut self.deliveries);
        }
        if let TwsMessage::ExecutionDetails(e) = msg {
            if let Some(req_id) = e.req_id {
                if let Some(batch) = s.executions.get_mut(&req_id) {
                    if let Some(row) = e.account.as_ref().and_then(|a| batch.rows.get_mut(a)) {
                        row.push(receipt());
                    } else {
                        s.executions.remove(&req_id);
                    }
                }
            }
        }
        if let TwsMessage::ExecutionDetailsEnd { req_id } = msg {
            if let Some(batch) = s.executions.remove(req_id) {
                let end = receipt();
                if let Some(window) = s.window(stream, &batch.start, Some(*req_id), &end) {
                    for (account, rows) in batch.rows {
                        if rows
                            .iter()
                            .all(|r| follows(&batch.start, r) && follows(r, &end))
                        {
                            self.deliveries.push(deliver(
                                account,
                                Report::Executions(Executions {
                                    window: window.clone(),
                                    days: batch.days,
                                    rows,
                                }),
                            ));
                        }
                    }
                }
            }
        }
        if let TwsMessage::Position {
            account,
            contract,
            position,
            ..
        } = msg
        {
            let Some(batch) = s.positions.as_mut() else {
                return;
            };
            let (Some(acct), Some(code), Some(_)) = (
                account,
                contract.listing_code(),
                position.as_deref().and_then(amount),
            ) else {
                s.ambiguous_positions = true;
                s.positions = None;
                return;
            };
            if !s.accounts.contains(acct)
                || batch
                    .rows
                    .entry(acct.clone())
                    .or_default()
                    .insert(scoped_key(listing_agreement(&code).id()), receipt())
                    .is_some()
            {
                s.ambiguous_positions = true;
                s.positions = None;
            }
        }
        if matches!(msg, TwsMessage::PositionEnd) {
            s.inventory(stream, receipt(), &mut self.deliveries);
        }
        if let TwsMessage::OpenOrder(oo) = msg {
            if let Some(delivery) = s.preview(stream, oo, receipt()) {
                self.deliveries.push(delivery);
            }
        }
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
view::encoded_record!(Session { at, streams, deliveries, retired });
view::encoded_record!(Stream { began, run_id, roster, accounts, suspended, cash, subscriptions, positions, ambiguous_positions, previews, executions, execution_ids, summary_ids, preview_ids });
view::encoded_record!(ExecutionRequest { start, days, rows });
view::encoded_record!(Inventory { start, rows });
view::encoded_record!(Field { value, receipts });
view::encoded_record!(SummaryRequest { start, tags, rows });
