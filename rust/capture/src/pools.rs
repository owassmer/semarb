//! Each pool's state, told the moment it changes (liesma #2488 (4)): whether it funds the next
//! order, the conservation law's verdict, and the first step of the law that does not hold, with
//! the figures it compared ([`View::pool_cause`]): the posting and the term it misses, or the
//! total the postings do not explain, with the figure they give, the venue's, and the difference.
//!
//! One JSON line per change, which the applier writes to standard error as `capture: pool
//! {...}` after the step that changed it. A step can change only the pools of the accounts it
//! names, except a word, a governing source or term, maintenance, a clock reading or a
//! settlement, which can change any; market data changes none. Nothing is told while the fold
//! reads the tape from before this run; at its first live receipt every pool's state is told
//! once, and from then on each change.
use std::collections::{BTreeMap, BTreeSet};

use codec::order_wire::format_ratio;
use exact::certificate::Verdict;
use exact::funding::Funded;
use exact::num::Q;
use serde_json::{json, Value};
use view::names::{funding_invalid, reject_reason, witness_kind};
use view::{AccountKey, AccountLedger, Event, Op, PoolCause, Transition, View};

/// What was last told of each pool: the state, without the figures that move with every
/// posting.
#[derive(Default)]
pub struct PoolWatch {
    told: BTreeMap<AccountKey, Value>,
    live: bool,
}

/// The pools a step can have changed.
enum Touched {
    Accounts(BTreeSet<(String, String)>),
    Every,
}

impl PoolWatch {
    /// After the fold applied `transition`: what to tell of each pool the step may have changed
    /// whose state did change.
    pub fn after(&mut self, view: &View, transition: &Transition, live: bool) -> Vec<Value> {
        let mut told = Vec::new();
        if !live {
            return told;
        }
        let touched = if self.live {
            touched(transition)
        } else {
            self.live = true;
            Touched::Every
        };
        if matches!(&touched, Touched::Accounts(accounts) if accounts.is_empty()) {
            return told;
        }
        for (key, ledger) in view.accounts() {
            if let Touched::Accounts(accounts) = &touched {
                if !accounts.contains(&(ledger.origin.clone(), ledger.account.clone())) {
                    continue;
                }
            }
            let (state, figures) = state(view, ledger);
            if self.told.get(key) == Some(&state) {
                continue;
            }
            let was = self.told.insert(key.clone(), state.clone());
            told.push(json!({
                "cut": transition.cut,
                "origin": ledger.origin,
                "account_sha256_prefix": account_digest(&ledger.account),
                "asset": String::from_utf8_lossy(ledger.asset.id().code()),
                "was": was,
                "now": state,
                "figures": figures,
            }));
        }
        told
    }
}

/// A pool's state (what a change is told on) and its figures (told with it): whether it funds,
/// the law's verdict, and where the law stops; and what it funds, or by how much it is short.
fn state(view: &View, ledger: &AccountLedger) -> (Value, Value) {
    let (origin, account, asset) = (ledger.origin.as_str(), ledger.account.as_str(), &ledger.asset);
    let conservation = match view.check_pool_conservation(origin, account, asset) {
        Verdict::Established { .. } => json!("established"),
        Verdict::Rejected { reason } => json!({ "rejected": reject_reason(reason) }),
        Verdict::Refuted {
            kind, violation, ..
        } => json!({ "refuted": witness_kind(kind), "violation": format_ratio(&violation) }),
    };
    let (funding, figure) = match view.check_funded(origin, account, asset, &Q::zero()) {
        Funded::Admits { left } => (json!("funds"), json!({ "funds": format_ratio(&left) })),
        Funded::Short { by } => (json!("short"), json!({ "short_by": format_ratio(&by) })),
        Funded::Invalid { reason } => (json!({ "invalid": funding_invalid(reason) }), Value::Null),
    };
    let fundable = funding == json!("funds");
    let (cause, detail) = match view.pool_cause(origin, account, asset) {
        Some(cause) => step(ledger, &cause),
        None => (Value::Null, Value::Null),
    };
    (
        json!({
            "fundable": fundable,
            "conservation": conservation,
            "funding": funding,
            "cause": cause,
        }),
        json!({ "funding": figure, "cause": detail }),
    )
}

/// Where the law stops, and the figures it compared there.
fn step(ledger: &AccountLedger, cause: &PoolCause) -> (Value, Value) {
    match cause {
        PoolCause::NoStatement => (json!("no_statement"), Value::Null),
        PoolCause::PhysicalDelivery(reason) => {
            (json!({ "physical_delivery": reason }), Value::Null)
        }
        PoolCause::Conflict => (json!("conflict"), Value::Null),
        PoolCause::NoCustody => (json!("no_custody"), Value::Null),
        PoolCause::NoOpening {
            statements,
            unplaced,
        } => (
            json!({ "no_opening": { "unplaced": unplaced } }),
            json!({ "statements_since_custody": statements }),
        ),
        PoolCause::OpeningSourceMissing { opening } => {
            (json!({ "opening_source_missing": opening }), Value::Null)
        }
        PoolCause::Unexplained(unexplained) => (
            json!({ "unexplained_total": unexplained.cut }),
            json!({
                "opening": unexplained.opening,
                "previous": format_ratio(&unexplained.previous),
                "postings": unexplained
                    .postings
                    .iter()
                    .map(|(id, amount)| json!({ "id": id, "amount": format_ratio(amount) }))
                    .collect::<Vec<_>>(),
                "expected": format_ratio(&unexplained.expected),
                "stated": format_ratio(&unexplained.stated),
                "difference": format_ratio(&unexplained.difference),
            }),
        ),
        PoolCause::DuplicateApplication => (json!("duplicate_application"), Value::Null),
        PoolCause::Posting { id, amount } => (
            json!({ "posting": id }),
            json!({
                "amount": format_ratio(amount),
                "kind": ledger.postings.get(id).map(|posting| posting.kind.as_str()),
                "fee_inputs": ledger.order_fee_inputs.contains_key(id),
                "term_inputs": ledger.posting_inputs.get(id).map(|inputs| inputs.kind.as_str()),
                "term_applied": ledger.posting_terms.contains_key(id),
            }),
        ),
        PoolCause::SettlementUnapplied => (json!("settlement_unapplied"), Value::Null),
        PoolCause::Positions => (json!("positions"), Value::Null),
    }
}

/// The account id is private; a digest prefix tells two accounts apart.
fn account_digest(account: &str) -> String {
    tape::blob::sha256_bytes(account.as_bytes())
        .iter()
        .take(4)
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

/// The pools `transition` can have changed.
fn touched(transition: &Transition) -> Touched {
    let mut accounts = BTreeSet::new();
    for op in &transition.ops {
        let named = match op {
            Op::Apply { event, .. } => match event_scope(event) {
                Some(Some(account)) => account,
                Some(None) => return Touched::Every,
                None => continue,
            },
            Op::DesignateAccount { origin, account } => (origin, account),
            Op::OrderEntered { key, .. }
            | Op::LiquidityReservation { key, .. }
            | Op::BindEntry { key, .. } => (&key.0, &key.1),
            Op::KeeperDelivery(delivery) => (&delivery.origin, &delivery.account),
            Op::HistoryRevision { stream, .. } => (&stream.0, &stream.1),
            Op::RetireKeeperStream { .. } => return Touched::Every,
            Op::Advance
            | Op::RetireSubscription { .. }
            | Op::RetireStreamBooks { .. }
            | Op::RetireSessionBooks
            | Op::Observation(..)
            | Op::DecisionReceipt { .. } => continue,
        };
        accounts.insert((named.0.clone(), named.1.clone()));
    }
    Touched::Accounts(accounts)
}

/// The account an event concerns (`Some(Some(..))`), every pool (`Some(None)`: the word, a
/// governing source or term, maintenance, a clock reading, a settlement), or none (market data).
fn event_scope(event: &Event) -> Option<Option<(&String, &String)>> {
    match event {
        Event::AccountTerms {
            origin, account, ..
        }
        | Event::AccountLifecycle {
            origin, account, ..
        }
        | Event::BalanceAttested {
            origin, account, ..
        }
        | Event::PositionAttested {
            origin, account, ..
        }
        | Event::CashPosting {
            origin, account, ..
        }
        | Event::AccountEvidence {
            origin, account, ..
        }
        | Event::PositionEvidence {
            origin, account, ..
        }
        | Event::Fill {
            origin, account, ..
        }
        | Event::OrderState {
            origin, account, ..
        }
        | Event::AccountSourceServed {
            origin, account, ..
        }
        | Event::OrderSubmitted {
            origin, account, ..
        }
        | Event::OrderDispatched {
            origin, account, ..
        } => Some(Some((origin, account))),
        Event::VenueTermDeclared(_)
        | Event::SourceServed { .. }
        | Event::SourceUnavailable { .. }
        | Event::Maintenance { .. }
        | Event::WordStated { .. }
        | Event::ClockReading { .. }
        | Event::Determination { .. }
        | Event::SettlementFinalized { .. } => Some(None),
        Event::ListingDeclared { .. }
        | Event::AgreementTerms { .. }
        | Event::BookSnapshot { .. }
        | Event::BookUpdates { .. }
        | Event::TradePrint { .. }
        | Event::RfqSignal { .. }
        | Event::StreamTick { .. }
        | Event::OfficialRelease { .. }
        | Event::LifecycleSignal { .. }
        | Event::ForecastIssued { .. } => None,
    }
}
