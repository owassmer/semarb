//! Observations of a single joint intervention. Receipt order, exchange time,
//! final execution counts, and proof that capital is usable are different data.
use super::{ExecutionJournal, Instruction, Native, ReceiptTime};
use exact::cumulative::Cumulative;
use serde::Serialize;
use view::{DispatchOutcome, ReserveKey};

/// Reasons the exposure remains right-censored at this prefix. Never transform
/// a last observation into a zero duration or an absence of eventual fills.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Boundary {
    WireUncertain,
    AwaitingOrder,
    Working,
    CancelPending,
    FinalCount,
    Postings,
    Position,
    SpendableCash,
    LossReserve,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum Recovery {
    NotSubmitted,
    NoExposure {
        receipt: ReceiptTime,
    },
    Reconciled {
        closure: ReceiptTime,
        available: ReceiptTime,
        inventory: ReceiptTime,
    },
    Censored {
        through: u64,
        boundary: Boundary,
    },
}

/// This describes the receipt race only. A late execution report can represent
/// a pre-cancel fill; no claim about exchange priority follows from this order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum FillReceipt {
    BeforeCancelRequest,
    WhileCancelPending,
    AfterConfirmation,
    WithoutCancelRequest,
}

pub(super) fn race(
    at: u64,
    requests: &[ReceiptTime],
    confirmations: &[ReceiptTime],
) -> FillReceipt {
    if confirmations.iter().any(|t| t.seq < at) {
        return FillReceipt::AfterConfirmation;
    }
    if requests.iter().any(|t| t.seq < at) {
        return FillReceipt::WhileCancelPending;
    }
    if requests.is_empty() {
        FillReceipt::WithoutCancelRequest
    } else {
        FillReceipt::BeforeCancelRequest
    }
}

impl ExecutionJournal {
    /// Cash and inventory proofs are private coordinates. A settlement or an
    /// acknowledgement cannot certify a funding clock. Even a later balance
    /// has to be covered by its own history, not an older equal statement.
    pub(super) fn recovery(&self, key: &ReserveKey, i: &Instruction) -> Recovery {
        let view = self.desk.view();
        let Some(submit) = i.submit else {
            return Recovery::NotSubmitted;
        };
        let censored = |boundary| Recovery::Censored {
            through: view.cut_u64(),
            boundary,
        };
        let risk = i.dispatch.iter().any(|(_, d)| {
            matches!(
                d,
                DispatchOutcome::Accepted | DispatchOutcome::WireUncertain
            )
        });
        let Some(native) = &i.order else {
            if !risk && !view.open_reserves().contains_key(key) {
                if let Some((at, _)) = i.dispatch.iter().find(|(t, d)| {
                    t.seq > submit.seq
                        && matches!(
                            d,
                            DispatchOutcome::VenueRejected | DispatchOutcome::PreSendRefused
                        )
                }) {
                    return Recovery::NoExposure { receipt: *at };
                }
            }
            return censored(
                if i.dispatch
                    .iter()
                    .any(|(_, d)| matches!(d, DispatchOutcome::WireUncertain))
                {
                    Boundary::WireUncertain
                } else {
                    Boundary::AwaitingOrder
                },
            );
        };
        let (pool, id): &Native = native;
        let Some(ledger) = view.accounts().get(pool) else {
            return censored(Boundary::AwaitingOrder);
        };
        let Some(order) = ledger.orders.get(id) else {
            return censored(Boundary::AwaitingOrder);
        };
        if !order.terminal {
            return censored(if self.index.requests(Some(i)).is_empty() {
                Boundary::Working
            } else {
                Boundary::CancelPending
            });
        }
        let Some(Cumulative::Agrees { .. }) = ledger.check_order_cumulative(id) else {
            return censored(Boundary::FinalCount);
        };
        let Some(r) = view.capital_release(key) else {
            return censored(if view.has_unresolved_fill_exposure(key) {
                Boundary::LossReserve
            } else if view
                .account_positions(&pool.0, &pool.1)
                .is_none_or(|p| p.covered_inventory_cut.is_none())
            {
                Boundary::Position
            } else if view
                .keeper_coverage(&pool.0, &pool.1, &ledger.asset)
                .available
                .is_none()
            {
                Boundary::SpendableCash
            } else {
                Boundary::Postings
            });
        };
        match (
            self.index.stamps.get(&r.at),
            self.index.stamps.get(&r.inventory),
            self.index.stamps.get(&r.available),
        ) {
            (Some(closure), Some(inventory), Some(available)) => Recovery::Reconciled {
                closure: *closure,
                inventory: *inventory,
                available: *available,
            },
            _ => censored(Boundary::SpendableCash),
        }
    }
}
