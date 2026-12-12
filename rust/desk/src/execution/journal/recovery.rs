//! Observations of a single joint intervention. Receipt order, exchange time,
//! final execution counts, and proof that capital is usable are different data.
use super::{ExecutionJournal, Instruction, Native, ReceiptTime};
use exact::certificate::Verdict;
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
        let Some(Cumulative::Agrees { filled, .. }) = ledger.check_order_cumulative(id) else {
            return censored(Boundary::FinalCount);
        };
        let Some((closure, ids, remaining)) = i.closure.last() else {
            return censored(Boundary::Postings);
        };
        if closure.seq < submit.seq
            || !remaining.is_zero()
            || view.open_reserves().contains_key(key)
            || !ledger.conflicts.is_empty()
            || ids.iter().any(|id| !ledger.postings.contains_key(id))
            || (!filled.is_zero() && ids.is_empty())
        {
            return censored(Boundary::Postings);
        }
        let Some(positions) = view.account_positions(&pool.0, &pool.1) else {
            return censored(Boundary::Position);
        };
        let Some(inventory) = positions
            .covered_inventory_cut
            .filter(|&s| Some(s) == positions.inventory_cut && s >= closure.seq && s >= order.cut)
            .and_then(|s| self.index.stamps.get(&s))
        else {
            return censored(Boundary::Position);
        };
        let Some(available) = ledger
            .available_cut
            .filter(|&s| {
                s >= inventory.seq
                    && Some(s) == ledger.attested_cut
                    && ledger.attestation_sources.contains_key(&s)
            })
            .and_then(|s| self.index.stamps.get(&s))
        else {
            return censored(Boundary::SpendableCash);
        };
        if !matches!(
            view.check_account_conservation(&pool.0, &pool.1),
            Verdict::Established { .. }
        ) {
            return censored(Boundary::SpendableCash);
        }
        if view.has_unresolved_fill_exposure(key) {
            return censored(Boundary::LossReserve);
        }
        Recovery::Reconciled {
            closure: *closure,
            inventory: *inventory,
            available: *available,
        }
    }
}
