//! The cancellation addresses an original live order. Its own WAL has
//! zero debit. Nothing here releases the original commitment or its depth.
use super::*;
use codec::liquidity::exact_number;
use codec::order_wire::{encode_order_cancellation, OutboundCancel};
use exact::name::Asset;
use serde_json::json;
use view::{OrderRecord, Reserve, ReserveKey};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Predecessor {
    pub decision: DecisionKey,
    pub leg: usize,
    pub reports: Vec<u64>,
    pub cut: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Cancellation {
    pub predecessor: Predecessor,
    pub client_order_id: String,
    pub order_id: String,
    pub wal_seq: u64,
}

pub struct Target<'a> {
    pub command: Cancellation,
    pub reserve: &'a Reserve,
    pub order: &'a OrderRecord,
    pub post_cancel_encumbrance: Q,
}

impl<'a> Target<'a> {
    /// The worker reproduces the decision and leg from the full prefix.
    /// Here we independently check the physical join in both directions,
    /// including aliases between exchange and client ID namespaces.
    pub fn at(view: &'a View, key: &ReserveKey, predecessor: Predecessor) -> Result<Self, String> {
        let (origin, account, client) = key;
        let (wal, original) = view.entry_intent(key).ok_or("missing original WAL")?;
        let reserve = view
            .open_reserves()
            .get(key)
            .ok_or("predecessor no longer reserved")?;
        let cut = predecessor.cut;
        let decision = &predecessor.decision;
        if cut > view.cut_u64()
            || decision.cut > decision.seq
            || decision.seq >= wal
            || wal >= cut
            || predecessor.reports.binary_search(&wal).is_err()
            || predecessor.reports.windows(2).any(|w| w[0] >= w[1])
            || predecessor
                .reports
                .iter()
                .any(|&s| s <= decision.seq || s >= cut)
            || client.is_empty()
            || reserve.client_order_id != *client
            || &reserve.origin != origin
            || &reserve.account != account
            || original.asset != reserve.asset
            || original.listing != reserve.listing
            || original.order_intent != reserve.order_intent
            || original.body_sha256.is_none()
            || original.body_sha256 != reserve.body_sha256
            || original.governing_term_sources.is_empty()
            || original.governing_term_sources != reserve.governing_term_sources
            || original.original_debit != reserve.original_debit
            || reserve.terminal_filled_cut.is_some()
            || matches!(
                reserve.dispatch_status,
                Some(view::DispatchOutcome::VenueRejected | view::DispatchOutcome::PreSendRefused)
            )
        {
            return Err("stale or unbound cancellation predecessor".into());
        }
        let asset = &reserve.asset;
        let ledger = view
            .account(origin, account, asset)
            .ok_or("missing cancellation account")?;
        let mut active = ledger
            .orders
            .values()
            .filter(|o| &o.client_order_id == client);
        let order = active
            .next()
            .ok_or("no native acknowledgement for this submission")?;
        let id = &order.order_id;
        if active.next().is_some()
            || id.is_empty()
            || order.terminal
            || order.cut >= cut
            || predecessor.reports.binary_search(&order.cut).is_err()
            || ledger.order_cancellations.contains_key(id)
            || reserve.listing.as_ref() != Some(&order.listing)
            || reserve.order_intent != Some(order.intent)
            || order
                .filled
                .as_ref()
                .is_some_and(|q| q.compare(&order.qty) != Cmp::Less)
            || order
                .stated_filled_lower_bound
                .as_ref()
                .is_some_and(|(q, _)| q.compare(&order.qty) != Cmp::Less)
            || view.exchange_order_id_for(origin, account, client).as_ref() != Some(id)
            || ledger.orders.values().any(|other| {
                other.order_id != *id && (&other.order_id == client || &other.client_order_id == id)
            })
            || (id != client && view.has_client_order_id(origin, account, id))
        {
            return Err("ambiguous, terminal or foreign cancellation target".into());
        }
        let mut fills = Vec::new();
        for fill in ledger.fills.values().filter(|f| &f.order_id == id) {
            if fill.listing != order.listing
                || fill.intent != order.intent
                || fill.side != order.side
                || fill.cut >= cut
                || predecessor.reports.binary_search(&fill.cut).is_err()
            {
                return Err("unobserved change in cancellation exposure".into());
            }
            fills.push(fill.qty.clone());
        }
        if sum_postings(&fills).compare(&order.qty) != Cmp::Less {
            return Err("no unfilled quantity to cancel".into());
        }
        let post = view
            .derived_post_cancel_encumbrance(origin, account, asset, client)
            .ok_or("unknown cancellation encumbrance")?;
        if view
            .derived_post_cancel_encumbrance(origin, account, asset, id)
            .as_ref()
            != Some(&post)
            || !matches!(
                view.check_cancel_relief(origin, account, asset, &post),
                Verdict::Established { .. }
            )
        {
            return Err("inconsistent cancellation encumbrance".into());
        }
        Ok(Self {
            command: Cancellation {
                predecessor,
                client_order_id: client.clone(),
                order_id: id.clone(),
                wal_seq: wal,
            },
            reserve,
            order,
            post_cancel_encumbrance: post,
        })
    }

    pub fn encode(&self, view: &View, client: &str, deadline: u64) -> Result<Value, String> {
        let intent = OutboundCancel {
            origin: &self.reserve.origin,
            asset: &self.reserve.asset,
            client_order_id: client,
            original_client_id: &self.command.client_order_id,
            order_id: &self.command.order_id,
            listing: self.reserve.listing.as_ref(),
            deadline_monotonic_ns: deadline,
        };
        let at = view.current_utc().ok_or("no cancellation clock")?;
        let mut wire = encode_order_cancellation(view, &intent, &at)?;
        wire["cancellation"] = json!(self.command);
        wire["encumbrance_after_removal"] = exact_number(&self.post_cancel_encumbrance);
        wire["committed_until_release"] = exact_number(&self.reserve.worst_debit);
        Ok(wire)
    }
}

pub(super) struct Check<'a> {
    pub asset: &'a Asset,
    pub receipt: Option<&'a DecisionKey>,
    pub ticket: Option<&'a Ticket>,
    pub cut: u64,
    pub spent: bool,
    pub wal: Option<u64>,
}

impl Check<'_> {
    pub(super) fn apply(
        &self,
        view: &View,
        manifest: &Manifest,
        i: usize,
        wire: &Value,
        previous: &mut u64,
        seen: &mut BTreeSet<ReserveKey>,
    ) -> Result<(), String> {
        let entry = &manifest.legs[i];
        let command: Cancellation =
            serde_json::from_value(wire["cancellation"].clone()).map_err(|e| e.to_string())?;
        let original = (
            entry.origin.clone(),
            entry.account.clone(),
            command.client_order_id.clone(),
        );
        let target = Target::at(view, &original, command.predecessor.clone())?;
        let client = format!("{}-{i}", manifest.prefix);
        let key = (entry.origin.clone(), entry.account.clone(), client.clone());
        let prior = &command.predecessor;
        let order = target.order;
        if !seen.insert(original)
            || command != target.command
            || prior.cut != self.cut
            || self.receipt.is_some_and(|r| r.tape != prior.decision.tape)
            || &target.reserve.asset != self.asset
            || target.encode(view, &client, manifest.deadline_monotonic_ns)? != *wire
        {
            return Err("different original order, cancellation or reservation at custody".into());
        }
        if let Some(ticket) = self.ticket {
            if ticket.condition != "cancel"
                || ticket.listing != scoped_key(order.listing.id())
                || ticket.buy != (order.side == Side::Buy)
                || number(&ticket.quantity)? != order.qty
                || number(&ticket.limit)? != order.limit
            {
                return Err("cancellation differs from the selected instruction".into());
            }
        }
        if !self.spent {
            return if view.has_client_order_id(&key.0, &key.1, &client) {
                Err("reused cancellation ID".into())
            } else {
                Ok(())
            };
        }
        let decision = self.receipt.ok_or("missing cancellation receipt")?;
        let link = crate::execution::Link {
            schema: 1,
            decision: decision.clone(),
            basket: manifest.basket_id(decision)?,
            prefix: manifest.prefix.clone(),
            leg: i,
        };
        let meta = json!({"method":wire["method"],"target":wire["target"],"body":wire["body"],
            "cancel_client_order_id":command.client_order_id,"cancel_order_ids":[command.order_id],
            "economic_decision":link});
        let raw = serde_json::to_vec(&meta).map_err(|e| e.to_string())?;
        let (wal, intent) = view.entry_intent(&key).ok_or("missing cancellation WAL")?;
        if wal <= *previous
            || wal >= view.cut_u64()
            || self.wal.is_some_and(|seq| wal != seq)
            || intent.asset != *self.asset
            || !intent.worst_debit.is_zero()
            || !intent.worst_loss.is_zero()
            || intent.body_sha256.as_ref() != Some(&view::source::sha256_digest(&raw))
            || intent.body_bytes != u64::try_from(raw.len()).map_err(|e| e.to_string())?
        {
            return Err("cancellation WAL mismatch".into());
        }
        *previous = wal;
        Ok(())
    }
}
