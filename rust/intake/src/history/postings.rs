//! Reconcile membership of each complete keeper history with the folded ledger.
//! The ledger alone cannot witness completeness: two offsetting transactions can
//! disappear without changing the balance. Keep the independently observed rows
//! of each completed walk, not a copy of the View at EOF.
use super::{AccountFact, Event, Key, PositionFact};
use exact::certificate::Verdict;
use exact::conservation::partition::{check_history_partition, Entry, Request, Window};
use exact::instant::UtcInstant;
use exact::num::{Cmp, Q};
use std::collections::BTreeMap;
use view::{scoped_key, AccountLedger, SettlementClaimInput};

#[derive(Clone, PartialEq, Eq)]
enum Native {
    Posting(String, Q, Option<UtcInstant>),
    Discharge(Box<SettlementClaimInput>),
}

#[derive(Default)]
pub(super) struct Rows {
    cash: BTreeMap<Key, BTreeMap<String, Native>>,
    positions: BTreeMap<Key, BTreeMap<String, Q>>,
}

impl Rows {
    pub(super) fn observe(
        &mut self,
        origin: &str,
        account: &str,
        events: &[Event],
    ) -> Result<(), &'static str> {
        for ev in events {
            let (asset, id, value) = match ev {
                Event::CashPosting {
                    origin: o,
                    account: a,
                    asset,
                    posting_id,
                    amount,
                    kind,
                    effective_at,
                    ..
                } if o == origin && a == account => (
                    asset,
                    posting_id,
                    Native::Posting(kind.clone(), amount.clone(), effective_at.clone()),
                ),
                Event::AccountEvidence {
                    origin: o,
                    account: a,
                    asset,
                    fact: AccountFact::SettlementClaim(claim),
                } if o == origin && a == account => {
                    (asset, &claim.posting_id, Native::Discharge(claim.clone()))
                }
                Event::PositionEvidence {
                    origin: o,
                    account: a,
                    fact:
                        PositionFact::Posting {
                            listing,
                            posting_id,
                            quantity,
                        },
                } if o == origin && a == account => {
                    if self
                        .positions
                        .entry(scoped_key(listing.id()))
                        .or_default()
                        .insert(posting_id.clone(), quantity.clone())
                        .is_some()
                    {
                        return Err("repeated position posting in keeper history");
                    }
                    continue;
                }
                Event::ListingDeclared { .. }
                | Event::AgreementTerms { .. }
                | Event::AccountTerms { .. }
                | Event::AccountLifecycle { .. }
                | Event::AccountSourceServed { .. }
                | Event::VenueTermDeclared(_)
                | Event::BookSnapshot { .. }
                | Event::BookUpdates { .. }
                | Event::TradePrint { .. }
                | Event::RfqSignal { .. }
                | Event::Determination { .. }
                | Event::SettlementFinalized { .. }
                | Event::StreamTick { .. }
                | Event::OfficialRelease { .. }
                | Event::LifecycleSignal { .. }
                | Event::ClockReading { .. }
                | Event::BalanceAttested { .. }
                | Event::PositionAttested { .. }
                | Event::CashPosting { .. }
                | Event::HistoryWindow { .. }
                | Event::Fill { .. }
                | Event::OrderState { .. }
                | Event::SourceServed { .. }
                | Event::SourceUnavailable { .. }
                | Event::Maintenance { .. }
                | Event::WordStated { .. }
                | Event::OrderSubmitted { .. }
                | Event::OrderDispatched { .. }
                | Event::ForecastIssued { .. }
                | Event::AccountEvidence { .. }
                | Event::PositionEvidence { .. } => continue,
            };
            if self
                .cash
                .entry(scoped_key(asset.id()))
                .or_default()
                .insert(id.clone(), value)
                .is_some()
            {
                return Err("repeated cash posting in keeper history");
            }
        }
        Ok(())
    }
}

/// The cursor producer supplies full restrictions, from inception to ONE
/// attestation, never a time extension to a subsequent receipt. In particular
/// these source records say nothing about post-statement intraday activity.
pub(super) fn cash_matches(
    ledger: &AccountLedger,
    sources: &[&super::Completion],
    active: &BTreeMap<super::StreamKey, super::Completion>,
    required: &[String],
    through: u64,
) -> bool {
    let Some(attested) = ledger.attested_cut else {
        return false;
    };
    if sources.is_empty() || !ledger.conflicts.is_empty() {
        return false;
    }
    let asset = scoped_key(ledger.asset.id());
    let mut native = BTreeMap::new();
    if sources.len() != required.len() {
        return false;
    }
    let mut observed = attested;
    for (&source, channel) in sources.iter().zip(required) {
        let key = (
            ledger.origin.clone(),
            ledger.account.clone(),
            channel.clone(),
        );
        let Some(tip) = active.get(&key) else {
            return false;
        };
        // Compare the entire declared traversal and all source versions. Never
        // infer identity from a truncated digest, a balance or a posting count.
        if source.id != tip.id
            || source.sources != tip.sources
            || source.source_cut != tip.source_cut
            || source.attestations.get(&asset) != Some(&attested)
            || source.first_request_cut < attested
            || source.first_request_cut > source.source_cut
        {
            return false;
        }
        observed = observed.max(source.source_cut);
        if let Some(cash) = source.rows.cash.get(&asset) {
            for (id, value) in cash {
                if native.insert(id, value).is_some_and(|old| old != value) {
                    return false;
                }
            }
        }
    }
    if native.len() != ledger.postings.len() {
        return false;
    }
    // Dense occurrence ids follow native identity, independent of the order of
    // pages, the view's insertion order, and the effective-time permutation.
    let mut ordered = Vec::with_capacity(ledger.postings.len());
    let mut original = Vec::with_capacity(native.len());
    for (occurrence, (id, post)) in ledger.postings.iter().enumerate() {
        let Some(at) = post.effective_at.as_ref() else {
            return false;
        };
        let Some(row) = native.get(id) else {
            return false;
        };
        match row {
            Native::Posting(kind, amount, time)
                if *kind == post.kind && *amount == post.amount && time.as_ref() == Some(at) => {}
            Native::Discharge(raw)
                if ledger.settlement_claims.get(id).is_some_and(|c| {
                    c.record_id == raw.record_id
                        && c.occurrence_id == raw.occurrence_id
                        && c.listing == raw.listing
                        && c.before_quantity == raw.before_quantity
                        && c.after_quantity == raw.after_quantity
                        && c.yes_payout == raw.yes_payout
                        && c.no_payout == raw.no_payout
                        && c.resolution_side == raw.resolution_side
                        && c.stated_cash_amount == raw.stated_cash_amount
                        && c.applied_cash.as_ref() == Some(&post.amount)
                        && raw.effective_at.as_ref() == Some(at)
                }) => {}
            Native::Posting(..) | Native::Discharge(..) => return false,
        }
        ordered.push((occurrence, at));
    }
    for (occurrence, row) in native.values().enumerate() {
        let at = match row {
            Native::Posting(_, _, time) => time.as_ref(),
            Native::Discharge(raw) => raw.effective_at.as_ref(),
        };
        let Some(at) = at else { return false };
        original.push((occurrence, at));
    }
    // Equality of the entire revision was checked above before interning it.
    // Obtain the two permutations separately. Give tied effective times the
    // same rank, not an arbitrary page order.
    fn encode(mut rows: Vec<(usize, &UtcInstant)>) -> (Vec<Entry>, u64) {
        rows.sort_by(|(a, x), (b, y)| match x.ticks_ns().compare(y.ticks_ns()) {
            Cmp::Less => std::cmp::Ordering::Less,
            Cmp::Equal => a.cmp(b),
            Cmp::Greater => std::cmp::Ordering::Greater,
        });
        let mut rank = 0;
        let mut previous = None;
        let mut entries = Vec::with_capacity(rows.len());
        for (occurrence, at) in rows {
            if previous != Some(at.ticks_ns()) {
                rank += 1;
            }
            previous = Some(at.ticks_ns());
            entries.push(Entry {
                occurrence,
                effective: rank,
                revision: u64::try_from(occurrence).expect("dense occurrence"),
            });
        }
        (entries, rank + 1)
    }
    let (entries, end) = encode(ordered);
    let (witnessed, window_end) = encode(original);
    let mut inverse = vec![0; entries.len()];
    for (index, entry) in entries.iter().enumerate() {
        inverse[entry.occurrence] = index;
    }
    // One authenticated checkpoint, no implied stability beyond it. The
    // attestation identifies the singleton revision horizon; observed is a
    // separate, usually later, physical source receipt. No extrapolation to
    // a later balance or to activity after the statement's keeper period.
    let request = Request {
        scope: 0,
        start: 0,
        end,
        as_of: attested,
        attested,
        through,
    };
    let window = Window {
        scope: 0,
        start: 0,
        end: window_end,
        issued: attested,
        stable_through: attested,
        observed,
        version: observed,
        active_version: observed,
        first: 0,
        entries: witnessed,
    };
    matches!(check_history_partition(&request,&entries,&inverse,&[window]),Verdict::Established{checked} if checked==attested)
}

pub(super) fn positions_match(ledger: &view::state::AccountPositions, sources: &[&Rows]) -> bool {
    if sources.is_empty() || !ledger.conflicts.is_empty() {
        return false;
    }
    let mut all = BTreeMap::new();
    for rows in sources {
        for (key, entries) in &rows.positions {
            for (id, q) in entries {
                if all.insert((key, id), q).is_some_and(|old| old != q) {
                    return false;
                }
            }
        }
    }
    for (key, position) in &ledger.positions {
        for (id, p) in &position.postings {
            if all.remove(&(key, id)) != Some(p) {
                return false;
            }
        }
    }
    all.is_empty()
}
