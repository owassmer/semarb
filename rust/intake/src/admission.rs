//! Current-cut custody checks for a roster independently reconstructed by the
//! pinned economic replay worker. This module checks changing facts, NOT the
//! provenance of a caller-supplied certificate. An Ok is necessary, never a
//! bearer credential: accept only the pinned worker's exact one-use response.
use crate::execution::{DecisionKey, Manifest};
use crate::forecast::number;
use codec::order_wire::{
    decode_order_wire, encode_order_submission, OrderQtyWire, OutboundOrderIntent, TimeInForce,
};
use exact::certificate::Verdict;
use exact::conservation::sum_postings;
use exact::funding::{Funded, OrderSpec};
use exact::num::{Cmp, Mag, Q};
use exact::opt::Opt;
use exact::schema::Side;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use tape::blob::sha256_bytes;
use view::{scoped_key, EndpointDecision, View};

pub const PROTOCOL: &str = "semarb-admission-v1";

pub mod cancel;
mod keeper;
mod sources;
pub use keeper::{funding_basis, funding_basis_sha256, keeper_receipt, FundingEvidence, KeeperCounts};
pub use sources::{Issue, Slot, Sources, Ticket};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LimitMode {
    pub time_in_force: TimeInForce,
    pub post_only: bool,
}

impl LimitMode {
    pub const IOC: Self = Self {
        time_in_force: TimeInForce::ImmediateOrCancel,
        post_only: false,
    };
    pub const GTC: Self = Self {
        time_in_force: TimeInForce::GoodTillCanceled,
        post_only: false,
    };
    pub const POST_ONLY: Self = Self {
        post_only: true,
        ..Self::GTC
    };

    pub fn parse(condition: &str) -> Result<Self, &'static str> {
        match condition {
            "limit_ioc" => Ok(Self::IOC),
            "limit_gtc" => Ok(Self::GTC),
            "limit_post_only" => Ok(Self::POST_ONLY),
            _ => Err("unsupported forecast execution condition"),
        }
    }

    pub const fn immediate(self) -> bool {
        matches!(self.time_in_force, TimeInForce::ImmediateOrCancel)
    }
}

/// Only from immutable evidence. Run, tape, executable digest, word and the
/// actual WAL envelope are additionally checked by the serial owner.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub schema: u32,
    pub run_seq: u64,
    pub run_id: u64,
    pub word_seq: u64,
    /// Keeper components used to price both the action and holding cash.
    pub funding_basis_sha256: [u8; 32],
    pub sources: Sources,
    pub lower: String,
    /// Lower bound on E[log W_action - log W_hold] per second, same law.
    pub relative_lower: String,
    pub wires: Vec<Value>,
    pub books: Vec<u64>,
    pub term_ids: Vec<Vec<String>>,
    pub valid_before_wall_ns: u64,
}

pub fn verify(
    folded: &view::Folded,
    key: &DecisionKey,
    manifest: &Manifest,
    certificate: &Value,
    leg: usize,
) -> Result<(), String> {
    current(folded, Some(key), manifest, certificate, leg, None)
}

pub fn verify_after(
    folded: &view::Folded,
    key: &DecisionKey,
    manifest: &Manifest,
    certificate: &Value,
    leg: usize,
    wal_seq: u64,
) -> Result<(), String> {
    current(folded, Some(key), manifest, certificate, leg, Some(wal_seq))
}

fn prior(m: &Mag, cut: u64) -> bool {
    matches!(m,Mag::Small{value} if *value<cut)
}
fn amount(v: &Value, k: &str) -> Result<Q, String> {
    number(v[k].as_str().ok_or("missing wire amount")?)
}

fn production(view: &View, ledger: &view::AccountLedger) -> Result<(), String> {
    if crate::clearing::domain(view,ledger)?.environment != "production" {
        return Err("non-production clearing domain".into());
    }
    Ok(())
}

/// The producer checks exactly the candidate roster, before it has a physical
/// receipt. This never manufactures a DecisionKey or grants wire authority.
pub fn check_choice(folded: &view::Folded, m: &Manifest, certificate: &Value) -> Result<(), String> {
    current(folded, None, m, certificate, 0, None)
}

fn current(
    folded: &view::Folded,
    receipt: Option<&DecisionKey>,
    m: &Manifest,
    certificate: &Value,
    leg: usize,
    wal: Option<u64>,
) -> Result<(), String> {
    let view = &folded.view;
    let cut = match receipt {
        Some(k) if k.cut <= k.seq && k.seq < view.cut_u64() => {
            if view.decision_receipt() != Some((k.seq, k.cut)) {
                return Err("missing or superseded decision receipt".into());
            }
            k.cut
        }
        Some(_) => return Err("decision outside current prefix".into()),
        None => view.cut_u64(),
    };
    m.validate()?;
    let c: Certificate = serde_json::from_value(certificate.clone()).map_err(|e| e.to_string())?;
    let word = view.word().ok_or("no current operator authorization")?;
    let n = m.legs.len();
    let gain = number(&c.lower)?;
    if c.schema != 2
        || c.run_id == 0
        || c.run_seq >= cut
        || c.word_seq < word.started_cut
        || c.word_seq <= c.run_seq
        || c.word_seq >= cut
        || leg >= n
        || c.wires.len() != n
        || c.books.len() != n
        || c.term_ids.len() != n
        || !gain.is_positive()
        || !number(&c.relative_lower)?.is_positive()
    {
        return Err("unbound policy cut, arm, roster or improvement".into());
    }
    c.sources.check(&c, m, cut, receipt)?;
    let law = c.sources.law()?;
    if m.legs.iter().any(|leg| !word.acting.contains(&leg.origin)) {
        return Err("unauthorized roster origin".into());
    }
    for leg in &m.legs {
        view.check_account_fills(&leg.origin, &leg.account)?;
    }
    // The roster names its own unit on every wire. `native` holds each wire to it and funds
    // every (origin, account) from that pool's venue-reported cash net of its open reserves.
    let unit = c
        .wires
        .first()
        .and_then(|w| w["asset"].as_str())
        .ok_or("roster names no unit")?;
    let asset = &exact::name::Asset::of(exact::name::Scoped::of(b"asset", unit.as_bytes()));
    native(
        folded,
        m,
        Market {
            asset,
            evidence_cut: law.evidence_cut,
            books: &c.books,
            wires: &c.wires,
            term_ids: &c.term_ids,
            valid_before_wall_ns: c.valid_before_wall_ns,
        },
        receipt,
        leg,
        wal,
        Some((law, c.funding_basis_sha256)),
    )?;
    Ok(())
}

/// Read-only economics have no word, run certificate or spend capability.
/// All market, keeper, native-wire and depth checks are shared with custody.
pub struct Market<'a> {
    pub asset: &'a exact::name::Asset,
    pub evidence_cut: u64,
    pub valid_before_wall_ns: u64,
    pub wires: &'a [Value],
    pub books: &'a [u64],
    pub term_ids: &'a [Vec<String>],
}

/// Gross principal and loss required for a fresh roster, before operator limits.
pub fn requirements(folded: &view::Folded, m: &Manifest, c: Market<'_>) -> Result<(Q, Q), String> {
    let view = &folded.view;
    m.validate()?;
    let n = m.legs.len();
    if c.evidence_cut > view.cut_u64()
        || c.books.len() != n
        || c.wires.len() != n
        || c.term_ids.len() != n
    {
        return Err("invalid native roster".into());
    }
    native(folded, m, c, None, 0, None, None)
}

fn native(
    folded: &view::Folded,
    m: &Manifest,
    c: Market<'_>,
    receipt: Option<&DecisionKey>,
    leg: usize,
    wal: Option<u64>,
    approval: Option<(&Issue, [u8; 32])>,
) -> Result<(Q, Q), String> {
    let view = &folded.view;
    let (cut, mut previous) = match receipt {
        Some(r) => (r.cut, r.seq),
        None => (view.cut_u64(), view.cut_u64()),
    };
    let now = view.last_stamp().ok_or("no tape stamp")?;
    let margin = view.clock_uncertainty_ns().ok_or("no clock bound")?;
    if now
        .wall_ns
        .checked_add(margin)
        .is_none_or(|t| t >= c.valid_before_wall_ns)
        || now.monotonic_ns >= m.deadline_monotonic_ns
    {
        return Err("expired economic lease".into());
    }
    let at = view.current_utc().ok_or("no economic clock")?;
    // New governing publishers can create reverse references even if none of
    // the old cited digests changed. Do not require unrelated quote silence.
    if view.source_lineages().values().any(|s| {
        s.unavailable
            .as_ref()
            .is_some_and(|u| u.observed_cut >= c.evidence_cut)
            || s.revisions.iter().any(|r| r.observed_cut >= c.evidence_cut)
            || s.conflicts.iter().any(|f| {
                f.detected_cut >= c.evidence_cut
                    || f.competing.iter().any(|r| r.observed_cut >= c.evidence_cut)
            })
    }) {
        return Err("governing evidence changed".into());
    }
    let asset = c.asset;
    let basis = keeper::components(view, asset)?;
    // A pool can disappear while the decision waits for its receipt.
    // Compare with the full basis priced at the producer's cut.
    let law = if let Some((issue, priced)) = approval {
        if priced != keeper::fingerprint(view, asset, &basis)? {
            return Err("funding comparison changed since valuation".into());
        }
        Some(issue)
    } else {
        None
    };
    if m.legs.iter().any(|l| {
        !basis
            .iter()
            .any(|pool| pool.root.origin == l.origin && pool.root.account == l.account)
    }) {
        return Err("native leg outside covered funding basis".into());
    }
    let mut scoped = BTreeSet::new();
    for component in basis {
        for member in component.members {
            scoped.insert((&member.origin, &member.account));
        }
    }
    for ledger in view
        .accounts()
        .values()
        .filter(|l| scoped.contains(&(&l.origin, &l.account)))
    {
        if view.account_terms_changed_since(&ledger.origin, &ledger.account, c.evidence_cut)
            || ledger.evidence_cut >= cut
            || ledger.postings.values().any(|p| p.cut >= cut)
            || ledger.fills.values().any(|p| p.cut >= cut)
            || ledger.orders.values().any(|p| {
                p.cut >= cut
                    && !m
                        .legs
                        .iter()
                        .enumerate()
                        .take(leg + usize::from(wal.is_some()))
                        .any(|(i, l)| {
                            l.origin == ledger.origin
                                && l.account == ledger.account
                                && p.client_order_id == format!("{}-{i}", m.prefix)
                                && p.filled.as_ref().is_some_and(Q::is_zero)
                                && !p.terminal
                        })
            })
        {
            return Err("native pool changed since valuation".into());
        }
    }
    for ((o, a), positions) in view.all_account_positions() {
        if scoped.contains(&(o, a))
            && (positions.evidence_cut >= cut
                || positions.positions.values().any(|p| {
                    p.attestation.as_ref().is_some_and(|r| {
                        r.cut >= cut || (!r.qty.is_zero() && r.asset.as_ref() != Some(asset))
                    })
                }))
        {
            return Err("changed or unconverted position exposure".into());
        }
    }
    let mut roster = Vec::new();
    for (entry, v) in m.legs.iter().zip(c.wires) {
        if v.get("cancellation").is_some() {
            continue;
        }
        let wire = decode_order_wire(&entry.origin, &v["body"], folded)?;
        let listing = view
            .resolved_listing_by_code(&entry.origin, &wire.listing_code)
            .ok_or("missing listing")?;
        roster.push((entry.origin.clone(), listing.agreement));
    }
    let inventory = (!roster.is_empty()).then(||view::liquidity::LiquidityInventory::for_orders(folded, &at, roster));
    let mut cancellations = BTreeSet::new();
    let mut proposed = Vec::new();
    let mut pending = BTreeMap::<(&str, &str), Vec<Q>>::new();
    let mut losses = Vec::new();
    let mut seen = BTreeSet::new();
    let mut targets = BTreeMap::new();
    let spent = leg + usize::from(wal.is_some());
    let mut principal = Vec::new();
    for (i, (entry, v)) in m.legs.iter().zip(c.wires).enumerate() {
        let o = entry.origin.as_str();
        let a = entry.account.as_str();
        let id = format!("{}-{i}", m.prefix);
        if !seen.insert(&entry.id)
            || view.is_in_maintenance(o)
            || view.account(o, a, asset).is_none()
            || sha256_bytes(&serde_json::to_vec(v).map_err(|e| e.to_string())?) != entry.wire_sha256
            || v["origin"] != o
            || v["client_order_id"] != id
            || v["deadline_monotonic_ns"].as_u64() != Some(m.deadline_monotonic_ns)
            || v["asset"].as_str().map(str::as_bytes) != Some(asset.id().code())
        {
            return Err("foreign, repeated or invalid roster leg".into());
        }
        let method = v["method"].as_str().ok_or("missing wire method")?;
        let target = v["target"].as_str().ok_or("missing wire target")?;
        if v.get("cancellation").is_some() {
            cancel::Check {
                asset, receipt, ticket: law.map(|l| &l.tickets[i]), cut, spent:i<spent,
                wal: if i==leg {wal} else {None},
            }.apply(view,m,i,v,&mut previous,&mut cancellations)?;
            continue;
        }
        if view.check_order_endpoint(o, method, target, &at) != EndpointDecision::AllowedSubmit {
            return Err("unavailable submit endpoint".into());
        }
        let wire = decode_order_wire(o, &v["body"], folded)?;
        let listing = view
            .resolved_listing_by_code(o, &wire.listing_code)
            .ok_or("missing listing")?;
        let source = folded
            .execution_book(o, &listing.agreement, &at)
            .ok_or("missing active book")?;
        if c.books[i] >= c.evidence_cut
            || source.authority.cut != c.books[i]
            || source.mirror.as_ref().is_some_and(|m| {
                m.records.is_empty()
                    || !m.records.iter().all(|r| prior(r, c.evidence_cut))
                    || view.listing(&m.canonical_listing).is_none_or(|l| {
                        !l.obligations.is_empty()
                            || !l.records.iter().all(|r| prior(r, c.evidence_cut))
                    })
            })
            || view.payout_fix(&listing.agreement).is_some()
            || !listing.obligations.is_empty()
            || !listing.records.iter().all(|r| prior(r, c.evidence_cut))
        {
            return Err("changed or uncovered pricing dependency".into());
        }
        let t = view.resolve_venue_terms(o, a, &wire.listing_code, None, &wire.tags, &at)?;
        wire.check_conditions(&t)?;
        let term_ids = t.reachable_term_ids(wire.immediate, wire.post_only)?;
        if (t.short_unbounded && (!t.cash_claim() || wire.side == Side::Sell))
            || term_ids != c.term_ids[i] || term_ids.is_empty() {
            return Err(format!(
                "changed funding law at leg {i}: {:?} vs {:?}",
                term_ids, c.term_ids[i]
            ));
        }
        for id in &term_ids {
            let records = view.venue_term_records(o, id);
            if records.is_empty() || !records.iter().all(|r| prior(r, c.evidence_cut)) {
                return Err(format!("missing or changed funding term {o}/{id}"));
            }
            let term = view
                .venue_terms()
                .get(&(o.to_owned(), id.clone()))
                .ok_or_else(|| format!("missing funding law {o}/{id}"))?;
            // The pinned worker recompiled and reproduced every addressed
            // passage. Custody compares physical versions and their cuts, not
            // text offsets interpreted against an arbitrary binary encoding.
            if term.provenance.is_empty()
                || term.provenance.iter().any(|citation| {
                    view.term_publication(citation)
                        .is_none_or(|r| r.observed_cut >= c.evidence_cut)
                })
            {
                return Err(format!(
                    "unbound or superseded funding publication {o}/{id}"
                ));
            }
        }
        let OrderQtyWire::ContractsAtLimit {
            qty,
            limit_price,
            max_fill_price,
        } = wire.qty
        else {
            return Err("requires a contract-limit funding witness".into());
        };
        // The limit is held to the step of the price band it lies in.
        let Some(price_tick) = t.tick_at(&limit_price) else {
            return Err("off-grid execution".into());
        };
        if !matches!(
            exact::funding::least_fills(&qty, &t.least_fill),
            Opt::Some { .. }
        ) || exact::amount::Rounding::Up.apply(&price_tick, &limit_price) != limit_price
        {
            return Err("off-grid execution".into());
        }
        let debit = amount(v, "worst_debit")?;
        let loss = amount(v, "worst_loss")?;
        if let Some(law) = law {
            let ticket = &law.tickets[i];
            if ticket.canonical_listing != scoped_key(source.canonical.id())
                || ticket.listing != scoped_key(listing.agreement.id())
                || ticket.buy != (wire.side == Side::Buy)
                || number(&ticket.quantity)? != qty || number(&ticket.limit)? != limit_price {
                return Err("forecast citation differs from native wire".into());
            }
            let mode = LimitMode::parse(&ticket.condition)?;
            if mode.immediate() != wire.immediate || mode.post_only != wire.post_only {
                return Err("forecast execution mode differs from the submitted wire".into());
            }
            if t.cash_claim() && ticket.reduce_only == wire.intent.is_buy() {
                return Err("forecast and wire disagree on opening or closing intent".into());
            }
            let order = OutboundOrderIntent {
                origin: entry.origin.clone(),
                account: entry.account.clone(),
                client_order_id: id.clone(),
                listing_code: wire.listing_code.clone(),
                intent: wire.intent,
                qty: qty.clone(),
                limit_price: limit_price.clone(),
                worst_debit: debit.clone(),
                worst_loss: loss.clone(),
                time_in_force: mode.time_in_force,
                post_only: mode.post_only,
                deadline_monotonic_ns: m.deadline_monotonic_ns,
            };
            if sha256_bytes(&encode_order_submission(view, &order, &at)?) != entry.wire_sha256 {
                return Err("forecast execution condition differs from the submitted wire".into());
            }
        }
        let (physical_side, physical_limit) = source.canonical(wire.side, &limit_price);
        let buy = physical_side == Side::Buy;
        let side_key = (o, scoped_key(source.canonical.id()), buy);
        if targets
            .insert(side_key.clone(), physical_limit.clone())
            .is_some()
            || targets.get(&(o, side_key.1, !buy)).is_some_and(|opp| {
                if buy {
                    physical_limit.compare(opp) != Cmp::Less
                } else {
                    physical_limit.compare(opp) != Cmp::Greater
                }
            })
        {
            return Err("split or crossed roster".into());
        }
        let funding = t.cash_claim().then(|| t.award_funding()).transpose()?;
        let schedules = t.fee_schedules(wire.immediate, wire.post_only)?;
        let spec = OrderSpec {
            quantity: qty.clone(),
            limit: limit_price.clone(),
            side: wire.side,
            least_fill: t.least_fill.clone(),
            // The grid the order's fills can land on, which its worst-case debit rounds over.
            price_tick: t.finest_tick(),
        };
        let required = if let Some(law) = funding {
            let Opt::Some { value } = law.debit(&spec, &schedules, &t.balance_grid)
            else {
                return Err("no order partition bound".into());
            };
            value
        } else {
            let mut contracts = term_ids.iter().filter_map(|key| {
                let term = view.venue_terms().get(&(o.to_owned(), key.clone()))?;
                if let view::VenueTermRule::ContractSpec(rule) = &term.rule {
                    Some(rule)
                } else {
                    None
                }
            });
            let delivery = contracts
                .next()
                .ok_or("missing contract law")?
                .exchange(&listing)?
                .ok_or("missing delivery assets")?;
            if contracts.next().is_some()
                || delivery.quote != *asset
                || delivery.fee_asset != *asset
                || delivery.units != t.contract_size
            {
                return Err("ambiguous delivery or different fee unit".into());
            }
            let wallet = view
                .account(o, a, &delivery.base)
                .ok_or("missing delivery wallet")?;
            keeper::check(view, wallet, cut)?;
            let high = match max_fill_price {
                Some(value) => Opt::Some { value },
                None => Opt::None,
            };
            let Opt::Some { value: reserve } = exact::funding::spot_reserve(
                &spec,
                &delivery.units,
                &schedules,
                &t.balance_grid,
                &high,
                false,
            ) else {
                return Err("no bounded physical partition".into());
            };
            // A sale needs the acquisition basis and a simultaneous
            // inventory reservation. Quote capacity cannot stand in for either.
            let Opt::Some { value } = exact::funding::spot_loss(&reserve, &Opt::None) else {
                return Err("missing funded inventory basis for disposition".into());
            };
            value
        };
        if !debit.is_positive()
            || !loss.is_positive()
            || debit.compare(&required) == Cmp::Less
            || loss.compare(&required) == Cmp::Less
        {
            return Err("underfunded wire".into());
        }
        let depth=inventory.as_ref().ok_or("missing submission inventory")?;
        let (uses, claim) = crate::liquidity::project(folded, depth, o, &v["body"])?;
        if claim.evidence_seqs.iter().any(|s| s.0 >= cut) {
            return Err("changed mirrored resource".into());
        }
        let rk = (o.to_owned(), a.to_owned(), id.clone());
        pending.entry((o, a)).or_default();
        if i < spent {
            let r = view
                .open_reserves()
                .get(&rk)
                .ok_or("spent leg lacks active reserve")?;
            let seq = view.submission_cut(&rk).ok_or("prior WAL missing")?;
            let reservation = view
                .liquidity_reservations()
                .get(&rk)
                .ok_or("spent leg lacks depth binding")?;
            if reservation.cut <= previous
                || reservation.cut > seq
                || reservation.uses != claim.reservation.uses
            {
                return Err("spent reserve no longer matches the economic wire".into());
            }
            let k = receipt.ok_or("spent leg needs receipt")?;
            let link = crate::execution::Link {
                schema: 1,
                decision: k.clone(),
                basket: m.basket_id(k)?,
                prefix: m.prefix.clone(),
                leg: i,
            };
            let meta = serde_json::json!({"method":method,"target":target,"body":v["body"],"liquidity":codec::liquidity::encode_reservation(reservation)?,"economic_decision":link});
            let raw = serde_json::to_vec(&meta).map_err(|e| e.to_string())?;
            let pinned = view.governing_sources_for_terms(o, &c.term_ids[i]);
            if pinned.is_empty()
                || pinned
                    .iter()
                    .any(|source| !r.governing_term_sources.contains(source))
            {
                return Err("spent leg lacks original funding publication".into());
            }
            if r.body_sha256.as_ref() != Some(&view::source::sha256_digest(&raw))
                || r.body_bytes != u64::try_from(raw.len()).map_err(|e| e.to_string())?
                || matches!(
                    r.dispatch_status,
                    Some(
                        view::DispatchOutcome::WireUncertain
                            | view::DispatchOutcome::VenueRejected
                            | view::DispatchOutcome::PreSendRefused
                    )
                )
            {
                return Err("spent wire changed or uncertain".into());
            }
            let ledger = view.account(o, a, asset).ok_or("missing ledger")?;
            for state in ledger
                .orders
                .values()
                .filter(|state| state.client_order_id == id)
            {
                if state.intent != wire.intent
                    || state.qty != qty
                    || state.side != wire.side
                    || state.limit != limit_price
                    || state.listing != listing.agreement
                    || state.terminal
                    || !state.filled.as_ref().is_some_and(Q::is_zero)
                    || ledger.order_cancellations.contains_key(&state.order_id)
                {
                    return Err("changed pending execution".into());
                }
            }
            if previous >= seq
                || seq >= view.cut_u64()
                || (i == leg && wal != Some(seq))
                || r.worst_debit != debit
                || r.worst_loss != loss
                || r.listing.as_ref() != Some(&listing.agreement)
                || r.order_intent != Some(wire.intent)
            {
                return Err("unbound or stale prior leg".into());
            }
            previous = seq;
            continue;
        }
        if view.has_client_order_id(o, a, &id) {
            return Err("reused client identity".into());
        }
        principal.push(debit.clone());
        pending.entry((o, a)).or_default().push(debit);
        losses.push(loss);
        proposed.extend(uses);
    }
    if let Some(inventory)=inventory {
        let existing = view::liquidity::reserved_uses(view, &inventory).map_err(|e| e.to_string())?;
        if !matches!(
            view::liquidity::check_inventory_uses(
                &inventory.resources,
                &inventory.routes,
                &existing,
                &proposed
            ),
            Verdict::Established { .. }
        ) {
            return Err("joint depth shortfall".into());
        }
    }
    for ((o, a), debits) in pending {
        if !matches!(
            view.check_funded(o, a, asset, &sum_postings(&debits)),
            Funded::Admits { .. }
        ) {
            return Err("remaining basket cash shortfall".into());
        }
    }
    Ok((sum_postings(&principal), sum_postings(&losses)))
}
