//! Current-cut custody checks for a roster independently reconstructed by the
//! pinned economic replay worker. This module checks changing facts, NOT the
//! provenance of a caller-supplied certificate. An Ok is necessary, never a
//! bearer credential: accept only the pinned worker's exact one-use response.
use crate::execution::{DecisionKey, Manifest};
use crate::forecast::number;
use codec::order_wire::{decode_order_wire, OrderQtyWire};
use exact::certificate::Verdict;
use exact::conservation::{remaining_commitment, sum_postings};
use exact::funding::{binary_order_debit, Funded, LossRoom, OrderSpec};
use exact::liquidity::RouteUse;
use exact::name::{Agreement, Scoped};
use exact::num::{Cmp, Mag, Q};
use exact::opt::Opt;
use exact::schema::{ParamValue, Side};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use tape::blob::sha256_bytes;
use view::{scoped_key, EndpointDecision, View};

pub const PROTOCOL: &str = "semarb-admission-v1";

/// Only from immutable evidence. Run, tape, executable digest, word and the
/// actual WAL envelope are additionally checked by the serial owner.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub schema: u32,
    pub run_seq: u64,
    pub run_id: u64,
    pub word_seq: u64,
    pub issue_seq: u64,
    pub issue_sha256: [u8; 32],
    pub arm_tag: String,
    pub lower: String,
    pub upper_hold: String,
    pub wires: Vec<Value>,
    pub books: Vec<u64>,
    pub term_ids: Vec<Vec<String>>,
    pub valid_before_wall_ns: u64,
}

pub fn verify(
    view: &View,
    key: &DecisionKey,
    manifest: &Manifest,
    certificate: &Value,
    leg: usize,
) -> Result<(), String> {
    current(view, key, manifest, certificate, leg, None)
}

pub fn verify_after(
    view: &View,
    key: &DecisionKey,
    manifest: &Manifest,
    certificate: &Value,
    leg: usize,
    wal_seq: u64,
) -> Result<(), String> {
    current(view, key, manifest, certificate, leg, Some(wal_seq))
}

fn prior(m: &Mag, cut: u64) -> bool {
    matches!(m,Mag::Small{value} if *value<cut)
}
fn amount(v: &Value, k: &str) -> Result<Q, String> {
    number(v[k].as_str().ok_or("missing wire amount")?)
}

/// Fail on a changed or absent authenticated capital domain, including a
/// different mapping of the same host. Spelling and port are not credentials.
fn production(view: &View, origin: &str, account: &str) -> Result<(), String> {
    let at = view.current_utc().ok_or("no clock")?;
    let (term, spec) = view
        .capital_environment_term(origin, &at)
        .ok_or("no capital environment law")?;
    let source = view
        .retained_governing_source(term)
        .ok_or("no capital environment source")?;
    let scope = Agreement::of(Scoped::of(b"capital_environment", account.as_bytes()));
    let fields = view
        .account_term_params(origin, account, &scope)
        .ok_or("no authenticated account")?;
    let field = |name: &[u8]| {
        fields.iter().find_map(|p| {
            if p.quantity.id().code() != name {
                return None;
            }
            if let ParamValue::Quantity { quantity } = &p.value {
                Some(quantity.id().code())
            } else {
                None
            }
        })
    };
    let host =
        std::str::from_utf8(field(b"authenticated_host").ok_or("missing authenticated host")?)
            .map_err(|e| e.to_string())?;
    if !spec.hosts.get(host).is_some_and(|env| env == "production")
        || field(b"capital_environment") != Some(b"production".as_slice())
        || field(b"clearing_identity") != Some(spec.domain.as_bytes())
        || field(b"term_source") != Some(source.digest.lower_hex().as_slice())
    {
        return Err("unbound production clearing domain".into());
    }
    Ok(())
}

fn current(
    view: &View,
    key: &DecisionKey,
    m: &Manifest,
    certificate: &Value,
    leg: usize,
    wal: Option<u64>,
) -> Result<(), String> {
    m.validate()?;
    let c: Certificate = serde_json::from_value(certificate.clone()).map_err(|e| e.to_string())?;
    let word = view.word().ok_or("no current operator authorization")?;
    let n = m.legs.len();
    let gain = number(&c.lower)?;
    if c.schema != 1
        || c.run_id == 0
        || c.run_seq >= key.cut
        || c.word_seq < word.started_cut
        || c.word_seq <= c.run_seq
        || c.word_seq >= key.cut
        || c.issue_seq >= key.cut
        || c.issue_sha256 == [0; 32]
        || c.arm_tag.is_empty()
        || key.cut > key.seq
        || key.seq >= view.cut_u64()
        || leg >= n
        || c.wires.len() != n
        || c.books.len() != n
        || c.term_ids.len() != n
        || !gain.is_positive()
        || gain.compare(&number(&c.upper_hold)?) != Cmp::Greater
    {
        return Err("unbound policy cut, arm, roster or improvement".into());
    }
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
        s.revisions.iter().any(|r| r.observed_cut >= key.cut)
            || s.conflicts
                .iter()
                .any(|f| f.competing.iter().any(|r| r.observed_cut >= key.cut))
    }) {
        return Err("governing evidence changed".into());
    }
    let asset = &word.bound_asset;
    for ledger in view.accounts().values() {
        if ledger.asset != *asset
            || ledger.attested_cut != ledger.available_cut
            || ledger
                .available_cut
                .is_none_or(|s| s >= key.cut || !ledger.attestation_sources.contains_key(&s))
            || ledger.evidence_cut >= key.cut
            || ledger.postings.values().any(|p| p.cut >= key.cut)
            || ledger.fills.values().any(|p| p.cut >= key.cut)
            || ledger.orders.values().any(|p| p.cut >= key.cut)
        {
            return Err("uncovered bankroll change".into());
        }
        production(view, &ledger.origin, &ledger.account)?;
        if !matches!(
            view.check_account_conservation(&ledger.origin, &ledger.account),
            Verdict::Established { .. }
        ) {
            return Err("unconserved keeper account".into());
        }
    }
    if view.all_account_positions().iter().any(|((o, a), p)| {
        view.account(o, a, asset).is_none()
            || p.evidence_cut >= key.cut
            || p.positions
                .values()
                .any(|l| l.attestation.as_ref().is_some_and(|r| r.cut >= key.cut))
    }) {
        return Err("inventory changed".into());
    }
    let inventory = view.liquidity_inventory(&at);
    let existing = view::liquidity::reserved_uses(view, &inventory).map_err(|e| e.to_string())?;
    let mut proposed = Vec::new();
    let mut pending = BTreeMap::<(&str, &str), Vec<Q>>::new();
    let mut losses = Vec::new();
    let mut seen = BTreeSet::new();
    let mut targets = BTreeMap::new();
    let spent = leg + usize::from(wal.is_some());
    let mut previous = key.seq;
    for (i, (entry, v)) in m.legs.iter().zip(&c.wires).enumerate() {
        let o = entry.origin.as_str();
        let a = entry.account.as_str();
        let id = format!("{}-{i}", m.prefix);
        if !seen.insert(&entry.id)
            || !word.acting.iter().any(|s| s == o)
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
        if view.check_order_endpoint(o, method, target, &at) != EndpointDecision::AllowedSubmit {
            return Err("unavailable submit endpoint".into());
        }
        let wire = decode_order_wire(o, &v["body"], view)?;
        let listing = view
            .resolved_listing_by_code(o, &wire.listing_code)
            .ok_or("missing listing")?;
        let book = view
            .book(o, &listing.agreement)
            .ok_or("missing active book")?;
        if c.books[i] >= key.cut
            || book.cut != c.books[i]
            || view.payout_fix(&listing.agreement).is_some()
            || !listing.obligations.is_empty()
            || !listing.records.iter().all(|r| prior(r, key.cut))
        {
            return Err("changed or uncovered pricing dependency".into());
        }
        let t = view.resolve_venue_terms(o, a, &wire.listing_code, None, &wire.tags, &at)?;
        if !t.is_binary
            || t.short_unbounded
            || t.term_ids_used != c.term_ids[i]
            || t.term_ids_used.is_empty()
            || t.term_ids_used.iter().any(|id| {
                let records = view.venue_term_records(o, id);
                records.is_empty()
                    || !records.iter().all(|r| prior(r, key.cut))
                    || view
                        .venue_terms()
                        .get(&(o.to_owned(), id.clone()))
                        .is_none_or(|term| view.retained_governing_source(term).is_none())
            })
        {
            return Err("unsupported or changed funding law".into());
        }
        let OrderQtyWire::ContractsAtLimit {
            qty, limit_price, ..
        } = wire.qty
        else {
            return Err("requires a contract-limit funding witness".into());
        };
        let buy = wire.side == Side::Buy;
        let target = (o, scoped_key(listing.agreement.id()), buy);
        if targets
            .insert(target.clone(), limit_price.clone())
            .is_some()
            || targets.get(&(o, target.1, !buy)).is_some_and(|opp| {
                if buy {
                    limit_price.compare(opp) != Cmp::Less
                } else {
                    limit_price.compare(opp) != Cmp::Greater
                }
            })
        {
            return Err("split or crossed roster".into());
        }
        let mut schedules = vec![t.taker_fee];
        if let Some(maker) = t.maker_fee {
            schedules.push(maker);
        }
        let spec = OrderSpec {
            quantity: qty.clone(),
            limit: limit_price.clone(),
            side: wire.side,
            least_fill: t.least_fill,
            price_tick: t.price_tick,
        };
        let Opt::Some { value: required } =
            binary_order_debit(&spec, &t.full_payout, &schedules, &t.balance_grid)
        else {
            return Err("no order partition bound".into());
        };
        let debit = amount(v, "worst_debit")?;
        let loss = amount(v, "worst_loss")?;
        if !debit.is_positive()
            || !loss.is_positive()
            || debit.compare(&required) == Cmp::Less
            || loss.compare(&required) == Cmp::Less
        {
            return Err("underfunded wire".into());
        }
        let rk = (o.to_owned(), a.to_owned(), id.clone());
        if i < spent {
            let r = view
                .open_reserves()
                .get(&rk)
                .ok_or("spent leg lacks active reserve")?;
            let seq = view.submission_cut(&rk).ok_or("prior WAL missing")?;
            if !view.liquidity_reservations().contains_key(&rk) {
                return Err("spent leg lacks depth binding".into());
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
        pending.entry((o, a)).or_default().push(debit);
        losses.push(loss);
        let mut routes = inventory
            .routes_for(o, &listing.agreement)
            .filter(|r| r.key.side == wire.side)
            .collect::<Vec<_>>();
        routes.sort_by(|x, y| {
            let order = match x.key.price.compare(&y.key.price) {
                Cmp::Equal => std::cmp::Ordering::Equal,
                Cmp::Less => std::cmp::Ordering::Less,
                Cmp::Greater => std::cmp::Ordering::Greater,
            };
            if buy {
                order
            } else {
                order.reverse()
            }
        });
        if !inventory.has_native_book(o, &listing.agreement)
            || inventory
                .obligations
                .iter()
                .any(|r| r.origin == o && r.listing == listing.agreement)
        {
            return Err("uncovered resource".into());
        }
        let mut left = qty;
        for r in routes {
            if left.is_zero()
                || (if buy {
                    r.key.price.compare(&limit_price) == Cmp::Greater
                } else {
                    r.key.price.compare(&limit_price) == Cmp::Less
                })
            {
                break;
            }
            if r.authoritative.cut >= key.cut || !r.records.iter().all(|s| prior(s, key.cut)) {
                return Err("changed mirrored resource".into());
            }
            let take = left.min(
                &inventory
                    .route_capacity(r.id)
                    .ok_or("missing route capacity")?
                    .capacity,
            );
            let Verdict::Established { checked } = remaining_commitment(&left, &take) else {
                return Err("route debit invalid".into());
            };
            left = checked;
            proposed.push(RouteUse {
                route_id: r.id,
                quantity: take,
            });
        }
    }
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
    for ((o, a), debits) in pending {
        if !matches!(
            view.check_funded(o, a, asset, &sum_postings(&debits)),
            Funded::Admits { .. }
        ) {
            return Err("remaining basket cash shortfall".into());
        }
    }
    if !matches!(
        view.check_loss_room(&m.legs[leg].origin, asset, &sum_postings(&losses)),
        Some(LossRoom::Within { .. })
    ) {
        return Err("remaining basket loss shortfall".into());
    }
    Ok(())
}
