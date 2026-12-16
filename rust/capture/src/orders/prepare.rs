//! Preparation is a read of the live ledger, never a reservation. All
//! members of a column share one validity check and one custody prefix.
use super::*;
use crate::decisions::grants::Shared;
use exact::name::Agreement;
use intake::execution::GrantReady;
use std::collections::BTreeSet;
use view::encoding::{decode_all, GrantTrigger};
use view::state::CustodyBinding;
use view::Exercise;

#[derive(serde::Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub(crate) enum Request {
    #[serde(rename = "prepare_grant")]
    Prepare { seq: u64, requests: Vec<Vec<u8>> },
}

pub(crate) struct Context {
    pub warmup: Arc<Warmup>,
    pub hosts: BTreeMap<String, String>,
    pub ledger: Ledger,
    pub sources: exercise::Sources,
    pub credentials: Arc<Credentials>,
    pub catalog: CatalogClient,
    pub stop: StopSignal,
}

pub(crate) struct Slot {
    pub(super) identity: intake::execution::ExerciseId,
    receipts: std::sync::Mutex<std::collections::HashSet<Seq>>,
    template: std::sync::Mutex<Arc<Exercise>>,
    pub(super) cancel: bool,
    pub(super) local: Local,
    pub(super) pin: Option<(String, view::Key)>,
    pub(super) market: exercise::Market,
    pub(super) wire: PreparedSubmission,
    pub(super) account: String,
    group: Arc<Group>,
}

struct Right {
    key: view::ReserveKey,
    column: u64,
    group: Arc<Group>,
    intent: PendingIntent,
}

/// All independently reachable alternatives share the same residual rights.
/// Each right is replaced by its own WAL intent, then by the folded ledger.
/// A venue rejection releases the intent and cannot rearm the spent right.
#[derive(Default)]
pub(crate) struct Rights(BTreeMap<(String, String), Vec<Right>>);

impl Rights {
    pub(super) fn remaining<'a>(
        &'a self,
        view: &'a View,
        origin: &str,
        account: &str,
        client: &'a str,
        overlay: &'a [PendingIntent],
        now: u64,
    ) -> impl Iterator<Item = &'a PendingIntent> + Clone {
        view.funding_owners(origin, account)
            .flat_map(|owner| self.0.get(owner).into_iter().flatten())
            .filter(move |right| {
                right.key.2 != client && right.group.valid.current() && now < right.group.expires
                    && view.submission_cut(&right.key).is_none()
                    && !overlay.iter().any(|wal| {
                        wal.origin == right.key.0 && wal.account == right.key.1
                            && wal.client_order_id == right.key.2
                    })
            })
            .map(|right| &right.intent)
    }

    fn check(&self, view: &View, slot: &Slot, now: clock::Stamp) -> Result<(), Refusal> {
        let wire = &slot.wire;
        let Some((decoded, debit, loss)) = &wire.decoded else { return Ok(()) };
        if wire.prepared.debit.compare(debit) == Cmp::Less || wire.prepared.loss.compare(loss) == Cmp::Less {
            return Err(Refusal::recorded(&slot.account, "declared_bound_below_wire_body"));
        }
        let account = &slot.account;
        let origin = &wire.origin;
        let asset = Asset::of(Scoped::of(b"asset", wire.asset.as_bytes()));
        let pending = self.remaining(view, origin, account, &wire.client_order_id, &[], now.monotonic_ns);
        check_pending_funding(view, origin, account, &asset, &wire.prepared.debit, pending.clone())?;
        check_order_account(view, origin, account, decoded, &utc_from_wall_ns(now.wall_ns), pending.clone())?;
        check_shard(view, origin, account, decoded, &asset, &wire.prepared.debit, pending)
    }

    fn bind(
        view: &View,
        mut prepared: Vec<Option<Arc<Slot>>>,
        mut result: GrantReady,
    ) -> (Vec<Option<Arc<Slot>>>, GrantReady, Arc<Self>) {
        result.through = view.cut_u64();
        let mut rights = Self::default();
        let mut failed = BTreeMap::new();
        let mut checked = BTreeSet::new();
        let column = |slot: &Slot| slot.identity.branch;
        for slot in prepared.iter().flatten() {
            let branch = column(slot);
            if checked.insert(branch) {
                if let Err(reason) = slot.check() {
                    failed.insert(branch, reason.to_owned());
                }
            }
            if failed.contains_key(&branch) {
                continue;
            }
            let wire = &slot.wire;
            let Some((decoded, _, _)) = &wire.decoded else { continue };
            let key = (wire.origin.clone(), slot.account.clone(), wire.client_order_id.clone());
            if view.submission_cut(&key).is_some() || view.has_client_order_id(&key.0, &key.1, &key.2) {
                failed.insert(column(slot), "duplicate_client_order_id".to_owned());
                continue;
            }
            rights.0.entry((key.0.clone(), key.1.clone())).or_default().push(Right {
                column: column(slot),
                group: slot.group.clone(),
                intent: PendingIntent {
                    seq: result.through, origin: key.0.clone(), account: key.1.clone(),
                    client_order_id: key.2.clone(),
                    asset: Asset::of(Scoped::of(b"asset", wire.asset.as_bytes())),
                    worst_debit: wire.prepared.debit.clone(),
                    listing_code: Some(decoded.listing_code.clone()),
                    position: decoded.position_commitment(), liquidity: None, released: false, acted: false,
                },
                key,
            });
        }
        for rows in rights.0.values_mut() {
            rows.retain(|right| !failed.contains_key(&right.column));
        }
        let now = clock::now();
        for slot in prepared.iter().flatten() {
            if failed.contains_key(&column(slot)) {
                continue;
            }
            if let Err(err) = rights.check(view, slot, now) {
                failed.insert(column(slot), err.reason);
            }
        }
        for rows in rights.0.values_mut() {
            rows.retain(|right| !failed.contains_key(&right.column));
        }
        for member in &mut prepared {
            let Some(slot) = member else { continue };
            if let Some(reason) = failed.get(&column(slot)) {
                result.failed.insert(slot.wire.client_order_id.clone(), reason.clone());
                *member = None;
            }
        }
        result.ready.retain(|id| !result.failed.contains_key(id));
        (prepared, result, Arc::new(rights))
    }
}

struct Evidence {
    binding: CustodyBinding,
    venue: Arc<CustodyBinding>,
    expires: u64,
    prepared_at: u64,
    until: Option<UtcInstant>,
}

impl Slot {
    /// Keep first-citation order for the tape. Capacity follows this
    /// template, independent of the size of previous publications.
    pub(super) fn pin_receipts(&self, reads: &[view::MarketRead], evidence: &mut Vec<Seq>) -> Result<(), &'static str> {
        let mut seen = self.receipts.try_lock().map_err(|_| "grant_in_use")?;
        seen.clear();
        seen.extend(evidence.iter().copied());
        for read in reads {
            let seq = Seq(read.cut.checked_sub(1).ok_or("invalid_market_publication")?);
            if seen.insert(seq) {
                evidence.push(seq);
            }
        }
        Ok(())
    }

    /// The template is allocated before publication. Bind it once and share
    /// that exact exercise through admission, retry and the durable audit.
    pub(super) fn exercise(&self, trigger: &GrantTrigger<'_>) -> Result<Arc<Exercise>, &'static str> {
        let now = self.group.check()?;
        let mut template = self.template.try_lock().map_err(|_| "grant_in_use")?;
        if template.request.deadline_monotonic_ns == 0 {
            if trigger.deadline <= now || trigger.deadline > self.wire.deadline_monotonic_ns {
                return Err("decision_order_expired_or_extended");
            }
            let first = Arc::get_mut(&mut template).ok_or("unbound_grant_shared")?;
            trigger.apply(first)?;
            if let Err(reason) = exercise::clocks(first, now) {
                GrantTrigger::reset(first);
                return Err(reason);
            }
        } else if !trigger.same_witness(&template) {
            return Err("grant_witness_changed");
        }
        Ok(Arc::clone(&template))
    }

    // The full request has passed both canonical commitments. It must
    // still agree with any earlier trigger bound to this same slot.
    pub(super) fn bind_full(&self, exercise: &Arc<Exercise>) -> Result<(), &'static str> {
        let mut template = self.template.try_lock().map_err(|_| "grant_in_use")?;
        if template.request.deadline_monotonic_ns == 0 {
            *template = Arc::clone(exercise);
        } else if *template != *exercise {
            return Err("grant_witness_changed");
        }
        Ok(())
    }

    pub(crate) fn check(&self) -> Result<(), &'static str> {
        self.group.check().map(|_| ())
    }
}

struct Group {
    valid: view::state::CustodyValidity,
    expires: u64,
    prepared_at: u64,
    until: Option<UtcInstant>,
}

impl Group {
    fn bind(rows: &[Evidence]) -> Self {
        let valid = CustodyBinding::subscribe(rows.iter().flat_map(|e| [&e.binding, &*e.venue]));
        let mut group = Self {
            valid,
            expires: rows[0].expires,
            prepared_at: rows[0].prepared_at,
            until: None,
        };
        for row in rows {
            group.expires = group.expires.min(row.expires);
            group.prepared_at = group.prepared_at.max(row.prepared_at);
            if let Some(end) = &row.until {
                earlier(&mut group.until, end);
            }
        }
        group
    }

    fn check(&self) -> Result<u64, &'static str> {
        if !self.valid.current() {
            return Err("custody_evidence_changed");
        }
        let now = clock::now();
        if now.monotonic_ns >= self.expires || now.wall_ns < self.prepared_at
            || self.until.as_ref().is_some_and(|end| utc_from_wall_ns(now.wall_ns).starts_at_or_after(end))
        {
            return Err("prepared_evidence_expired");
        }
        Ok(now.monotonic_ns)
    }
}

fn listings(view: &View, request: &OrderRequest) -> Result<Vec<Agreement>, &'static str> {
    match &request.act {
        Act::Cancel { .. } => Ok(Vec::new()),
        Act::Enter { listing, .. } => Ok(vec![listing.clone()]),
        Act::RfqQuote { listing, rfq_id, rfq_cut, observed, .. } => {
            let tender = view.open_rfqs().get(&(request.origin.clone(), rfq_id.clone()))
                .ok_or("unknown_rfq_id")?;
            if tender.cut != *rfq_cut || tender.stamp != *observed || tender.listing != *listing
                || tender.action != view::RfqAction::Created
            {
                return Err("rfq_evidence_changed");
            }
            let mut all = vec![listing.clone()];
            for leg in &tender.details.legs {
                all.push(leg.listing.clone().ok_or("unbound_rfq_leg")?);
            }
            Ok(all)
        }
    }
}

fn earlier(until: &mut Option<UtcInstant>, next: &UtcInstant) {
    if until.as_ref().is_none_or(|old| old.starts_at_or_after(next)) {
        *until = Some(next.clone());
    }
}

fn bind(
    folded: &view::Folded,
    exercise: &Exercise,
    expires: u64,
    local: &mut Local,
    failures: &BTreeMap<(String, view::Key), String>,
    venues: &mut BTreeMap<String, (Arc<CustodyBinding>, Option<UtcInstant>)>,
) -> Result<(PreparedSubmission, String, Evidence), String> {
    let view = &folded.view;
    let mut request = exercise.request.clone();
    request.deadline_monotonic_ns = expires;
    let origin = &request.origin;
    let now = clock::now();
    if now.monotonic_ns >= expires {
        return Err("decision_order_expired_or_extended".into());
    }
    local.wall_ns = now.wall_ns;
    local.monotonic_ns = now.monotonic_ns;
    let at = utc_from_wall_ns(now.wall_ns);
    let (_, _, account) = destination(view, origin, request.account.as_deref(), local, &at)
        .map_err(|err| err.reason)?;
    let targets = listings(view, &request)?;
    let (venue, mut until) = venues.entry(origin.clone()).or_insert_with(|| {
        let (binding, until) = view.bind_venue(origin, &at);
        (Arc::new(binding), until)
    }).clone();
    for listing in &targets {
        let key = view::scoped_key(listing.id());
        if let Some(reason) = failures.get(&(origin.clone(), key.clone())) {
            return Err(reason.clone());
        }
        if view.is_custody_only() && view.held_pin(&key).is_none_or(|pin| pin.origin != *origin) {
            return Err("custody_listing_unbound".into());
        }
        let code = std::str::from_utf8(listing.id().code()).map_err(|_| "listing_code_is_not_text")?;
        if !view.resolved_listing_by_code(origin, code).is_some_and(|l| l.agreement == *listing) {
            return Err("listing_not_declared".into());
        }
        if listing == &targets[0] {
            listing_trades(view, origin, listing)?;
            match view.scheduled_trading_close(listing) {
                view::ScheduledTradingClose::Declared(close) => earlier(&mut until, &close),
                view::ScheduledTradingClose::Conflicting(_) => return Err("conflicting_trading_close".into()),
                view::ScheduledTradingClose::Absent => {}
            }
        }
        if view.payout_fix(listing).is_some_and(|fix| fix.disputed) {
            return Err("disputed_settlement".into());
        }
    }
    let wire = prepare_request_bytes(folded, &request, local).map_err(|err| err.reason)?;
    let tender = match &request.act {
        Act::RfqQuote { rfq_id, .. } => Some(rfq_id.as_str()),
        Act::Enter { .. } | Act::Cancel { .. } => None,
    };
    let binding = view.bind_custody(origin, &account, &targets, tender);
    Ok((wire, account, Evidence { binding, venue, expires, prepared_at: now.wall_ns, until }))
}

/// Siblings execute together. Distinct alternatives may compete for the
/// same invitation until the first durable commitment across accounts.
#[derive(Default)]
pub(super) struct Invitations<'a>(BTreeSet<(u64, &'a str, &'a str)>);

impl<'a> Invitations<'a> {
    pub(super) fn claim(&mut self, view: &View, column: u64, request: &'a OrderRequest) -> Result<(), &'static str> {
        if let Act::RfqQuote { rfq_id, .. } = &request.act {
            if !self.0.insert((column, &request.origin, rfq_id))
                || view.solicitation_committed(&request.origin, rfq_id)
            {
                return Err("rfq_already_committed");
            }
        }
        Ok(())
    }
}

impl Context {
    pub(crate) fn prepare(
        &mut self,
        writer: &TapeWriter,
        grants: &Shared,
        Request::Prepare { seq, requests }: Request,
    ) -> Result<GrantReady, String> {
        let mut templates = Vec::with_capacity(requests.len());
        for bytes in &requests {
            let exercise: Exercise = decode_all(bytes).map_err(|_| "malformed_grant_template")?;
            let mut reset = exercise.clone();
            GrantTrigger::reset(&mut reset);
            if reset != exercise {
                return Err("invalid_grant_template".into());
            }
            templates.push(exercise);
        }
        // Hash the canonical templates off the publication/WAL lock.
        let bindings = grants.lock().map_err(|_| "decision_publication_lost")?.unprepared(seq)?;
        let expires = bindings.verify(&templates)?;
        self.warmup.request(&templates, &expires)?;
        let templates = Arc::new(templates);
        let scan = templates.clone();
        let missing = self.ledger.view_at(Seq(seq.checked_add(1).ok_or("invalid_decision_seq")?), move |v| {
            let mut missing = BTreeSet::new();
            if v.is_custody_only() {
                for template in scan.iter() {
                    let request = &template.request;
                    if let Ok(targets) = listings(v, request) {
                        for listing in targets {
                            let key = view::scoped_key(listing.id());
                            if v.held_pin(&key).is_none_or(|pin| pin.origin != request.origin) {
                                missing.insert((request.origin.clone(), key));
                            }
                        }
                    }
                }
            }
            missing
        }).map_err(|_| "custody_ledger_ended")?;
        let failures = pins::preload(missing, &mut self.catalog, writer, &self.ledger, &self.stop)?;
        let locals: Vec<_> = templates.iter().map(|exercise| {
            Local::deployment(&exercise.request.origin, &self.hosts, &self.credentials)
        }).collect();
        let work = templates.clone();
        let (through, split, bound) = self.ledger.now(move |folded| {
            folded.view.prune_custody_bindings();
            let mut venues = BTreeMap::new();
            let mut invitations = Invitations::default();
            let rows = work.iter().zip(expires).zip(locals).map(|((exercise, expiry), mut local)| {
                let column = exercise.request.decision.as_ref().ok_or("missing_decision_reference")?.alternative;
                invitations.claim(&folded.view, column, &exercise.request)?;
                let row = bind(folded, exercise, expiry, &mut local, &failures, &mut venues)?;
                Ok::<_, String>((row, local))
            }).collect::<Vec<_>>();
            (folded.view.cut_u64(), folded.market.is_apart(), rows)
        }).map_err(|_| "custody_ledger_ended")?;
        let mut result = GrantReady {
            binding: bindings.policy()?.clone(),
            seq, through, orders: u64::try_from(templates.len()).map_err(|_| "grant_count_overflow")?, ready: Vec::new(), failed: BTreeMap::new(),
        };
        let mut groups = BTreeMap::<u64, Vec<_>>::new();
        for (i, (template, row)) in templates.iter().zip(bound).enumerate() {
            let column = template.request.decision.as_ref().ok_or("missing_decision_reference")?.alternative;
            groups.entry(column).or_default().push((i, row));
        }
        let mut prepared = vec![None; templates.len()];
        for rows in groups.into_values() {
            let required = rows.len();
            let mut evidence = Vec::new();
            let mut members = Vec::new();
            for (i, row) in rows {
                match row {
                    Ok(((wire, account, binding), local)) => {
                        match self.sources.bind(&templates[i], split) {
                            Ok(market) => {
                                members.push((i, wire, account, market, local));
                                evidence.push(binding);
                            }
                            Err(reason) => {
                                result.failed.insert(templates[i].request.client_order_id.clone(), reason.into());
                            }
                        }
                    }
                    Err(reason) => {
                        result.failed.insert(templates[i].request.client_order_id.clone(), reason);
                    }
                }
            }
            let group = if members.len() == required {
                Ok(Arc::new(Group::bind(&evidence)))
            } else {
                Err("alternative_incomplete")
            };
            for (i, mut wire, account, market, local) in members {
                let template = templates[i].clone();
                let id = template.request.client_order_id.clone();
                let group = match &group {
                    Ok(group) => group.clone(),
                    Err(reason) => {
                        result.failed.insert(id, (*reason).into());
                        continue;
                    }
                };
                let identity = bindings.exercise_id(&id)?;
                let wal = &mut Arc::get_mut(&mut wire.prepared).ok_or("shared_unpublished_wire")?.wal;
                wal.extend_from_slice(br#","exercise_schema":"#);
                write_json_str(wal, EXERCISE_SCHEMA);
                wal.extend_from_slice(br#","exercise_id":"#);
                serde_json::to_writer(wal, &identity).map_err(|e| e.to_string())?;
                wire.grant = Some(Arc::new(GrantBytes::prepare(&template)));
                let slot = Arc::new(Slot {
                    identity,
                    receipts: std::sync::Mutex::new(std::collections::HashSet::with_capacity(template.reads.len())),
                    local,
                    pin: template.request.pin_target(),
                    cancel: matches!(template.request.act, Act::Cancel { .. }),
                    template: std::sync::Mutex::new(Arc::new(template)),
                    market,
                    wire,
                    account,
                    group,
                });
                result.ready.push(id);
                prepared[i] = Some(slot);
            }
        }
        // Only complete, market-bound alternatives enter the joint funding
        // check. The closure reads every predecessor intent durable at entry.
        let (prepared, result, rights) = self.ledger.now(move |folded| {
            Rights::bind(&folded.view, prepared, result)
        }).map_err(|_| "custody_ledger_ended")?;
        let mut current = grants.lock().map_err(|_| "decision_publication_lost")?;
        if !Arc::ptr_eq(&current.unprepared(seq)?, &bindings) {
            return Err("decision_superseded_or_consumed".into());
        }
        current.prepared = prepared;
        current.rights = Some(rights);

        Ok(result)
    }
}


#[cfg(test)]
pub(super) fn check_residual_handoff(view: &View, overlay: &[PendingIntent], now: u64) {
    let first = &overlay[0];
    let binding = view.bind_custody(&first.origin, &first.account, &[], None);
    let mut rights = Rights::default();
    for (i, intent) in overlay.iter().enumerate() {
        let key = (intent.origin.clone(), intent.account.clone(), intent.client_order_id.clone());
        let group = Arc::new(Group {
            valid: CustodyBinding::subscribe(std::iter::once(&binding)),
            expires: now + 1,
            prepared_at: 0,
            until: None,
        });
        rights.0.entry((key.0.clone(), key.1.clone())).or_default().push(Right {
            key, column: u64::try_from(i).unwrap(), group, intent: intent.clone(),
        });
    }
    let remaining = |client, pending, at| {
        rights.remaining(view, &first.origin, &first.account, client, pending, at)
    };
    for prefix in 0..=overlay.len() {
        let pending = &overlay[..prefix];
        let obligations = || pending.iter().chain(remaining("next", pending, now));
        assert_eq!(obligations().count(), overlay.len());
        let charge = |amount| check_pending_funding(
            view, &first.origin, &first.account, &first.asset, &Q::from_u64(amount), obligations(),
        );
        // 52 + 11 + 30 of 100, independent of the WAL watermark.
        assert!(charge(7).is_ok());
        assert!(matches!(charge(8), Err(err) if err.reason == "insufficient_buying_power"));
    }
    assert_eq!(remaining(&first.client_order_id, &[], now).count(), overlay.len() - 1);
    assert_eq!(remaining("next", &[], now + 1).count(), 0);
    let mut rejected = overlay.to_vec();
    rejected[0].released = true;
    assert_eq!(remaining("next", &rejected, now).count(), 0);
}
