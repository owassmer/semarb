//! Publication installs the jointly checked rights as reservations. All
//! members of a column share one validity check and one custody prefix.
use super::*;
use crate::decisions::grants::Shared;
use exact::name::Agreement;
use intake::execution::GrantReady;
use std::collections::BTreeSet;
use std::sync::atomic::AtomicBool;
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
    template: Arc<std::sync::Mutex<Arc<Exercise>>>,
    pub(super) cancel: bool,
    pub(super) local: Local,
    pub(super) pin: Option<(String, view::Key)>,
    pub(super) market: Arc<exercise::Market>,
    pub(super) wire: PreparedSubmission,
    pub(super) account: String,
    authorization: Option<Authorization>,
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

    fn bind(
        folded: &view::Folded,
        mut prepared: Vec<Option<Arc<Slot>>>,
        mut result: GrantReady,
        dirty: &Arc<AtomicBool>,
    ) -> (Vec<Option<Arc<Slot>>>, GrantReady, Arc<Self>) {
        let view = &folded.view;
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
        let rights = Arc::new(rights);
        for slot in prepared.iter_mut().flatten() {
            if failed.contains_key(&column(slot)) {
                continue;
            }
            let slot = Arc::get_mut(slot).expect("unpublished reservation");
            if let Err(err) = slot.authorize(folded, &rights, dirty) {
                failed.insert(column(slot), err.reason);
            }
        }
        let mut rights = Arc::into_inner(rights).expect("only temporary admission references");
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

/// Run on custody after invalidation, before answering reads. Only the
/// same unspent slot may receive a new proof. Keep its original trigger,
/// grant identity and expiry. Return false only to request a lock retry.
pub(crate) fn reconcile(folded: &view::Folded, grants: &Shared, dirty: &Arc<AtomicBool>) -> bool {
    let (rights, slots) = {
        let Ok(active) = grants.try_lock() else { return false };
        let Some(rights) = active.rights.as_ref() else { return true };
        let slots = active.prepared.iter().enumerate().filter_map(|(i, slot)| {
            let slot = slot.as_ref()?;
            active.unspent(i).then(|| (i, Arc::clone(slot)))
        }).collect::<Vec<_>>();
        (Arc::clone(rights), slots)
    };
    for (i, old) in slots {
        if old.group.check().is_err() || old.check().is_ok() {
            continue;
        }
        let mut next = Slot {
            identity: old.identity,
            receipts: std::sync::Mutex::default(),
            template: Arc::clone(&old.template),
            cancel: old.cancel,
            local: old.local.clone(),
            pin: old.pin.clone(),
            market: Arc::clone(&old.market),
            wire: old.wire.clone(),
            account: old.account.clone(),
            group: Arc::clone(&old.group),
            authorization: None,
        };
        if next.authorize(folded, &rights, dirty).is_err() || next.check().is_err() {
            continue;
        }
        let Ok(mut active) = grants.try_lock() else { return false };
        if active.unspent(i)
            && active.prepared[i].as_ref().is_some_and(|slot| Arc::ptr_eq(slot, &old))
        {
            if active.last_direct_intent.is_some_and(|seq| seq.0 >= folded.view.cut_u64()) {
                // This durable intent will wake the lane, even if it belongs
                // to a different pool and never touches this proof again.
                dirty.store(true, std::sync::atomic::Ordering::Release);
                return true;
            }
            active.prepared[i] = Some(Arc::new(next));
        }
    }
    true
}

struct Evidence {
    binding: CustodyBinding,
    venue: Arc<CustodyBinding>,
    expires: u64,
    prepared_at: u64,
    until: Option<UtcInstant>,
}

struct Authorization {
    admission: Admitted,
    book: Option<intake::liquidity::PreparedBook>,
    owners: BTreeSet<(String, String)>,
    addresses: BTreeMap<String, String>,
    split: bool,
}

impl Slot {
    fn authorize(&mut self, folded: &view::Folded, rights: &Arc<Rights>, dirty: &Arc<AtomicBool>) -> Result<(), Refusal> {
        self.group.check().map_err(Refusal::reply)?;
        if let Some((origin, key)) = &self.pin {
            if folded.view.is_custody_only()
                && folded.view.held_pin(key).is_none_or(|pin| pin.origin != *origin)
            {
                return Err(Refusal::reply("custody_listing_unbound"));
            }
        }
        let mut wire = self.wire.clone();
        wire.rights = Some(Arc::clone(rights));
        let stamp = clock::now();
        let mut local = self.local.clone();
        local.wall_ns = stamp.wall_ns;
        local.monotonic_ns = stamp.monotonic_ns;
        self.wire.funding = folded.view.funding_revision(&wire.origin, &self.account);
        if let Some(proof) = &self.wire.funding {
            proof.on_invalidate(dirty);
        }
        let mut book = None;
        let admission = check_admission(folded, &[], &wire, &local, None,
            folded.market.is_apart().then_some(&mut book))?;
        if admission.account != self.account || admission.cancel != self.cancel {
            return Err(Refusal::reply("prepared_account_changed"));
        }
        let owners = folded.view.funding_owners(&wire.origin, &self.account).cloned().collect();
        if !self.cancel && self.wire.funding.is_none() {
            return Err(Refusal::reply("balance_unproven"));
        }
        if let Some(depth) = &book {
            depth.on_invalidate(dirty);
        }
        let mut addresses = BTreeMap::new();
        if self.cancel && matches!(admission.endpoint.transport, OrderTransport::TwsProto) {
            let target = wire.cancel_client_order_id.as_deref()
                .or_else(|| extract_endpoint_id_param(&admission.endpoint, &wire.method, &wire.target))
                .ok_or_else(|| Refusal::reply("invalid_tws_cancel_order_id"))?;
            addresses = folded.view.cancellation_addresses(&wire.origin, &self.account, target);
        }
        self.authorization = Some(Authorization {
            admission, book, owners, addresses, split: folded.market.is_apart(),
        });
        Ok(())
    }

    pub(super) fn local_exercise(&self) -> bool {
        self.authorization.as_ref().is_some_and(|proof| proof.split)
    }

    pub(super) fn activate(
        &self,
        exercise: &Arc<Exercise>,
        rights: Arc<Rights>,
        pending: &[PendingIntent],
        last_cut: u64,
        local: &Local,
        cell: Option<(u32, &tape::shm::cells::CellRead)>,
    ) -> Result<(HandledSubmission, Admitted), Refusal> {
        self.check().map_err(Refusal::reply)?;
        let proof = self.authorization.as_ref().ok_or_else(|| Refusal::reply("grant_not_prepared"))?;
        let mut admitted = proof.admission.clone();
        // A live witness certifies unchanged inputs through every
        // intervening custody cut. Exclude guard jumps beyond the fold.
        admitted.cut = admitted.cut.max(last_cut);
        if self.cancel && matches!(admitted.endpoint.transport, OrderTransport::TwsProto) {
            admitted.broker_cancel = local.sessions.get(&admitted.host).map(|(_, client)| {
                proof.addresses.get(&client.to_string()).cloned()
            });
        }
        let mut wire = self.wire.clone();
        let deadline = exercise.request.deadline_monotonic_ns;
        admitted.remaining_ns = deadline.checked_sub(local.monotonic_ns)
            .filter(|left| *left > 0).ok_or_else(|| Refusal::reply("deadline_expired"))?;
        admitted.deadline_monotonic_ns = deadline;
        wire.deadline_monotonic_ns = deadline;
        wire.authorized = Some(Arc::clone(exercise));
        let mut extra = Vec::new();
        for intent in pending.iter().filter(|p| p.seq >= admitted.cut) {
            let owner = (intent.origin.clone(), intent.account.clone());
            if owner.0 == wire.origin && owner.1 == self.account && intent.client_order_id == wire.client_order_id {
                return Err(Refusal::reply("duplicate_client_order_id"));
            }
            if intent.released {
                continue;
            }
            // The publication already charged each sibling. Any other debit
            // against this collateral component supersedes the proof.
            if proof.owners.contains(&owner) && !rights.0.get(&owner).is_some_and(|rows| {
                rows.iter().any(|r| r.key.2 == intent.client_order_id
                    && r.intent.asset == intent.asset && r.intent.worst_debit == intent.worst_debit
                    && r.intent.listing_code == intent.listing_code && r.intent.position == intent.position)
            }) {
                return Err(Refusal::reply("unreserved_commitment"));
            }
            if let Some(reservation) = &intent.liquidity {
                if intent.origin == wire.origin && reservation.solicitation.is_some()
                    && admitted.liquidity.as_ref().is_some_and(|l| l.reservation.solicitation == reservation.solicitation)
                {
                    return Err(Refusal::reply("rfq_already_committed"));
                }
                extra.push(((owner.0, owner.1, intent.client_order_id.clone()), reservation));
            }
        }
        if let Some(book) = &proof.book {
            let (slot, image) = cell.ok_or_else(|| Refusal::reply("market_target_mismatch"))?;
            let decoded = &wire.decoded.as_ref().ok_or_else(|| Refusal::reply("missing_order_body"))?.0;
            let (liquidity, witness) = book.exercise(decoded, slot, image,
                &utc_from_wall_ns(local.wall_ns), &extra).map_err(Refusal::reply)?;
            admitted.liquidity = Some(liquidity);
            admitted.cell_witness = witness;
        }
        if let Some(checked) = &mut admitted.liquidity {
            checked.reservation.cut = checked.reservation.cut.max(admitted.cut);
        }
        wire.rights = Some(rights);
        Ok((HandledSubmission::Prepared(wire), admitted))
    }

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

    // Funding has already moved to the durable intent. Folding our own
    // debit invalidates the former proof and must not revoke that intent.
    pub(super) fn check_dispatch(&self) -> Result<(), &'static str> {
        self.group.check().map(|_| ())
    }

    pub(crate) fn check(&self) -> Result<(), &'static str> {
        self.group.check()?;
        // Unsplit orders always repeat admission against the live ledger
        // and outstanding WAL. Their commit fence uses that fresh proof.
        if !self.local_exercise() {
            return Ok(());
        }
        if self.wire.funding.as_ref().is_some_and(|proof| !proof.current()) {
            return Err("funding_changed_before_commit");
        }
        if let Some(book) = self.authorization.as_ref().and_then(|proof| proof.book.as_ref()) {
            if !book.current() || !book.valid_at(&utc_from_wall_ns(clock::now().wall_ns)) {
                return Err("liquidity_binding_changed");
            }
        }
        Ok(())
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
                    authorization: None,
                    receipts: std::sync::Mutex::new(std::collections::HashSet::with_capacity(template.reads.len())),
                    local,
                    pin: template.request.pin_target(),
                    cancel: matches!(template.request.act, Act::Cancel { .. }),
                    template: Arc::new(std::sync::Mutex::new(Arc::new(template))),
                    market: Arc::new(market),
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
        let dirty = Arc::clone(&self.ledger.dirty);
        let (prepared, result, rights) = self.ledger.now(move |folded| {
            Rights::bind(folded, prepared, result, &dirty)
        }).map_err(|_| "custody_ledger_ended")?;
        let mut current = grants.lock().map_err(|_| "decision_publication_lost")?;
        if !Arc::ptr_eq(&current.unprepared(seq)?, &bindings) {
            return Err("decision_superseded_or_consumed".into());
        }
        if current.last_direct_intent.is_some_and(|intent| intent.0 >= result.through) {
            return Err("direct_reservation_after_proof".into());
        }
        for slot in prepared.iter().flatten() {
            slot.check()?;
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
