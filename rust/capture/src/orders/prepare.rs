//! Publication installs the jointly checked rights as reservations. All
//! members of a column share one validity check and one custody prefix.
use super::*;
use crate::decisions::grants::Shared;
use exact::name::Agreement;
use intake::execution::GrantReady;
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use view::encoding::{decode_all, GrantTrigger};
use view::state::CustodyBinding;
use view::Exercise;

#[derive(serde::Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub(crate) enum Request {
    #[serde(rename = "prepare_grant")]
    Prepare {
        seq: u64,
        requests: Vec<Vec<u8>>,
        #[serde(default)]
        triggers: Option<Vec<Vec<u8>>>,
    },
}

pub(crate) struct Context {
    pub warmup: Arc<Warmup>,
    pub hosts: BTreeMap<String, String>,
    pub ledger: Ledger,
    pub sources: exercise::Sources,
    pub credentials: Arc<Credentials>,
    pub catalog: pins::PinSource,
    pub stop: StopSignal,
    pub reactor: Option<Arc<super::reactor::Handle>>,
}

impl Context {
    pub(crate) fn fork(&self) -> Self {
        Self {
            warmup: Arc::clone(&self.warmup),
            hosts: self.hosts.clone(),
            ledger: self.ledger.clone(),
            sources: self.sources.fork(),
            credentials: Arc::clone(&self.credentials),
            catalog: self.catalog.fork(),
            stop: self.stop.clone(),
            reactor: self.reactor.as_ref().map(Arc::clone),
        }
    }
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
    notify: Notify,
    pool: Option<Arc<Pool>>,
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
pub(crate) struct Rights(BTreeMap<Owner, BTreeMap<String, Right>>, AtomicU64);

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
            .flat_map(|owner| self.0.get(owner).into_iter().flat_map(BTreeMap::values))
            .filter(move |right| {
                self.1.fetch_add(1, Ordering::Relaxed);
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
        changes: &Arc<Changes>,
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
            rights.0.entry((key.0.clone(), key.1.clone())).or_default().insert(key.2.clone(), Right {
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
            rows.retain(|_, right| !failed.contains_key(&right.column));
        }
        let rights = Arc::new(rights);
        for slot in prepared.iter_mut().flatten() {
            if failed.contains_key(&column(slot)) {
                continue;
            }
            let slot = Arc::get_mut(slot).expect("unpublished reservation");
            if let Err(err) = slot.authorize(folded, &rights, false) {
                failed.insert(column(slot), err.reason);
            }
        }
        let mut rights = Arc::into_inner(rights).expect("only temporary admission references");
        for rows in rights.0.values_mut() {
            rows.retain(|_, right| !failed.contains_key(&right.column));
        }
        for member in &mut prepared {
            let Some(slot) = member else { continue };
            if let Some(reason) = failed.get(&column(slot)) {
                result.failed.insert(slot.wire.client_order_id.clone(), reason.clone());
                *member = None;
            }
        }
        Pool::install(&mut prepared, changes, result.seq);
        for slot in prepared.iter().flatten().filter(|slot| slot.pool.is_none()) {
            if let Some(proof) = &slot.wire.funding {
                proof.notify(&slot.notify);
            }
        }
        result.ready.retain(|id| !result.failed.contains_key(id));
        (prepared, result, Arc::new(rights))
    }
}

type Notify = Arc<dyn Fn() + Send + Sync>;
type Owner = (String, String);

#[derive(Default)]
pub(crate) struct Changes {
    pending: std::sync::Mutex<Pending>,
    pub(crate) work: Work,
    profile: std::sync::OnceLock<bool>,
    ready: AtomicBool,
}

#[derive(Default)]
struct Pending {
    pools: BTreeMap<(u64, usize), std::sync::Weak<Pool>>,
    slots: BTreeSet<(u64, usize)>,
}

#[derive(Default)]
pub(crate) struct Work {
    pub(crate) visited: AtomicU64,
    pub(crate) slots: AtomicU64,
    pub(crate) invalidated: AtomicU64,
    pub(crate) recomputed: AtomicU64,
    pub(crate) unchanged: AtomicU64,
    pub(crate) transferred: AtomicU64,
}

impl Changes {
    fn report(&self, cut: u64, rights: Option<&Rights>) {
        if *self.profile.get_or_init(|| std::env::var_os("SEMARB_DESK_PROFILE").is_some()) {
            let work = &self.work;
            let count = |n: &AtomicU64| n.load(Ordering::Relaxed);
            eprintln!("custody_work cut={cut} cumulative visited={} slots={} invalidated={} recomputed={} unchanged={} transferred={} publication_rights_visited={:?}",
                count(&work.visited), count(&work.slots), count(&work.invalidated),
                count(&work.recomputed), count(&work.unchanged), count(&work.transferred),
                rights.map(|r| count(&r.1)));
        }
    }

    fn slot(self: &Arc<Self>, seq: u64, index: usize) -> Notify {
        let changes = Arc::downgrade(self);
        Arc::new(move || {
            if let Some(changes) = changes.upgrade() {
                changes.pending.lock().expect("custody changes").slots.insert((seq, index));
                changes.ready.store(true, Ordering::Release);
            }
        })
    }

    // Only subscribers named by the receipt are touched. A certified
    // transfer does not acquire the publication lock or visit any sibling.
    pub(crate) fn advance(&self, view: &View, delta: &view::Transition) {
        if !self.ready.load(Ordering::Acquire) {
            return;
        }
        let pools = std::mem::take(&mut self.pending.lock().expect("custody changes").pools);
        for ((seq, _), weak) in pools {
            let Some(pool) = weak.upgrade() else { continue };
            self.work.visited.fetch_add(1, Ordering::Relaxed);
            if pool.advance(view, delta) {
                self.work.transferred.fetch_add(1, Ordering::Relaxed);
                self.work.unchanged.fetch_add(1, Ordering::Relaxed);
            } else {
                let mut pending = self.pending.lock().expect("custody changes");
                pending.slots.extend(pool.members.values().map(|member| (seq, member.index)));
            }
        }
    }
}

struct Member {
    index: usize,
    debit: Q,
    loss: Q,
    listing: Agreement,
    intent: view::OrderIntent,
}

struct Pool {
    owner: Owner,
    asset: Asset,
    members: BTreeMap<String, Member>,
    notify: Notify,
    state: std::sync::Mutex<Coverage>,
}

struct Coverage {
    proof: view::state::FundingRevision,
    remaining: Q,
    folded: BTreeSet<String>,
}

impl Pool {
    fn install(slots: &mut [Option<Arc<Slot>>], changes: &Arc<Changes>, seq: u64) {
        let mut components = BTreeMap::<Owner, Vec<usize>>::new();
        for (i, slot) in slots.iter().enumerate() {
            if let Some(slot) = slot {
                if !slot.cancel {
                    components.entry((slot.wire.origin.clone(), slot.account.clone())).or_default().push(i);
                }
            }
        }
        for (owner, indices) in components {
            let first = indices[0];
            let start = slots[first].as_ref().expect("bound slot");
            let Some(proof) = start.wire.funding.clone() else { continue };
            let asset = Asset::of(Scoped::of(b"asset", start.wire.asset.as_bytes()));
            let mut remaining = Q::zero();
            let mut members = BTreeMap::new();
            let mut pooled_indices = Vec::with_capacity(indices.len());
            for index in indices {
                let Some(slot) = slots[index].as_ref() else { continue };
                let wire = &slot.wire;
                let Some((decoded, _, _)) = wire.decoded.as_ref() else { continue };
                // Closing inventory and bilateral claims carry independent
                // obligations; keep them off the shared cash-transfer pool without
                // stripping standard sibling entries on the same account.
                if slot.authorization.as_ref().is_none_or(|a| a.owners.len() != 1)
                    || decoded.reduce_only
                    || wire.asset != start.wire.asset
                {
                    continue;
                }
                let template = slot.template.lock().expect("unpublished template");
                let Act::Enter { listing, intent, .. } = &template.request.act else { continue };
                remaining = remaining.add(&wire.prepared.debit);
                members.insert(
                    wire.client_order_id.clone(),
                    Member {
                        index,
                        debit: wire.prepared.debit.clone(),
                        loss: wire.prepared.loss.clone(),
                        listing: listing.clone(),
                        intent: *intent,
                    },
                );
                pooled_indices.push(index);
            }
            if members.is_empty() {
                continue;
            }
            let target = Arc::downgrade(changes);
            let pool = Arc::new_cyclic(|weak: &std::sync::Weak<Pool>| {
                let weak = weak.clone();
                let notify: Notify = Arc::new(move || {
                    if let Some(changes) = target.upgrade() {
                        changes.pending.lock().expect("custody changes").pools.insert((seq, first), weak.clone());
                        changes.ready.store(true, Ordering::Release);
                    }
                });
                proof.notify(&notify);
                Pool { owner, asset, members, notify,
                    state: std::sync::Mutex::new(Coverage { proof, remaining, folded: BTreeSet::new() }) }
            });
            for index in pooled_indices {
                let slot = Arc::get_mut(slots[index].as_mut().expect("bound slot")).expect("private slot");
                slot.pool = Some(pool.clone());
            }
        }
    }

    fn advance(&self, view: &View, delta: &view::Transition) -> bool {
        use view::{Event, Op};
        let (origin, account) = &self.owner;
        let mut submitted_members: Vec<&String> = Vec::new();
        for op in &delta.ops {
            match op {
                Op::Apply { event, .. } => match event {
                    Event::OrderSubmitted {
                        origin: ev_origin,
                        account: ev_account,
                        client_order_id,
                        ..
                    } => {
                        if ev_origin == origin && ev_account == account {
                            if let Some(member) = self.members.get(client_order_id) {
                                let k = (origin.clone(), account.clone(), client_order_id.clone());
                                let Some(held) = view.open_reserves().get(&k) else {
                                    return false;
                                };
                                if held.asset != self.asset
                                    || held.worst_debit != member.debit
                                    || held.original_debit != member.debit
                                    || held.worst_loss != member.loss
                                    || held.listing.as_ref() != Some(&member.listing)
                                    || held.order_intent != Some(member.intent)
                                    || held.terminal_filled_cut.is_some()
                                    || view.submission_cut(&k) != Some(delta.cut)
                                {
                                    return false;
                                }
                                if submitted_members.contains(&client_order_id) {
                                    return false;
                                }
                                submitted_members.push(client_order_id);
                            }
                        }
                    }
                    // Sibling dispatch outcomes (including rejections/cancels that free cash),
                    // order states (including post-only terminal rejects), fills, and balance or
                    // position attestations can all advance the pool's funding proof in O(1) as
                    // long as the exact kernel confirms remaining unsubmitted debits stay funded.
                    Event::OrderDispatched { .. }
                    | Event::OrderState { .. }
                    | Event::BalanceAttested { .. }
                    | Event::PositionAttested { .. }
                    | Event::Fill { .. }
                    | Event::CashPosting { .. }
                    | Event::AccountEvidence { .. }
                    | Event::PositionEvidence { .. }
                    | Event::BookSnapshot { .. }
                    | Event::BookUpdates { .. }
                    | Event::TradePrint { .. }
                    | Event::StreamTick { .. }
                    | Event::ClockReading { .. }
                    | Event::OfficialRelease { .. }
                    | Event::ForecastIssued { .. }
                    | Event::ListingDeclared { .. }
                    | Event::AgreementTerms { .. }
                    | Event::VenueTermDeclared(_)
                    | Event::RfqSignal { .. }
                    | Event::LifecycleSignal { .. }
                    | Event::SourceServed { .. }
                    | Event::SourceUnavailable { .. } => {}
                    Event::AccountTerms { .. }
                    | Event::AccountLifecycle { .. }
                    | Event::Determination { .. }
                    | Event::SettlementFinalized { .. }
                    | Event::AccountSourceServed { .. }
                    | Event::Maintenance { .. }
                    | Event::WordStated { .. } => return false,
                },
                Op::OrderEntered { .. }
                | Op::LiquidityReservation { .. }
                | Op::BindEntry { .. }
                | Op::OpenSet { .. }
                | Op::KeeperDelivery(_)
                | Op::Advance
                | Op::Observation(_)
                | Op::RetireSubscription { .. }
                | Op::RetireStreamBooks { .. }
                | Op::RetireSessionBooks
                | Op::DecisionReceipt { .. }
                | Op::HistoryRevision { .. }
                | Op::HistoryCoverage { .. }
                | Op::CatalogRetention { .. }
                | Op::PinListing { .. } => {}
                Op::DesignateAccount { .. }
                | Op::RetireKeeperStream { .. } => return false,
            }
        }
        let mut remaining = {
            let state = self.state.lock().expect("coverage");
            for id in &submitted_members {
                if state.folded.contains(*id) {
                    return false;
                }
            }
            state.remaining.clone()
        };
        for id in &submitted_members {
            let Some(member) = self.members.get(*id) else {
                return false;
            };
            remaining = remaining.sub(&member.debit);
        }
        if !matches!(
            view.check_funded(origin, account, &self.asset, &remaining),
            Funded::Admits { .. }
        ) || view.check_account_fills(origin, account).is_err()
        {
            return false;
        }
        let Some(proof) = view.funding_revision(origin, account) else {
            return false;
        };
        proof.notify(&self.notify);
        let mut state = self.state.lock().expect("coverage");
        state.proof = proof;
        state.remaining = remaining;
        for id in submitted_members {
            state.folded.insert(id.clone());
        }
        true
    }
}

/// Run on custody after invalidation, before answering reads. Only the
/// same unspent slot may receive a new proof. Keep its original trigger,
/// grant identity and expiry. Return false only to request a lock retry.
pub(crate) fn reconcile(folded: &view::Folded, grants: &Shared, changes: &Changes) -> bool {
    if !changes.ready.swap(false, Ordering::AcqRel) {
        return true;
    }
    let slots = {
        let mut pending = changes.pending.lock().expect("custody changes");
        if pending.slots.is_empty() {
            drop(pending);
            changes.report(folded.view.cut_u64(), None);
            return true;
        }
        let Ok(active) = grants.try_lock() else {
            changes.ready.store(true, Ordering::Release);
            return false;
        };
        let indices = std::mem::take(&mut pending.slots);
        indices.into_iter().filter_map(|(seq, i)| {
            let scope = active.scope_ref(seq)?;
            let rights = scope.rights.as_ref()?;
            if !scope.unspent(i) {
                return None;
            }
            let slot = scope.prepared.get(i)?.as_ref()?;
            Some((seq, i, Arc::clone(rights), Arc::clone(slot)))
        }).collect::<Vec<_>>()
    };
    let mut retry = false;
    let mut last_rights: Option<Arc<Rights>> = None;
    for (seq, i, rights, old) in slots {
        changes.work.visited.fetch_add(1, Ordering::Relaxed);
        changes.work.slots.fetch_add(1, Ordering::Relaxed);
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
            notify: Arc::clone(&old.notify),
            pool: None,
            authorization: None,
        };
        changes.work.recomputed.fetch_add(1, Ordering::Relaxed);
        if next.authorize(folded, &rights, true).is_err() || next.check().is_err() {
            changes.work.invalidated.fetch_add(1, Ordering::Relaxed);
            continue;
        }
        let Ok(mut active) = grants.try_lock() else {
            (old.notify)();
            retry = true;
            continue;
        };
        let blocked = match active.scope_ref(seq) {
            Some(scope) => active.intent_at_or_after(&scope.origins(), folded.view.cut_u64()),
            None => false,
        };
        if let Some(scope) = active.scope_mut(seq) {
            if scope.unspent(i)
                && scope.prepared[i].as_ref().is_some_and(|slot| Arc::ptr_eq(slot, &old))
            {
                if blocked {
                    (old.notify)();
                    continue;
                }
                changes.work.unchanged.fetch_add(1, Ordering::Relaxed);
                scope.prepared[i] = Some(Arc::new(next));
            }
        }
        last_rights = Some(rights);
    }
    changes.report(folded.view.cut_u64(), last_rights.as_deref());
    !retry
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
}

impl Slot {
    fn authorize(&mut self, folded: &view::Folded, rights: &Arc<Rights>, renewing: bool) -> Result<(), Refusal> {
        self.group.check().map_err(Refusal::reply)?;
        if let Some((origin, key)) = &self.pin {
            if folded.view.held_pin(key).is_none_or(|pin| pin.origin != *origin)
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
        if let Some(proof) = self.wire.funding.as_ref().filter(|_| renewing) {
            proof.notify(&self.notify);
        }
        let mut book = None;
        let admission = check_admission(folded, &[], &wire, &local, None,
            Some(&mut book))?;
        if admission.account != self.account || admission.cancel != self.cancel {
            return Err(Refusal::reply("prepared_account_changed"));
        }
        let owners = folded.view.funding_owners(&wire.origin, &self.account).cloned().collect();
        if !self.cancel && self.wire.funding.is_none() {
            return Err(Refusal::reply("balance_unproven"));
        }
        if let Some(depth) = &book {
            depth.notify(&self.notify);
        }
        let mut addresses = BTreeMap::new();
        if self.cancel && matches!(admission.endpoint.transport, OrderTransport::TwsProto) {
            let target = wire.cancel_client_order_id.as_deref()
                .or_else(|| extract_endpoint_id_param(&admission.endpoint, &wire.method, &wire.target))
                .ok_or_else(|| Refusal::reply("invalid_tws_cancel_order_id"))?;
            addresses = folded.view.cancellation_addresses(&wire.origin, &self.account, target);
        }
        self.authorization = Some(Authorization {
            admission, book, owners, addresses,
        });
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn compare_cold(&self, folded: &view::Folded, rights: Arc<Rights>) {
        let mut wire = self.wire.clone();
        let mut local = self.local.clone();
        let stamp = clock::now();
        local.monotonic_ns = stamp.monotonic_ns;
        local.wall_ns = stamp.wall_ns;
        wire.rights = Some(Arc::clone(&rights));
        let mut exercise = self.template.lock().unwrap().clone();
        Arc::make_mut(&mut exercise).request.deadline_monotonic_ns = wire.deadline_monotonic_ns;
        use view::encoding::Encoded;
        let mut checkpoint = Vec::new();
        folded.view.encode(&mut checkpoint);
        let restored = view::Folded {
            view: decode_all(&checkpoint).expect("cold custody checkpoint"),
            market: folded.market.clone(),
        };
        wire.funding = None;
        let cold = |pending: &[PendingIntent]| {
            check_admission(&restored, pending, &wire, &local, None, Some(&mut None))
        };
        let live = |pending: &[PendingIntent]| {
            self.activate(&exercise, Arc::clone(&rights), pending, folded.view.cut_u64(), &local, None)
        };
        let cut = folded.view.cut_u64();
        let expected = cold(&[]).unwrap();
        let (_, actual) = live(&[]).unwrap();
        assert_eq!(expected.account, actual.account);
        assert_eq!(expected.host, actual.host);
        assert_eq!(expected.cut, actual.cut);
        assert_eq!(expected.asset, actual.asset);
        assert!(expected.effective_debit == actual.effective_debit && expected.position == actual.position);
        // A direct WAL debit is outside the publication and cannot use
        // the proof even if its owner and listing match a reserved order.
        let asset = Asset::of(Scoped::of(b"asset", wire.asset.as_bytes()));
        let held = folded.view.account(&wire.origin, &self.account, &asset).unwrap();
        let pending = [PendingIntent {
            seq: cut, origin: wire.origin.clone(), account: self.account.clone(),
            client_order_id: "interleaved-direct".into(), asset,
            worst_debit: held.attested_available.clone().unwrap(), listing_code: actual.listing_code,
            position: None, liquidity: None, released: false, acted: false,
        }];
        assert!(matches!(cold(&pending), Err(err) if err.reason == "insufficient_buying_power"));
        assert!(matches!(live(&pending), Err(err) if err.reason == "unreserved_commitment"));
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
            if proof.owners.contains(&owner) && !rights.0.get(&owner)
                .and_then(|rows| rows.get(&intent.client_order_id)).is_some_and(|r| {
                    rights.1.fetch_add(1, Ordering::Relaxed);
                    r.intent.asset == intent.asset && r.intent.worst_debit == intent.worst_debit
                        && r.intent.listing_code == intent.listing_code && r.intent.position == intent.position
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
    pub(crate) fn check_dispatch(&self) -> Result<(), &'static str> {
        self.group.check().map(|_| ())
    }

    pub(crate) fn origin(&self) -> &str {
        &self.wire.origin
    }

    pub(crate) fn has_pool(&self) -> bool {
        self.pool.is_some()
    }

    pub(crate) fn check(&self) -> Result<(), &'static str> {
        self.group.check()?;
        let funded = match &self.pool {
            Some(pool) => pool.state.try_lock().map_err(|_| "reservation_advancing")?.proof.current(),
            None => self.wire.funding.as_ref().is_none_or(view::state::FundingRevision::current),
        };
        if !funded {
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

fn evidence(
    view: &View,
    request: &OrderRequest,
    account: &str,
    targets: &[Agreement],
    venue: Arc<CustodyBinding>,
    mut until: Option<UtcInstant>,
    prepared_at: u64,
) -> Result<Evidence, String> {
    if let Some(listing) = targets.first() {
        match view.scheduled_trading_close(listing) {
            view::ScheduledTradingClose::Declared(close) => earlier(&mut until, &close),
            view::ScheduledTradingClose::Conflicting(_) => return Err("conflicting_trading_close".into()),
            view::ScheduledTradingClose::Absent => {}
        }
    }
    let tender = match &request.act {
        Act::RfqQuote { rfq_id, .. } => Some(rfq_id.as_str()),
        Act::Enter { .. } | Act::Cancel { .. } => None,
    };
    let binding = view.bind_custody(&request.origin, account, targets, tender);
    Ok(Evidence { binding, venue, expires: request.deadline_monotonic_ns, prepared_at, until })
}

/// Direct submissions use the same feed and venue witnesses as grants.
/// The WAL transfers funding and private depth to the order itself. Only
/// the independent evidence and target image must remain live afterwards.
pub(super) struct Direct {
    group: Group,
    target: Option<(tape::shm::cells::PreparedBook, u64)>,
    depth: Option<view::liquidity::PreparedBook>,
}

impl Direct {
    pub(super) fn bind(
        view: &View,
        request: &OrderRequest,
        account: &str,
        wall_ns: u64,
        target: Option<(tape::shm::cells::PreparedBook, u64)>,
    ) -> Result<Self, String> {
        let at = utc_from_wall_ns(wall_ns);
        let targets = listings(view, request)?;
        let (venue, until) = view.bind_venue(&request.origin, &at);
        let row = evidence(view, request, account, &targets, Arc::new(venue), until, wall_ns)?;
        let depth = match &request.act {
            Act::Enter { listing, post_only: false, .. } => {
                if target.is_none() {
                    return Err("missing_market_cells".into());
                }
                Some(view::liquidity::PreparedBook::bind(view, &request.origin, listing, &at)?)
            }
            Act::Enter { .. } | Act::RfqQuote { .. } => None,
            Act::Cancel { .. } => return Err("unexpected_direct_cancel".into()),
        };
        Ok(Self { group: Group::bind(&[row]), target, depth })
    }

    pub(super) fn check(&self) -> Result<(), &'static str> {
        self.check_dispatch()?;
        if self.depth.as_ref().is_some_and(|book| !book.valid_at(&utc_from_wall_ns(clock::now().wall_ns))) {
            return Err("liquidity_binding_changed");
        }
        Ok(())
    }

    pub(crate) fn check_dispatch(&self) -> Result<(), &'static str> {
        self.group.check()?;
        if let Some((book, sequence)) = &self.target {
            book.verify_at(*sequence).map_err(|_| "market_book_changed")?;
        }
        Ok(())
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
    if let Some(sem) = &request.semantic {
        view.check_semantic_guard(sem, now.wall_ns)?;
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
    if let Some(sem_until) = request.semantic.as_ref().and_then(|s| s.valid_until_ns) {
        earlier(&mut until, &utc_from_wall_ns(sem_until));
    }
    for listing in &targets {
        let key = view::scoped_key(listing.id());
        if let Some(reason) = failures.get(&(origin.clone(), key.clone())) {
            return Err(reason.clone());
        }
        if view.held_pin(&key).is_none_or(|pin| pin.origin != *origin) {
            return Err("custody_listing_unbound".into());
        }
        let code = std::str::from_utf8(listing.id().code()).map_err(|_| "listing_code_is_not_text")?;
        if !view.resolved_listing_by_code(origin, code).is_some_and(|l| l.agreement == *listing) {
            return Err("listing_not_declared".into());
        }
        if listing == &targets[0] {
            listing_trades(view, origin, listing)?;
        }
        if view.payout_fix(listing).is_some_and(|fix| fix.disputed) {
            return Err("disputed_settlement".into());
        }
    }
    let wire = prepare_request_bytes(folded, &request, local).map_err(|err| err.reason)?;
    let row = evidence(view, &request, &account, &targets, venue, until, now.wall_ns)?;
    Ok((wire, account, row))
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
        Request::Prepare {
            seq,
            requests,
            triggers,
        }: Request,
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
        let (bindings, receipt) = grants.lock().map_err(|_| "decision_publication_lost")?.preparation(seq)?;
        let expires = bindings.verify(&templates)?;
        if let Some(receipt) = receipt {
            return Ok((*receipt).clone());
        }
        // Compile and prime EXEC's in-process guard policy before touching custody or WAL
        // so any malformed or stale trigger dependency fails closed without displacing the
        // currently serving policy.
        let mut exec_policy = match (self.reactor.is_some(), triggers.as_deref()) {
            (true, Some(encoded_deps)) => {
                let (cells_path, run_id, cells) = self
                    .sources
                    .cells_reader()
                    .map_err(str::to_owned)?;
                super::reactor::PreparedPolicy::compile(
                    &templates,
                    &expires,
                    encoded_deps,
                    cells,
                    cells_path,
                    run_id,
                )?
            }
            (true, None) | (false, Some(_) | None) => None,
        };
        self.warmup.request(&templates, &expires)?;
        let templates = Arc::new(templates);
        // Bind SHM market readers off custody before entering the single custody closure.
        let markets: Vec<Result<Arc<exercise::Market>, &'static str>> = templates
            .iter()
            .map(|t| self.sources.bind(t).map(Arc::new))
            .collect();
        let policy_binding = bindings.policy()?.clone();
        let identities: Vec<intake::execution::ExerciseId> = templates
            .iter()
            .map(|t| bindings.exercise_id(&t.request.client_order_id).map_err(str::to_owned))
            .collect::<Result<_, _>>()?;
        let order_count = u64::try_from(templates.len()).map_err(|_| "grant_count_overflow")?;
        let through_target = Seq(seq.checked_add(1).ok_or("invalid_decision_seq")?);
        type SingleHopBound = (Vec<Option<Arc<Slot>>>, GrantReady, Arc<Rights>);
        type SingleHopOutcome = Result<SingleHopBound, BTreeSet<(String, view::Key)>>;
        let run_single_hop = |failures: BTreeMap<(String, view::Key), String>,
                              allow_missing_preload: bool|
         -> Result<SingleHopOutcome, String> {
            let locals: Vec<_> = templates
                .iter()
                .map(|exercise| Local::deployment(&exercise.request.origin, &self.hosts, &self.credentials))
                .collect();
            let work = Arc::clone(&templates);
            let expires_local = expires.clone();
            let markets_local = markets.clone();
            let policy_local = policy_binding.clone();
            let identities_local = identities.clone();
            let changes = Arc::clone(&self.ledger.changes);
            self.ledger
                .ask(through_target, move |folded| {
                    if !folded.view.is_custody_only() {
                        return Err("split_custody_required".to_owned());
                    }
                    if !folded.market.is_apart() {
                        return Err("split_market_required".to_owned());
                    }
                    if allow_missing_preload {
                        let now_wall = clock::now().wall_ns;
                        let mut missing = BTreeSet::new();
                        for template in work.iter() {
                            let request = &template.request;
                            let sem_mismatch = request.semantic.as_ref().is_some_and(|sem| {
                                folded.view.check_semantic_guard(sem, now_wall)
                                    == Err("semantic_guard_declaration_changed")
                            });
                            if let Ok(targets) = listings(&folded.view, request) {
                                for listing in targets {
                                    let key = view::scoped_key(listing.id());
                                    if sem_mismatch
                                        || folded
                                            .view
                                            .held_pin(&key)
                                            .is_none_or(|pin| pin.origin != request.origin)
                                    {
                                        missing.insert((request.origin.clone(), key));
                                    }
                                }
                            }
                        }
                        if !missing.is_empty() {
                            return Ok(Err(missing));
                        }
                    }
                    folded.view.prune_custody_bindings();
                    let mut venues = BTreeMap::new();
                    let mut invitations = Invitations::default();
                    let through = folded.view.cut_u64();
                    let bound: Vec<_> = work
                        .iter()
                        .zip(expires_local)
                        .zip(locals)
                        .map(|((exercise, expiry), mut local)| {
                            let column = exercise
                                .request
                                .decision
                                .as_ref()
                                .ok_or("missing_decision_reference")?
                                .alternative;
                            invitations.claim(&folded.view, column, &exercise.request)?;
                            let row = bind(folded, exercise, expiry, &mut local, &failures, &mut venues)?;
                            Ok::<_, String>((row, local))
                        })
                        .collect();
                    let mut result = GrantReady {
                        binding: policy_local,
                        seq,
                        through,
                        orders: order_count,
                        ready: Vec::new(),
                        failed: BTreeMap::new(),
                    };
                    let mut groups = BTreeMap::<u64, Vec<_>>::new();
                    for (i, (template, row)) in work.iter().zip(bound).enumerate() {
                        let column = template
                            .request
                            .decision
                            .as_ref()
                            .ok_or("missing_decision_reference")?
                            .alternative;
                        groups.entry(column).or_default().push((i, row));
                    }
                    let mut prepared = vec![None; work.len()];
                    for rows in groups.into_values() {
                        let required = rows.len();
                        let mut evidence = Vec::new();
                        let mut members = Vec::new();
                        for (i, row) in rows {
                            match row {
                                Ok(((wire, account, binding), local)) => match &markets_local[i] {
                                    Ok(market) => {
                                        members.push((i, wire, account, Arc::clone(market), local));
                                        evidence.push(binding);
                                    }
                                    Err(reason) => {
                                        result.failed.insert(
                                            work[i].request.client_order_id.clone(),
                                            (*reason).into(),
                                        );
                                    }
                                },
                                Err(reason) => {
                                    result
                                        .failed
                                        .insert(work[i].request.client_order_id.clone(), reason);
                                }
                            }
                        }
                        let group = if members.len() == required {
                            Ok(Arc::new(Group::bind(&evidence)))
                        } else {
                            Err("alternative_incomplete")
                        };
                        for (i, mut wire, account, market, local) in members {
                            let template = work[i].clone();
                            let id = template.request.client_order_id.clone();
                            let group = match &group {
                                Ok(group) => group.clone(),
                                Err(reason) => {
                                    result.failed.insert(id, (*reason).into());
                                    continue;
                                }
                            };
                            let identity = identities_local[i];
                            let wal = &mut Arc::get_mut(&mut wire.prepared)
                                .ok_or("shared_unpublished_wire")?
                                .wal;
                            wal.extend_from_slice(br#","exercise_schema":"#);
                            write_json_str(wal, EXERCISE_SCHEMA);
                            wal.extend_from_slice(br#","exercise_id":"#);
                            serde_json::to_writer(wal, &identity).map_err(|e| e.to_string())?;
                            wire.grant = Some(Arc::new(GrantBytes::prepare(&template)));
                            let slot = Arc::new(Slot {
                                identity,
                                notify: changes.slot(seq, i),
                                pool: None,
                                authorization: None,
                                receipts: std::sync::Mutex::new(
                                    std::collections::HashSet::with_capacity(template.reads.len()),
                                ),
                                local,
                                pin: template.request.pin_target(),
                                cancel: matches!(template.request.act, Act::Cancel { .. }),
                                template: Arc::new(std::sync::Mutex::new(Arc::new(template))),
                                market,
                                wire,
                                account,
                                group,
                            });
                            result.ready.push(id);
                            prepared[i] = Some(slot);
                        }
                    }
                    // Single custody closure: bind rights and install shared pools immediately.
                    Ok(Ok(Rights::bind(folded, prepared, result, &changes)))
                })
                .map_err(|_| "custody_ledger_ended".to_owned())?
                .wait()
                .map_err(|_| "custody_ledger_ended".to_owned())?
        };
        let (prepared, result, rights) = match run_single_hop(BTreeMap::new(), true)? {
            Ok(bound) => bound,
            Err(missing) => {
                let failures =
                    pins::preload(missing, &mut self.catalog, writer, &self.ledger, &self.stop)?;
                match run_single_hop(failures, false)? {
                    Ok(bound) => bound,
                    Err(_) => return Err("unexpected_missing_pins_after_preload".into()),
                }
            }
        };
        if result.ready.is_empty() {
            // Every order of the decision was refused. State each one's own reason.
            let reasons = serde_json::to_string(&result.failed).map_err(|e| e.to_string())?;
            return Err(format!("no_executable_grant:{reasons}"));
        }
        if let Some(policy) = exec_policy.as_mut() {
            policy.withdraw_failed(&templates, &result.failed)?;
        }
        let activation = result.activation()?;
        let receipt = Arc::new(result.clone());
        let next_origins: BTreeSet<String> = prepared
            .iter()
            .flatten()
            .map(|slot| slot.wire.origin.clone())
            .collect();
        let _switch = grants.switch.lock().map_err(|_| "decision_publication_lost")?;
        let mut current = grants.lock().map_err(|_| "decision_publication_lost")?;
        current.verify_switch(&bindings, &result)?;
        for slot in prepared.iter().flatten() {
            slot.check()?;
        }
        writer.append_durable_with_deps(activation, &[Seq(seq)]).map_err(|err| {
            self.stop.trigger("activation_wal_failed");
            err.to_string()
        })?;
        let (prior, superseded_seqs) =
            current.activate_with_origins(receipt, Some(next_origins))?;
        current.prepared = prepared;
        current.rights = Some(rights);
        drop(current);
        drop(prior);
        if let Some(reactor) = self.reactor.as_ref() {
            match exec_policy {
                Some(policy) => reactor.activate_scoped(seq, policy, &superseded_seqs)?,
                None => reactor.disarm_seqs(&superseded_seqs),
            }
        }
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
        rights.0.entry((key.0.clone(), key.1.clone())).or_default().insert(key.2.clone(), Right {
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
