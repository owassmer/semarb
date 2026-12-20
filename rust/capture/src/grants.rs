//! Direct in-process decision publication, one-shot typed order authorization, and canonical
//! permanent-record tape chain verification for ONE-`View` execution and cold `Auditor` replay.
//!
//! Replaces the retired cross-process `decisions.rs` Unix socket, `prepare_grant` RPC, and
//! `/dev/shm` `CellsReader` ceremony with one typed in-process grant ledger verified identically
//! on live emission and cold tape audit.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

use serde::{Deserialize, Serialize};
use tape::blob::{digest_hex, sha256_bytes};
use tape::record::{Envelope, Record, Seq, ECONOMIC_INLINE_SCHEMA};
use tape::store::{TapeReader, TapeWriter};
use view::encoding::Encoded as _;
use view::{Event, GuardSource, Market, Op, OrderRequest, QuoteGuard, Transition};

/// Exact canonical SHA-256 of an [`OrderRequest`] with mutable transport deadline normalized to 0.
pub fn canonical_request_hash(request: &OrderRequest) -> [u8; 32] {
    let mut canonical = request.clone();
    canonical.deadline_monotonic_ns = 0;
    let mut bytes = Vec::new();
    canonical.encode(&mut bytes);
    sha256_bytes(&bytes)
}

/// One typed, one-shot order grant committed inside a `Record::EconomicDecision`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GrantEntry {
    pub cut: u64,
    pub menu: [u8; 32],
    pub chain: [u8; 32],
    pub alternative: u64,
    pub origin: String,
    pub client_order_id: String,
    pub request_sha256: [u8; 32],
    pub expires_monotonic_ns: u64,
}

impl GrantEntry {
    pub fn from_request(request: &OrderRequest, chain: [u8; 32]) -> Result<Self, String> {
        let cited = request
            .decision
            .as_ref()
            .ok_or_else(|| "order_request_missing_decision_ref".to_owned())?;
        if cited.chain != chain {
            return Err("decision_chain_mismatch".to_owned());
        }
        let expires_monotonic_ns = if request.deadline_monotonic_ns > 0 {
            request.deadline_monotonic_ns
        } else {
            u64::MAX
        };
        Ok(Self {
            cut: cited.cut,
            menu: cited.menu,
            chain,
            alternative: cited.alternative,
            origin: request.origin.clone(),
            client_order_id: request.client_order_id.clone(),
            request_sha256: canonical_request_hash(request),
            expires_monotonic_ns,
        })
    }

    fn verify(&self, request: &OrderRequest, now_monotonic_ns: u64) -> Result<(), &'static str> {
        let cited = request
            .decision
            .as_ref()
            .ok_or("missing_decision_reference")?;
        if self.cut != cited.cut
            || self.menu != cited.menu
            || self.chain != cited.chain
            || self.alternative != cited.alternative
        {
            return Err("decision_reference_mismatch");
        }
        if now_monotonic_ns > self.expires_monotonic_ns
            || request.deadline_monotonic_ns > self.expires_monotonic_ns
        {
            return Err("decision_order_expired_or_extended");
        }
        if canonical_request_hash(request) != self.request_sha256 {
            return Err("decision_order_changed");
        }
        Ok(())
    }
}

#[derive(Default)]
struct ScopeGrants {
    origins: BTreeSet<String>,
    entries: BTreeMap<String, GrantEntry>,
}

/// Per-scope live one-shot grant ledger shared between `OneViewContext` and `order-boundary`,
/// and reconstructed identically by `Auditor` from `Record::EconomicDecision` on tape.
#[derive(Default)]
pub struct AuthorizedGrants {
    scopes: BTreeMap<String, ScopeGrants>,
}

pub type SharedGrants = Arc<Mutex<AuthorizedGrants>>;

impl AuthorizedGrants {
    /// Atomically replace grants for `scope_key` and any prior scope whose origins overlap
    /// `origins`, leaving disjoint-origin scopes independently live.
    pub fn replace_scope(
        &mut self,
        scope_key: String,
        origins: BTreeSet<String>,
        entries: Vec<GrantEntry>,
    ) {
        if origins.is_empty() {
            self.scopes.remove(&scope_key);
        } else {
            self.scopes.retain(|key, existing| {
                key != &scope_key && existing.origins.is_disjoint(&origins)
            });
        }
        if !entries.is_empty() {
            let mut map = BTreeMap::new();
            for entry in entries {
                map.insert(entry.client_order_id.clone(), entry);
            }
            self.scopes.insert(scope_key, ScopeGrants { origins, entries: map });
        }
    }

    /// Whether any active grant scope currently names `client_order_id`.
    pub fn names(&self, client_order_id: &str) -> bool {
        self.scopes
            .values()
            .any(|scope| scope.entries.contains_key(client_order_id))
    }

    /// Consume the one-shot grant for `request`, failing closed on unknown, expired, altered,
    /// or already-spent orders.
    pub fn consume(
        &mut self,
        request: &OrderRequest,
        now_monotonic_ns: u64,
    ) -> Result<(), &'static str> {
        let mut found_scope: Option<String> = None;
        for (scope_key, scope) in &self.scopes {
            if let Some(entry) = scope.entries.get(&request.client_order_id) {
                entry.verify(request, now_monotonic_ns)?;
                found_scope = Some(scope_key.clone());
                break;
            }
        }
        let Some(scope_key) = found_scope else {
            return Err("unrecorded_decision_order");
        };
        if let Some(scope) = self.scopes.get_mut(&scope_key) {
            scope.entries.remove(&request.client_order_id);
            if scope.entries.is_empty() {
                self.scopes.remove(&scope_key);
            }
        }
        Ok(())
    }

    /// Reconstruct exact grant state from a recorded `Record::EconomicDecision` during cold audit.
    pub fn apply_recorded(&mut self, record: &Record) -> Result<(), String> {
        let Record::EconomicDecision {
            schema: ECONOMIC_INLINE_SCHEMA,
            payload,
            ..
        } = record
        else {
            return Ok(());
        };
        #[derive(Deserialize)]
        struct RecordedGrants {
            #[serde(default)]
            scope_key: String,
            #[serde(default)]
            scope_origins: BTreeSet<String>,
            #[serde(default)]
            authorizations: Vec<GrantEntry>,
        }
        let parsed: RecordedGrants = serde_json::from_slice(payload)
            .map_err(|err| format!("decode recorded decision grants: {err}"))?;
        let mut origins = parsed.scope_origins;
        for entry in &parsed.authorizations {
            origins.insert(entry.origin.clone());
        }
        self.replace_scope(parsed.scope_key, origins, parsed.authorizations);
        Ok(())
    }
}

/// Build-independent permanent-record tape chain cursor (`crate::applier::step_chain`), with
/// zero duplicate `View` and surviving rolling `seg_*.zst` pruning.
type TapeChainCursor = (TapeReader, [u8; 32], Option<Envelope>, u64);

#[derive(Default)]
pub struct TapeChain {
    cursor: Option<TapeChainCursor>,
}

impl TapeChain {
    pub fn at(
        &mut self,
        dir: &Path,
        archive: Option<&Path>,
        cut: u64,
    ) -> Result<[u8; 32], String> {
        let rewind = self
            .cursor
            .as_ref()
            .is_some_and(|(_, _, _, through)| *through > cut);
        let current = if rewind { None } else { self.cursor.take() };
        let (mut reader, mut chain, mut peeked, mut through) = match current {
            Some(state) => state,
            None => {
                let reader = TapeReader::open_at_permanent_with_archive(dir, archive, Seq(0))
                    .map_err(|e| format!("open tape chain for cut {cut}: {e}"))?;
                (reader, [0u8; 32], None, 0u64)
            }
        };
        let mut saw_at_or_after = false;
        while through < cut {
            let env = match peeked.take() {
                Some(env) => env,
                None => {
                    let at = reader.next_seq();
                    match reader
                        .read_next()
                        .map_err(|e| format!("read tape chain at {at:?}: {e}"))?
                    {
                        Some(env) => env,
                        None => break,
                    }
                }
            };
            if env.seq.0 >= cut {
                saw_at_or_after = true;
                peeked = Some(env);
                break;
            }
            let at = env.seq;
            chain = crate::applier::step_chain(&chain, &env)?;
            through = at.0 + 1;
        }
        if !saw_at_or_after && through < cut {
            let target = cut.checked_sub(1).ok_or("invalid zero cut")?;
            let mut probe = match archive {
                Some(path) => TapeReader::open_with_archive(dir, path),
                None => TapeReader::open_at(dir, Seq(target)),
            }
            .map_err(|e| format!("probe tape end before decision cut {cut}: {e}"))?;
            let found = if archive.is_some() {
                let mut ok = false;
                while let Some(env) = probe
                    .read_next()
                    .map_err(|e| format!("probe archive before decision cut {cut}: {e}"))?
                {
                    if env.seq.0 >= target {
                        ok = true;
                        break;
                    }
                }
                ok
            } else {
                probe
                    .read_next()
                    .map_err(|e| format!("probe tape at seq {target}: {e}"))?
                    .is_some_and(|env| env.seq.0 >= target)
            };
            if !found {
                return Err(format!(
                    "tape ends at {:?} before decision cut {cut}",
                    Seq(through)
                ));
            }
        }
        through = through.max(cut);
        if !rewind {
            self.cursor = Some((reader, chain, peeked, through));
        }
        Ok(chain)
    }
}

/// Authoritative in-process decision publisher: commits ONE durable `Record::EconomicDecision`
/// carrying the exact permanent-record `chain` supplied by the ONE canonical fold, and installs
/// typed one-shot grants directly in memory (zero disk chain re-read on live emission, zero JSON
/// re-parsing, zero `prepare_grant` RPC, zero SHM `Cells`).
pub struct DecisionBook {
    pub grants: SharedGrants,
}

impl Default for DecisionBook {
    fn default() -> Self {
        Self::new()
    }
}

impl DecisionBook {
    pub fn new() -> Self {
        Self {
            grants: SharedGrants::default(),
        }
    }

    /// Record a certified decision durably on `writer` using the fold's authoritative permanent
    /// `chain` at `cut` and activate its typed one-shot grants directly in memory.
    ///
    /// Both immediate active requests and armed conditional-branch requests belong in `requests`
    /// so every authorized order carries an identical auditable grant; only active orders are
    /// dispatched immediately, while conditional-branch orders await their live market trigger.
    #[allow(clippy::too_many_arguments)]
    pub fn publish(
        &mut self,
        writer: &TapeWriter,
        cut: u64,
        chain: [u8; 32],
        scope_key: &str,
        scope_origins: &BTreeSet<String>,
        record: &serde_json::Value,
        requests: &[OrderRequest],
    ) -> Result<Seq, String> {
        let mut entries = Vec::with_capacity(requests.len());
        let mut order_ids = Vec::with_capacity(requests.len());
        let mut origins = scope_origins.clone();
        for req in requests {
            origins.insert(req.origin.clone());
            order_ids.push(req.client_order_id.clone());
            entries.push(GrantEntry::from_request(req, chain)?);
        }
        let mut doc = record.clone();
        let Some(obj) = doc.as_object_mut() else {
            return Err("decision record must be a JSON object".to_owned());
        };
        obj.insert("scope_key".to_owned(), serde_json::json!(scope_key));
        obj.insert("chain".to_owned(), serde_json::json!(digest_hex(&chain)));
        obj.insert("orders".to_owned(), serde_json::json!(order_ids));
        obj.insert("authorizations".to_owned(), serde_json::json!(entries));
        if !origins.is_empty() {
            obj.insert("scope_origins".to_owned(), serde_json::json!(origins));
        }
        let payload = serde_json::to_vec(&doc).map_err(|e| format!("encode_decision: {e}"))?;
        let evidence = if cut > 0 { vec![Seq(cut - 1)] } else { Vec::new() };
        let env = writer
            .append_durable_with_deps(
                Record::EconomicDecision {
                    cut: Seq(cut),
                    schema: ECONOMIC_INLINE_SCHEMA,
                    payload,
                },
                &evidence,
            )
            .map_err(|e| format!("decision_wal_failed:{:?}", e.kind()))?;
        self.grants
            .lock()
            .map_err(|_| "grants_lock_poisoned".to_owned())?
            .replace_scope(scope_key.to_owned(), origins, entries);
        Ok(env.seq)
    }
}

/// One trigger-conditioned policy branch armed inside [`BranchReactor`]: its orders are already
/// authorized in `DecisionBook`, and fire immediately into `capture::orders` the instant every
/// [`QuoteGuard`] in `guards` holds simultaneously on the ONE canonical `Market` before
/// `valid_until_ns`.
#[derive(Clone)]
pub struct ArmedBranch {
    pub valid_until_ns: u64,
    pub guards: Vec<QuoteGuard>,
    pub requests: Vec<OrderRequest>,
}

struct ArmedScope {
    origins: BTreeSet<String>,
    branches: Vec<ArmedBranch>,
}

type BookWatchKey = (String, view::Key);
type StreamWatchKey = (view::Key, view::Key);

#[derive(Default)]
struct ReactorState {
    scopes: BTreeMap<String, ArmedScope>,
    by_book: HashMap<BookWatchKey, Vec<(String, usize)>>,
    by_stream: HashMap<StreamWatchKey, Vec<(String, usize)>>,
}

impl ReactorState {
    fn rebuild_indexes(&mut self) {
        self.by_book.clear();
        self.by_stream.clear();
        for (scope_key, scope) in &self.scopes {
            for (idx, branch) in scope.branches.iter().enumerate() {
                for guard in &branch.guards {
                    match &guard.source {
                        GuardSource::Book { origin, listing } => {
                            let key = (origin.clone(), view::scoped_key(listing.id()));
                            let entry = self.by_book.entry(key).or_default();
                            if !entry.iter().any(|(s, i)| s == scope_key && *i == idx) {
                                entry.push((scope_key.clone(), idx));
                            }
                        }
                        GuardSource::Stream { party, quantity } => {
                            let key = (
                                view::scoped_key(party.id()),
                                view::scoped_key(quantity.id()),
                            );
                            let entry = self.by_stream.entry(key).or_default();
                            if !entry.iter().any(|(s, i)| s == scope_key && *i == idx) {
                                entry.push((scope_key.clone(), idx));
                            }
                        }
                    }
                }
            }
        }
    }
}

fn guard_satisfied(market: &Market, guard: &QuoteGuard) -> bool {
    match &guard.source {
        GuardSource::Book { origin, listing } => {
            let Some(book) = market.cell_of(origin, listing).and_then(|c| c.book.as_ref()) else {
                return false;
            };
            let bid = book.bids.first().map(|l| l.price);
            let ask = book.asks.first().map(|l| l.price);
            !intake::guards::book_breached(guard, bid.as_ref(), ask.as_ref())
        }
        GuardSource::Stream { party, quantity } => {
            let p_key = view::scoped_key(party.id());
            let q_key = view::scoped_key(quantity.id());
            let mut rows = market
                .stream_ticks()
                .range((p_key.clone(), q_key.clone(), String::new())..)
                .take_while(|((p, q, _), _)| *p == p_key && *q == q_key);
            match (rows.next(), rows.next()) {
                (Some((_, tick)), None) => {
                    let value = tick.unit.quantity(&tick.value);
                    !intake::guards::stream_breached(guard, &value)
                }
                _ => false,
            }
        }
    }
}

/// Lock-free-fast-path in-memory conditional branch reactor watching ONE canonical `Market`
/// directly on the `"one-view"` thread (replacing retired SHM `orders/reactor.rs`).
///
/// Costs one `Acquire` load (~1 ns) per step when no conditional branch is armed.
#[derive(Default)]
pub struct BranchReactor {
    active: AtomicBool,
    inner: Mutex<ReactorState>,
}

impl BranchReactor {
    pub fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    /// Atomically replace armed conditional branches for `scope_key` and any prior scope whose
    /// `origins` overlap `origins` (an empty Hold with explicit `origins` disarms overlapping
    /// cross-venue branches immediately).
    pub fn replace_scope(
        &self,
        scope_key: String,
        origins: BTreeSet<String>,
        branches: Vec<ArmedBranch>,
    ) {
        let mut state = self.inner.lock().expect("branch reactor poisoned");
        if origins.is_empty() {
            state.scopes.remove(&scope_key);
        } else {
            state.scopes.retain(|key, existing| {
                key != &scope_key && existing.origins.is_disjoint(&origins)
            });
        }
        let armed: Vec<ArmedBranch> = branches
            .into_iter()
            .filter(|b| !b.guards.is_empty() && !b.requests.is_empty())
            .collect();
        if !armed.is_empty() {
            state.scopes.insert(
                scope_key,
                ArmedScope {
                    origins,
                    branches: armed,
                },
            );
        }
        state.rebuild_indexes();
        self.active
            .store(!state.scopes.is_empty(), Ordering::Release);
    }

    /// Evaluate any armed branches watching books or streams updated in `transition`, returning
    /// all triggered one-shot [`OrderRequest`]s ready for immediate in-process dispatch.
    pub fn check(
        &self,
        market: &Market,
        transition: &Transition,
        now_monotonic_ns: u64,
    ) -> Vec<OrderRequest> {
        if !self.active.load(Ordering::Acquire) {
            return Vec::new();
        }
        let mut touched_books: Vec<BookWatchKey> = Vec::new();
        let mut touched_streams: Vec<StreamWatchKey> = Vec::new();
        for op in &transition.ops {
            if let Op::Apply { event, .. } = op {
                if let Event::BookSnapshot { origin, listing, .. }
                | Event::BookUpdates { origin, listing, .. } = event
                {
                    touched_books.push((origin.clone(), view::scoped_key(listing.id())));
                } else if let Event::StreamTick {
                    party, quantity, ..
                } = event
                {
                    touched_streams.push((
                        view::scoped_key(party.id()),
                        view::scoped_key(quantity.id()),
                    ));
                }
            }
        }
        if touched_books.is_empty() && touched_streams.is_empty() {
            return Vec::new();
        }
        let mut state = self.inner.lock().expect("branch reactor poisoned");
        let mut candidates: BTreeSet<(String, usize)> = BTreeSet::new();
        for key in &touched_books {
            if let Some(list) = state.by_book.get(key) {
                for item in list {
                    candidates.insert(item.clone());
                }
            }
        }
        for key in &touched_streams {
            if let Some(list) = state.by_stream.get(key) {
                for item in list {
                    candidates.insert(item.clone());
                }
            }
        }
        if candidates.is_empty() {
            return Vec::new();
        }
        let mut fired: Vec<OrderRequest> = Vec::new();
        let mut remove_by_scope: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        for (scope_key, idx) in candidates {
            let Some(scope) = state.scopes.get(&scope_key) else {
                continue;
            };
            let Some(branch) = scope.branches.get(idx) else {
                continue;
            };
            if now_monotonic_ns >= branch.valid_until_ns {
                remove_by_scope.entry(scope_key).or_default().insert(idx);
                continue;
            }
            if branch.guards.iter().all(|g| guard_satisfied(market, g)) {
                fired.extend(branch.requests.iter().cloned());
                remove_by_scope.entry(scope_key).or_default().insert(idx);
            }
        }
        if !remove_by_scope.is_empty() {
            for (scope_key, indices) in remove_by_scope {
                let mut empty = false;
                if let Some(scope) = state.scopes.get_mut(&scope_key) {
                    let mut kept = Vec::with_capacity(scope.branches.len());
                    for (idx, branch) in std::mem::take(&mut scope.branches).into_iter().enumerate()
                    {
                        if !indices.contains(&idx) {
                            kept.push(branch);
                        }
                    }
                    scope.branches = kept;
                    empty = scope.branches.is_empty();
                }
                if empty {
                    state.scopes.remove(&scope_key);
                }
            }
            state.rebuild_indexes();
            self.active
                .store(!state.scopes.is_empty(), Ordering::Release);
        }
        fired
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::{Agreement, Scoped};
    use exact::num::Q;
    use tape::store::TapeConfig;
    use view::{Act, DecisionRef, OrderIntent};

    fn sample_request(origin: &str, client_id: &str, cut: u64, chain: [u8; 32]) -> OrderRequest {
        OrderRequest {
            client_order_id: client_id.to_owned(),
            origin: origin.to_owned(),
            account: Some("acct".to_owned()),
            act: Act::Enter {
                listing: Agreement::of(Scoped::of(b"market", b"TEST-1")),
                intent: OrderIntent::BuyLong,
                limit: Q::one(),
                quantity: Q::one(),
                immediate: true,
                post_only: false,
            },
            deadline_monotonic_ns: 1_000,
            decision: Some(DecisionRef {
                cut,
                menu: [7u8; 32],
                chain,
                alternative: 0,
            }),
            guards: Vec::new(),
            contingent: None,
            semantic: None,
        }
    }

    #[test]
    fn direct_grants_isolate_disjoint_origins_enforce_one_shot_and_match_recorded_replay() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-direct-grants-{}",
            tape::clock::now().wall_ns
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
        let began = writer
            .append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        let cut = began.seq.0 + 1;
        let expected_chain = crate::applier::step_chain(&[0u8; 32], &began).expect("chain");

        let mut book = DecisionBook::new();
        let mut chain = TapeChain::default();
        assert_eq!(chain.at(&writer.dir(), None, cut), Ok(expected_chain));

        let req_pmus = sample_request("polymarket_us", "ord-pmus-1", cut, expected_chain);
        let req_kalshi = sample_request("kalshi", "ord-kalshi-1", cut, expected_chain);
        let pmus_origins = BTreeSet::from(["polymarket_us".to_owned()]);
        let kalshi_origins = BTreeSet::from(["kalshi".to_owned()]);
        book.publish(
            &writer,
            cut,
            expected_chain,
            "polymarket_us",
            &pmus_origins,
            &serde_json::json!({ "cut": cut }),
            std::slice::from_ref(&req_pmus),
        )
        .expect("publish pmus");
        book.publish(
            &writer,
            cut,
            expected_chain,
            "kalshi",
            &kalshi_origins,
            &serde_json::json!({ "cut": cut }),
            std::slice::from_ref(&req_kalshi),
        )
        .expect("publish kalshi");
        // Adversarial: mismatched cited chain must fail closed at publish time.
        let mut bad_chain = [0u8; 32];
        bad_chain[0] = 0xff;
        assert_eq!(
            book.publish(
                &writer,
                cut,
                bad_chain,
                "kalshi",
                &kalshi_origins,
                &serde_json::json!({ "cut": cut }),
                std::slice::from_ref(&req_kalshi),
            ),
            Err("decision_chain_mismatch".to_owned())
        );

        // Disjoint origins remain independently active; one-shot consumption refuses replay.
        {
            let mut grants = book.grants.lock().expect("lock");
            assert_eq!(grants.consume(&req_pmus, 500), Ok(()));
            assert_eq!(
                grants.consume(&req_pmus, 500),
                Err("unrecorded_decision_order")
            );
            assert_eq!(
                grants.consume(&req_kalshi, 2_000),
                Err("decision_order_expired_or_extended")
            );
            let mut extended = req_kalshi.clone();
            extended.deadline_monotonic_ns += 1;
            assert_eq!(
                grants.consume(&extended, 500),
                Err("decision_order_expired_or_extended")
            );
            assert_eq!(grants.consume(&req_kalshi, 500), Ok(()));
        }

        // Empty Hold with explicit `scope_origins` clears overlapping cross-venue scopes both
        // live and on cold replay without disturbing disjoint scopes.
        let req_joint = sample_request("polymarket_us", "ord-joint-1", cut, expected_chain);
        let req_ibkr = sample_request("ibkr", "ord-ibkr-1", cut, expected_chain);
        let joint_origins = BTreeSet::from(["kalshi".to_owned(), "polymarket_us".to_owned()]);
        let ibkr_origins = BTreeSet::from(["ibkr".to_owned()]);
        book.publish(
            &writer,
            cut,
            expected_chain,
            "kalshi+polymarket_us",
            &joint_origins,
            &serde_json::json!({ "cut": cut }),
            std::slice::from_ref(&req_joint),
        )
        .expect("publish joint");
        book.publish(
            &writer,
            cut,
            expected_chain,
            "ibkr",
            &ibkr_origins,
            &serde_json::json!({ "cut": cut }),
            std::slice::from_ref(&req_ibkr),
        )
        .expect("publish ibkr");
        book.publish(
            &writer,
            cut,
            expected_chain,
            "polymarket_us",
            &pmus_origins,
            &serde_json::json!({ "cut": cut, "hold": true }),
            &[],
        )
        .expect("publish empty hold");
        {
            let mut grants = book.grants.lock().expect("lock");
            assert_eq!(
                grants.consume(&req_joint, 500),
                Err("unrecorded_decision_order")
            );
            assert_eq!(grants.consume(&req_ibkr, 500), Ok(()));
        }

        // Cold replay from `Record::EconomicDecision` reconstructs identical final grant state.
        writer.close("done").expect("close");
        let mut replayed = AuthorizedGrants::default();
        let mut reader = TapeReader::open(&dir).expect("reopen");
        while let Some(env) = reader.read_next().expect("read") {
            replayed.apply_recorded(&env.record).expect("apply");
        }
        assert_eq!(
            replayed.consume(&req_joint, 500),
            Err("unrecorded_decision_order")
        );
        assert_eq!(replayed.consume(&req_ibkr, 500), Ok(()));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
