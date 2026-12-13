//! Every order a venue's rules would have accepted on an observed book, and
//! what the tape shows became of it: how much of it the displayed depth or a
//! later trade would have filled at each delay, what that execution posts in
//! cash under the venue's terms, what closing it into the displayed depth
//! would return, and how its listing settled. The desk's own orders are rows
//! of the same types, labelled by the venue's fills.
//!
//! An observed trade through a resting price is not our fill. A gap is not a
//! negative observation. Time is the local monotonic receipt clock; the delay
//! to a venue is the measured route, never a publisher timestamp.
pub mod bound;
pub mod cash;
pub mod latency;
mod table;
#[cfg(test)]
pub(crate) mod tests;

pub use table::{Cell, Table};

use cash::Venue;
use exact::{
    name::Agreement,
    num::{Cmp, PosQ, Q},
    schema::{BookLevel, Side},
};
use intake::{admission::LimitMode, execution::DecisionKey, order_wire::format_ratio};
use latency::Routes;
use reading::outcome::{Award, Compiler};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use tape::clock::Stamp;
use view::{scoped_key, Book, Event, Key, Op, ResolvedVenueTerms, TermRole, Transition, View};

/// One digest over the concatenated fields.
struct Sha256(Vec<u8>);
impl Sha256 {
    fn new() -> Self {
        Self(Vec::new())
    }
    fn update(&mut self, bytes: impl AsRef<[u8]>) {
        self.0.extend_from_slice(bytes.as_ref())
    }
    fn finalize(self) -> [u8; 32] {
        tape::blob::sha256_bytes(&self.0)
    }
}

pub type ActionId = [u8; 32];
pub type LabelId = [u8; 32];
#[derive(Clone)]
pub enum Source {
    Counterfactual,
    /// An order the desk wrote to its write-ahead log, named by the client
    /// order id it was written under, with the decision it cites where a
    /// decision produced it. A first-contact order cites none.
    Own {
        decision: Option<DecisionKey>,
        client: String,
    },
}
#[derive(Clone)]
pub struct Action {
    pub cut: u64,
    pub at: Stamp,
    pub origin: String,
    pub listing: Key,
    pub side: Side,
    pub mode: LimitMode,
    pub limit: Q,
    pub quantity: Q,
    pub book_seq: u64,
    pub arrival_ns: Option<u64>,
    pub source: Source,
    // Smaller sizes are nested thresholds on this same observation, not trials.
    pub lot: PosQ,
    pub first_lots: Q,
    pub last_lots: Q,
    /// Every delay this action is labelled at, ascending: the registered
    /// horizons and, where the route to its origin has been measured, the
    /// arrival delay. Known at issue, before any outcome.
    pub horizons: Arc<[u64]>,
}
fn field(h: &mut Sha256, x: &[u8]) {
    h.update(x.len().to_le_bytes());
    h.update(x)
}
impl Action {
    pub fn id(&self) -> ActionId {
        let mut h = Sha256::new();
        h.update(b"observable order v1");
        for n in [
            self.cut,
            self.at.wall_ns,
            self.at.monotonic_ns,
            self.book_seq,
        ] {
            h.update(n.to_le_bytes())
        }
        h.update([u8::from(self.arrival_ns.is_some())]);
        if let Some(n) = self.arrival_ns {
            h.update(n.to_le_bytes())
        }
        for bytes in [self.origin.as_bytes(), &self.listing.0, &self.listing.1] {
            field(&mut h, bytes)
        }
        h.update([
            u8::from(self.side == Side::Buy),
            u8::from(self.mode.immediate()),
            u8::from(self.mode.post_only),
        ]);
        for q in [
            &self.limit,
            &self.quantity,
            &self.lot.to_q(),
            &self.first_lots,
            &self.last_lots,
        ] {
            field(&mut h, format_ratio(q).as_bytes())
        }
        match &self.source {
            Source::Counterfactual => h.update([0]),
            Source::Own {
                decision: Some(decision),
                client,
            } => {
                h.update([1]);
                h.update(decision.tape);
                h.update(decision.seq.to_le_bytes());
                h.update(decision.cut.to_le_bytes());
                h.update(decision.sha256);
                field(&mut h, client.as_bytes());
            }
            Source::Own {
                decision: None,
                client,
            } => {
                h.update([2]);
                field(&mut h, client.as_bytes());
            }
        }
        h.finalize()
    }
}
#[derive(Clone)]
pub struct Baseline {
    pub bid: Option<Q>,
    pub ask: Option<Q>,
    pub last_print: Option<Q>,
}
#[derive(Clone, Copy)]
pub enum Basis {
    DisplayedSurvived { book_seq: u64 },
    TradedThrough { print_seq: Option<u64> },
    /// The venue's own report on the desk's own order: its latest fill, or
    /// none yet.
    Venue { fill_seq: Option<u64> },
}
#[derive(Clone)]
pub enum Kind {
    Fill {
        filled: Q,
        basis: Basis,
        /// Signed cash the filled quantity posts after the venue's fees:
        /// negative is paid. Absent when the venue's terms did not resolve.
        cash: Option<Q>,
    },
    Markout {
        bid: Option<Q>,
        ask: Option<Q>,
        bids: Arc<[BookLevel]>,
        asks: Arc<[BookLevel]>,
        book_seq: u64,
        /// Signed cash from closing the quantity filled by this delay into
        /// the displayed opposite depth, after fees. Absent when nothing
        /// filled or the depth does not cover it.
        exit: Option<Q>,
    },
    Settled {
        outcome: Key,
        grade: String,
        /// The fix in its own unit, as the venue stated it.
        pay: Q,
        /// What the listing's cited settlement terms award one unit held on
        /// each side at this grade: asset, amount, basis, determination and
        /// payment schedule. Absent where those terms did not compile or do
        /// not award that side.
        long: Option<Box<Award>>,
        short: Option<Box<Award>>,
        preliminary: bool,
    },
    Retracted {
        label: LabelId,
    },
}
#[derive(Clone)]
pub struct Label {
    pub id: LabelId,
    pub action: ActionId,
    pub usable: u64,
    pub horizon_ns: u64,
    pub observed_through: u64,
    pub censored: bool,
    /// A fill label issued at the instant the filled quantity moved, as
    /// distinct from one issued at a delay the action carries. Both can fall
    /// on the same delay; only the latter is that delay's label.
    pub change: bool,
    pub kind: Kind,
}
pub enum Emitted {
    Action(Arc<Action>, Arc<Baseline>),
    Label(Box<Label>),
}
#[derive(Clone)]
struct Depth {
    seq: u64,
    bids: Arc<[BookLevel]>,
    asks: Arc<[BookLevel]>,
}
impl Depth {
    fn at(book: &Book) -> Self {
        Self {
            seq: book.cut,
            bids: book.bids.iter().cloned().collect(),
            asks: book.asks.iter().cloned().collect(),
        }
    }
    fn asks_or_bids(&self, asks: bool) -> Arc<[BookLevel]> {
        if asks {
            self.asks.clone()
        } else {
            self.bids.clone()
        }
    }
    fn mark(&self, exit: Option<Q>) -> Kind {
        Kind::Markout {
            bid: self.bids.first().map(|b| b.price.clone()),
            ask: self.asks.first().map(|b| b.price.clone()),
            bids: self.bids.clone(),
            asks: self.asks.clone(),
            book_seq: self.seq,
            exit,
        }
    }
}
/// The displayed levels an immediate order of `quantity` at `limit` executes
/// against, best first, and how much of it they cover.
fn sweep(levels: &[BookLevel], buy: bool, limit: &Q, quantity: &Q) -> (Q, Vec<BookLevel>) {
    let mut covered = Q::zero();
    let mut slices = Vec::new();
    for level in levels {
        if level.price.compare(limit) == if buy { Cmp::Greater } else { Cmp::Less } {
            break;
        }
        let take = level.qty.min(&quantity.sub(&covered));
        if take.is_positive() {
            covered = covered.add(&take);
            slices.push(BookLevel {
                price: level.price.clone(),
                qty: take,
            });
        }
        if covered.compare(quantity) != Cmp::Less {
            break;
        }
    }
    (covered, slices)
}
struct Trial {
    action: Arc<Action>,
    id: ActionId,
    // Immediate: the displayed quantity still fillable. Resting: the quantity
    // traded strictly through the limit. Own: the venue's cumulative fills.
    quantity: Q,
    // Immediate: the levels that quantity executes against on the standing book.
    slices: Vec<BookLevel>,
    // Own: signed cash of the venue's fills so far.
    paid: Option<Q>,
    own: bool,
    // Resting: the origin's prints were observed live before the action, so
    // no print through the limit is a zero and not an unobserved window.
    covered: bool,
    witness: Option<u64>,
    flow: std::collections::VecDeque<(u64, u64, Q)>,
    cursor: usize,
}
/// What a trial's standing market offers its labels: the venue's terms and
/// where a failed cash computation is counted.
struct Terms<'a> {
    venue: Option<&'a Venue>,
    unpriced: &'a mut BTreeMap<String, u64>,
}
impl Terms<'_> {
    fn priced(&mut self, cash: Result<Option<Q>, String>) -> Option<Q> {
        match cash {
            Ok(cash) => cash,
            Err(reason) => {
                *self.unpriced.entry(reason).or_default() += 1;
                None
            }
        }
    }
}
fn label(
    action: ActionId,
    kind: Kind,
    usable: u64,
    horizon_ns: u64,
    censored: bool,
    observed_through: u64,
) -> Label {
    tagged(action, kind, usable, horizon_ns, censored, observed_through, false)
}
/// `change` marks a fill label issued at the moment the fillable quantity
/// moved, as distinct from one issued at a registered delay.
fn tagged(
    action: ActionId,
    kind: Kind,
    usable: u64,
    horizon_ns: u64,
    censored: bool,
    observed_through: u64,
    change: bool,
) -> Label {
    let mut h = Sha256::new();
    h.update(b"observable label v1");
    h.update(action);
    h.update(horizon_ns.to_le_bytes());
    match &kind {
        Kind::Fill { .. } if change => {
            h.update([4]);
            h.update(usable.to_le_bytes());
        }
        Kind::Fill { .. } => h.update([0]),
        Kind::Markout { .. } => h.update([1]),
        Kind::Settled { outcome, .. } => {
            h.update([2]);
            field(&mut h, &outcome.0);
            field(&mut h, &outcome.1);
            h.update(usable.to_le_bytes());
        }
        Kind::Retracted { label } => {
            h.update([3]);
            h.update(label);
        }
    }
    Label {
        id: h.finalize(),
        action,
        kind,
        usable,
        horizon_ns,
        censored,
        observed_through,
        change,
    }
}
impl Trial {
    /// Signed cash of the quantity filled so far, under the venue's terms.
    fn cash(&self, terms: &mut Terms<'_>) -> Option<Q> {
        if self.own {
            return self.paid.clone();
        }
        let venue = terms.venue?;
        let a = &self.action;
        let priced = if a.mode.immediate() {
            venue.execution(a.side, TermRole::Taker, &self.slices, false)
        } else if self.quantity.is_zero() {
            Ok(Q::zero())
        } else {
            let resting = [BookLevel {
                price: a.limit.clone(),
                qty: self.quantity.clone(),
            }];
            venue.execution(a.side, TermRole::Maker, &resting, false)
        };
        terms.priced(priced.map(Some))
    }
    fn basis(&self) -> Basis {
        if self.own {
            Basis::Venue {
                fill_seq: self.witness,
            }
        } else if self.action.mode.immediate() {
            Basis::DisplayedSurvived {
                book_seq: self.witness.expect("initial depth"),
            }
        } else {
            Basis::TradedThrough {
                print_seq: self.witness,
            }
        }
    }
    fn fill(&self, terms: &mut Terms<'_>) -> Kind {
        Kind::Fill {
            filled: self.quantity.clone(),
            basis: self.basis(),
            cash: self.cash(terms),
        }
    }
    fn emit(
        &mut self,
        terms: &mut Terms<'_>,
        end: u64,
        at: u64,
        book: &Depth,
        censored: bool,
        out: &mut Vec<Emitted>,
    ) {
        let horizons = self.action.horizons.clone();
        while let Some(&h) = horizons.get(self.cursor) {
            if !censored
                && self
                    .action
                    .at
                    .monotonic_ns
                    .checked_add(h)
                    .is_none_or(|due| due > end)
            {
                break;
            }
            if let Some(due) = self.action.at.monotonic_ns.checked_add(h) {
                while self.flow.front().is_some_and(|(time, ..)| *time <= due) {
                    let (_, seq, q) = self.flow.pop_front().expect("front observed");
                    self.quantity = self.quantity.add(&q).min(&self.action.quantity);
                    self.witness = Some(seq);
                }
            }
            let opposite = match self.action.side {
                Side::Buy => &book.bids,
                Side::Sell => &book.asks,
            };
            let exit = match terms.venue {
                Some(venue) => {
                    terms.priced(venue.close(self.action.side, &self.quantity, opposite))
                }
                None => None,
            };
            // A resting order with no trade through its limit is a zero only
            // where the origin's prints were being observed.
            let unobserved = !self.own
                && !self.action.mode.immediate()
                && self.witness.is_none()
                && !self.covered;
            for kind in [self.fill(terms), book.mark(exit)] {
                let incomplete = censored || (unobserved && matches!(kind, Kind::Fill { .. }));
                out.push(Emitted::Label(Box::new(label(
                    self.id,
                    kind,
                    at,
                    h,
                    incomplete,
                    if censored { book.seq } else { at },
                ))));
            }
            self.cursor += 1;
        }
    }
    /// Carry an immediate order's fillable quantity onto the new book.
    /// True when it fell.
    fn update(&mut self, book: &Depth) -> bool {
        if self.own || !self.action.mode.immediate() || self.quantity.is_zero() {
            return false;
        }
        let buy = self.action.side == Side::Buy;
        let levels = if buy { &*book.asks } else { &*book.bids };
        let (left, slices) = sweep(levels, buy, &self.action.limit, &self.quantity);
        self.slices = slices;
        if left.compare(&self.quantity) != Cmp::Less {
            return false;
        }
        self.quantity = left;
        self.witness = Some(book.seq);
        true
    }
}
struct Window {
    stream: u64,
    epoch: u64,
    run: Option<u64>,
    stamp: u64,
    depth: Depth,
    // The venue's terms for this listing as last resolved, and its least fill.
    venue: Option<Arc<Venue>>,
    lot: Option<PosQ>,
    trials: Vec<Trial>,
}
type Market = (String, Key);
pub struct Fold {
    horizons: Vec<u64>,
    routes: Routes,
    windows: BTreeMap<Market, Window>,
    last: BTreeMap<Market, Q>,
    prints: BTreeSet<(String, Key, String)>,
    // Origins whose prints have been observed since the last interruption.
    live: BTreeSet<String>,
    // The desk's own orders: what the journal registered before sending, and
    // which venue order carries which action.
    registered: BTreeMap<String, (Market, ActionId)>,
    orders: BTreeMap<(String, String), (Market, ActionId)>,
    // One public outcome reference per scope, never a copy per price or lot.
    pending: BTreeMap<Key, BTreeMap<u64, ActionId>>,
    last_grade: BTreeMap<Key, (String, Q, bool, bool)>,
    notice: BTreeMap<Key, Vec<(ActionId, LabelId)>>,
    // The cited settlement terms of each listing, compiled once per source.
    compiler: Compiler,
    /// Books no action was issued on, by reason.
    pub refusals: BTreeMap<String, u64>,
    /// Labels and awards the venue's terms did not price, by reason.
    pub unpriced: BTreeMap<String, u64>,
}
impl Fold {
    pub fn new(horizons: Vec<u64>, routes: Routes) -> Result<Self, String> {
        if horizons.is_empty() || horizons[0] == 0 || horizons.windows(2).any(|p| p[0] >= p[1]) {
            return Err("expected strictly increasing positive markout horizons".into());
        }
        Ok(Self {
            horizons,
            routes,
            windows: BTreeMap::new(),
            last: BTreeMap::new(),
            prints: BTreeSet::new(),
            live: BTreeSet::new(),
            registered: BTreeMap::new(),
            orders: BTreeMap::new(),
            pending: BTreeMap::new(),
            last_grade: BTreeMap::new(),
            notice: BTreeMap::new(),
            compiler: Compiler::default(),
            refusals: BTreeMap::new(),
            unpriced: BTreeMap::new(),
        })
    }
    pub fn horizons(&self) -> &[u64] {
        &self.horizons
    }
    /// The measured routes. A timing receipt enters here before the actions
    /// of its cut are issued, so they carry it.
    pub fn routes_mut(&mut self) -> &mut Routes {
        &mut self.routes
    }
    /// The settlement terms of listings declared before the tape began are
    /// read from a pinned archive of what the desk held then. An offline
    /// replay of an old tape sets it; a live fold has every term on its tape.
    pub fn use_prior(&mut self, prior: Arc<reading::archive::Prior>) {
        self.compiler = Compiler::historical(prior);
    }
    /// The journal writes an order's intent before sending it. The action is
    /// issued here, against the book standing at that cut, so nothing of the
    /// venue's reply is in it; the venue's reports then label it.
    #[allow(clippy::too_many_arguments)]
    fn register(
        &mut self,
        t: &Transition,
        origin: &str,
        listing: &Agreement,
        client: &str,
        decision: Option<DecisionKey>,
        mode: LimitMode,
        side: Side,
        limit: &Q,
        quantity: &Q,
    ) -> Result<Emitted, String> {
        if self.registered.contains_key(client) {
            return Err("own order registered twice".into());
        }
        let key = (origin.to_owned(), scoped_key(listing.id()));
        let (arrival_ns, horizons) = self.delays(origin, t.cut);
        let last_print = self.last.get(&key).cloned();
        let w = self
            .windows
            .get_mut(&key)
            .ok_or("own order on a market with no observed book")?;
        let lot = w.lot.clone().ok_or("own order before its venue terms resolved")?;
        let lots = proposer::qmath::q_div(quantity, &lot.to_q()).map_err(|e| e.to_string())?;
        let action = Arc::new(Action {
            cut: t.cut,
            at: Stamp {
                wall_ns: t.stamp.wall_ns,
                monotonic_ns: t.stamp.monotonic_ns,
            },
            origin: origin.to_owned(),
            listing: key.1.clone(),
            side,
            mode,
            limit: limit.clone(),
            quantity: quantity.clone(),
            book_seq: w.depth.seq,
            arrival_ns,
            source: Source::Own {
                decision,
                client: client.to_owned(),
            },
            lot,
            first_lots: lots.clone(),
            last_lots: lots,
            horizons,
        });
        let id = action.id();
        let base = Arc::new(Baseline {
            bid: w.depth.bids.first().map(|l| l.price.clone()),
            ask: w.depth.asks.first().map(|l| l.price.clone()),
            last_print,
        });
        w.trials.push(Trial {
            action: action.clone(),
            id,
            quantity: Q::zero(),
            slices: Vec::new(),
            paid: Some(Q::zero()),
            own: true,
            covered: true,
            witness: None,
            flow: std::collections::VecDeque::new(),
            cursor: 0,
        });
        self.registered.insert(client.to_owned(), (key.clone(), id));
        self.pending
            .entry(key.1)
            .or_default()
            .entry(t.cut)
            .or_insert(id);
        Ok(Emitted::Action(action, base))
    }
    /// The delays an action issued on an origin at a cut is labelled at: the
    /// registered ones and every delay the measured route supplies. The
    /// arrival is the paired send-to-venue measurement, where one exists.
    fn delays(&self, origin: &str, cut: u64) -> (Option<u64>, Arc<[u64]>) {
        let arrival = self.routes.arrival_ns(origin, cut).filter(|ns| *ns > 0);
        let mut all = self.horizons.clone();
        for ns in arrival.into_iter().chain(self.routes.horizons(origin, cut)) {
            if ns == 0 {
                continue;
            }
            if let Err(at) = all.binary_search(&ns) {
                all.insert(at, ns);
            }
        }
        (arrival, all.into())
    }
    fn close(w: Window, unpriced: &mut BTreeMap<String, u64>, at: u64, out: &mut Vec<Emitted>) {
        let mut terms = Terms {
            venue: w.venue.as_deref(),
            unpriced,
        };
        for mut t in w.trials {
            t.emit(&mut terms, 0, at, &w.depth, true, out);
        }
    }
    fn censor(&mut self, key: &Market, at: u64, out: &mut Vec<Emitted>) {
        if let Some(w) = self.windows.remove(key) {
            Self::close(w, &mut self.unpriced, at, out);
        }
    }
    pub fn interrupt(&mut self, at: u64) -> Vec<Emitted> {
        let mut out = Vec::new();
        while let Some((_, w)) = self.windows.pop_first() {
            Self::close(w, &mut self.unpriced, at, &mut out);
        }
        self.last.clear();
        self.live.clear();
        out
    }
    fn grade(&mut self, view: &View, listing: &Agreement, cut: u64, out: &mut Vec<Emitted>) {
        let Some(fix) = view.payout_fix(listing) else {
            return;
        };
        let key = scoped_key(listing.id());
        let status = (
            fix.label.clone(),
            fix.unit.quantity(&fix.value),
            fix.preliminary,
            fix.disputed,
        );
        if self.last_grade.get(&key) == Some(&status) {
            return;
        }
        self.last_grade.insert(key.clone(), status);
        let mut ids: Vec<_> = self
            .pending
            .remove(&key)
            .into_iter()
            .flat_map(BTreeMap::into_values)
            .collect();
        if let Some(old) = self.notice.remove(&key) {
            for (action, prev) in old {
                out.push(Emitted::Label(Box::new(label(
                    action,
                    Kind::Retracted { label: prev },
                    cut,
                    0,
                    false,
                    cut,
                ))));
                ids.push(action);
            }
        }
        if fix.disputed {
            // Disputed is a retraction, never an invented replacement grade.
            return;
        }
        let pay = fix.unit.quantity(&fix.value);
        let settlement = match view.listing(listing) {
            Some(declared) => self.compiler.compile(view, &declared),
            None => Err("no declaration".into()),
        };
        let mut awards = [Side::Buy, Side::Sell].map(|side| {
            let award = settlement
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|terms| terms.observed(fix, side, &Q::one()));
            match award {
                Ok(award) => Some(Box::new(award)),
                Err(reason) => {
                    *self.unpriced.entry(reason).or_default() += 1;
                    None
                }
            }
        });
        let (long, short) = (awards[0].take(), awards[1].take());
        for id in ids {
            let row = label(
                id,
                Kind::Settled {
                    outcome: key.clone(),
                    grade: fix.label.clone(),
                    pay: pay.clone(),
                    long: long.clone(),
                    short: short.clone(),
                    preliminary: fix.preliminary,
                },
                cut,
                0,
                false,
                cut,
            );
            self.notice
                .entry(key.clone())
                .or_default()
                .push((id, row.id));
            out.push(Emitted::Label(Box::new(row)));
        }
    }
    /// The terms a listing trades under for an account that can act on its
    /// origin. Terms that do not depend on the account resolve alike for
    /// every account holding terms there, and that is the common case. Where
    /// accounts are charged differently, the ones that act are those whose
    /// ledger on the origin clears in production, and the order is priced
    /// where those are charged alike. The fold never picks one account's
    /// charges over another's.
    fn terms(
        view: &View,
        origin: &str,
        code: &str,
        listing: &view::Listing,
        now: &exact::instant::UtcInstant,
    ) -> Result<ResolvedVenueTerms, String> {
        let tags = [("order_entry".to_owned(), "api".to_owned())];
        let resolve = |account: &str| {
            view.resolve_venue_terms(origin, account, code, Some(listing), &tags, now)
                .map_err(str::to_owned)
        };
        let holders = view
            .account_term_keys()
            .filter(|key| key.0 == origin)
            .map(|key| key.1.as_str())
            .collect::<BTreeSet<_>>();
        if holders.is_empty() {
            return resolve("");
        }
        let alike = |accounts: &mut dyn Iterator<Item = &str>| {
            let mut found: Option<ResolvedVenueTerms> = None;
            let mut failure = None;
            for account in accounts {
                match resolve(account) {
                    Ok(terms) => match &found {
                        Some(first) if *first != terms => return Err(None),
                        Some(_) => {}
                        None => found = Some(terms),
                    },
                    Err(reason) => failure = Some(reason),
                }
            }
            found.ok_or(failure)
        };
        match alike(&mut holders.iter().copied()) {
            Ok(terms) => return Ok(terms),
            Err(Some(reason)) => return Err(reason),
            Err(None) => {}
        }
        let mut acting = Vec::new();
        let mut refusal = None;
        for ledger in view.accounts().values() {
            if ledger.origin != origin || !holders.contains(ledger.account.as_str()) {
                continue;
            }
            match intake::clearing::domain(view, ledger) {
                Ok(domain) if domain.environment == "production" => {
                    if !acting.contains(&ledger.account.as_str()) {
                        acting.push(ledger.account.as_str());
                    }
                }
                Ok(_) => refusal = Some("its clearing domain is not production".to_owned()),
                Err(reason) => refusal = Some(reason),
            }
        }
        if acting.is_empty() {
            return Err(match refusal {
                Some(reason) => format!(
                    "accounts on the origin are charged differently and none clears in production: {reason}"
                ),
                None => "accounts on the origin are charged differently and none holds a ledger there"
                    .into(),
            });
        }
        alike(&mut acting.into_iter()).map_err(|failure| match failure {
            Some(reason) => reason,
            None => "production accounts on the origin are charged differently".into(),
        })
    }
    /// Resolve what the fold needs of a listing on an origin: its terms, its
    /// least fill, its price tick, its contract units and whether it admits
    /// a sale. A physical delivery declares its own grid, so its actions are
    /// issued even where its charges did not resolve; they are then unpriced.
    #[allow(clippy::type_complexity)]
    pub(crate) fn venue(
        view: &View,
        origin: &str,
        agreement: &Agreement,
    ) -> Result<(Result<Venue, String>, PosQ, PosQ, Q, bool), String> {
        let listing = view.listing(agreement).ok_or("no declaration")?;
        let now = view.current_utc().ok_or("no as-of clock")?;
        let code =
            std::str::from_utf8(listing.agreement.id().code()).map_err(|_| "listing encoding")?;
        let terms = Self::terms(view, origin, code, &listing, &now);
        if let Some(d) = intake::forecast::delivery(view, &listing)? {
            if d.origin != origin {
                return Err("foreign delivery".into());
            }
            let units = d.exchange.units.clone();
            let venue = terms.map(|terms| Venue::Delivery(terms, d.exchange));
            return Ok((venue, d.lot, d.tick, units, d.admits_sell));
        }
        let terms = terms?;
        let (lot, tick, units, sell) = (
            terms.least_fill.clone(),
            terms.price_tick.clone(),
            terms.contract_size.clone(),
            terms.admits_sell,
        );
        Ok((Ok(Venue::Claim(terms)), lot, tick, units, sell))
    }
    fn launch(
        &mut self,
        view: &View,
        t: &Transition,
        book: &Book,
        key: &Market,
        out: &mut Vec<Emitted>,
    ) -> Result<(), String> {
        let listing = view.listing(&book.listing).ok_or("no declaration")?;
        let now = view.current_utc().ok_or("no as-of clock")?;
        let execution = view
            .execution_book(&key.0, &book.listing, &now)
            .ok_or("retired or disputed book")?;
        if execution.mirror.is_some() || execution.authority.cut != book.cut {
            return Err("mirror is not additional physical capacity".into());
        }
        let (venue, lot, tick, units, sell) = Self::venue(view, &key.0, &book.listing)?;
        let conditions = view::terms::OrderConditions::read(&listing, &units)?;
        let base = Arc::new(Baseline {
            bid: book.bids.first().map(|l| l.price.clone()),
            ask: book.asks.first().map(|l| l.price.clone()),
            last_print: self.last.get(key).cloned(),
        });
        let (arrival_ns, horizons) = self.delays(&key.0, t.cut);
        let covered = self.live.contains(&key.0);
        let w = self.windows.get_mut(key).ok_or("missing window")?;
        w.venue = match venue {
            Ok(venue) => Some(Arc::new(venue)),
            Err(reason) => {
                *self.unpriced.entry(reason).or_default() += 1;
                None
            }
        };
        w.lot = Some(lot.clone());
        for side in [Side::Buy, Side::Sell] {
            if side == Side::Sell && !sell {
                continue;
            }
            for mode in [LimitMode::IOC, LimitMode::GTC, LimitMode::POST_ONLY] {
                if let Err(reason) = conditions.limit_mode(mode.post_only, mode.immediate()) {
                    *self.refusals.entry(reason.into()).or_default() += 1;
                    continue;
                }
                let offers = (side == Side::Buy) == mode.immediate();
                let displayed = if offers { &book.asks } else { &book.bids };
                let round = if offers {
                    exact::amount::Rounding::Up
                } else {
                    exact::amount::Rounding::Down
                };
                let mut available = Q::zero();
                let mut levels = displayed.iter().peekable();
                while let Some(level) = levels.next() {
                    available = available.add(&level.qty);
                    let limit = round.apply(&tick, &level.price);
                    if levels
                        .peek()
                        .is_some_and(|l| round.apply(&tick, &l.price) == limit)
                    {
                        continue;
                    }
                    if !mode.immediate()
                        && match side {
                            Side::Buy => base
                                .ask
                                .as_ref()
                                .is_some_and(|a| limit.compare(a) != Cmp::Less),
                            Side::Sell => base
                                .bid
                                .as_ref()
                                .is_some_and(|b| limit.compare(b) != Cmp::Greater),
                        }
                    {
                        continue;
                    }
                    let range = conditions.lots(&lot, &limit, &available)?;
                    if !range.contains(&range.last) {
                        continue;
                    }
                    let action = Arc::new(Action {
                        cut: t.cut,
                        at: Stamp {
                            wall_ns: t.stamp.wall_ns,
                            monotonic_ns: t.stamp.monotonic_ns,
                        },
                        origin: key.0.clone(),
                        listing: key.1.clone(),
                        side,
                        mode,
                        limit,
                        quantity: lot.to_q().mul(&range.last),
                        book_seq: book.cut,
                        arrival_ns,
                        source: Source::Counterfactual,
                        lot: lot.clone(),
                        first_lots: range.first,
                        last_lots: range.last,
                        horizons: horizons.clone(),
                    });
                    let id = action.id();
                    let (qty, slices) = if mode.immediate() {
                        sweep(
                            &w.depth.asks_or_bids(side == Side::Buy),
                            side == Side::Buy,
                            &action.limit,
                            &action.quantity,
                        )
                    } else {
                        (Q::zero(), Vec::new())
                    };
                    w.trials.push(Trial {
                        action: action.clone(),
                        id,
                        quantity: qty,
                        slices,
                        paid: None,
                        own: false,
                        covered,
                        witness: mode.immediate().then_some(book.cut),
                        flow: std::collections::VecDeque::new(),
                        cursor: 0,
                    });
                    out.push(Emitted::Action(action, base.clone()));
                    if view.payout_fix(&book.listing).is_none() {
                        self.pending
                            .entry(key.1.clone())
                            .or_default()
                            .entry(t.cut)
                            .or_insert(id);
                    }
                }
            }
        }
        Ok(())
    }
    /// The venue names one of the desk's registered orders: its reports under
    /// that name label the action issued at registration.
    fn own(&mut self, origin: &str, order: &str, client: &str) -> Result<(), String> {
        let slot = (origin.to_owned(), order.to_owned());
        if self.orders.contains_key(&slot) {
            return Ok(());
        }
        let bound = self
            .registered
            .get(client)
            .cloned()
            .ok_or("own order was not registered before it was sent")?;
        self.orders.insert(slot, bound);
        Ok(())
    }
    /// The venue reports a fill on one of the desk's own orders.
    #[allow(clippy::too_many_arguments)]
    fn filled(
        &mut self,
        t: &Transition,
        origin: &str,
        order: &str,
        side: Side,
        price: &Q,
        quantity: &Q,
        fee: &Q,
        out: &mut Vec<Emitted>,
    ) -> Result<(), String> {
        let Some((key, id)) = self.orders.get(&(origin.to_owned(), order.to_owned())) else {
            return Err("fill on an order the fold did not issue".into());
        };
        let w = self.windows.get_mut(key).ok_or("own fill after its market was interrupted")?;
        let trial = w
            .trials
            .iter_mut()
            .find(|trial| trial.id == *id)
            .ok_or("own fill after its last registered delay")?;
        // The venue's stated fee is the charge; the principal is its price.
        let posted = match w.venue.as_deref() {
            Some(venue) => {
                let terms = venue.terms();
                let unit = match venue {
                    Venue::Claim(_) => match terms.award_funding()?.outlay(side, price) {
                        exact::opt::Opt::Some { value } => value,
                        exact::opt::Opt::None => {
                            return Err("own fill outside the native payout range".into())
                        }
                    },
                    Venue::Delivery(..) => match side {
                        Side::Buy => price.mul(&terms.contract_size),
                        Side::Sell => price.mul(&terms.contract_size).neg(),
                    },
                };
                Some(exact::funding::fill_debit(quantity, &unit, fee, &terms.balance_grid).neg())
            }
            None => None,
        };
        trial.quantity = trial.quantity.add(quantity);
        trial.paid = match (&trial.paid, posted) {
            (Some(paid), Some(posted)) => Some(paid.add(&posted)),
            _ => None,
        };
        trial.witness = Some(t.cut);
        let elapsed = t
            .stamp
            .monotonic_ns
            .checked_sub(trial.action.at.monotonic_ns)
            .ok_or("own fill stamped before its order")?;
        let mut terms = Terms {
            venue: w.venue.as_deref(),
            unpriced: &mut self.unpriced,
        };
        out.push(Emitted::Label(Box::new(tagged(
            trial.id,
            trial.fill(&mut terms),
            t.cut,
            elapsed,
            false,
            t.cut,
            true,
        ))));
        Ok(())
    }

    /// Step once after the canonical transition, using the view at exactly its cut.
    pub fn step(&mut self, view: &View, t: &Transition) -> Result<Vec<Emitted>, String> {
        if t.cut.checked_add(1) != Some(view.cut_u64()) {
            return Err("future view for market observation".into());
        }
        let mut out = Vec::new();
        let now = t.stamp.monotonic_ns;
        let mut updates = BTreeMap::new();
        let mut notices = BTreeMap::new();
        for op in &t.ops {
            if let Op::RetireSessionBooks = op {
                out.extend(self.interrupt(t.cut));
            }
            if let Op::RetireStreamBooks { origin, stream_id } = op {
                let keys = self
                    .windows
                    .iter()
                    .filter(|(key, w)| key.0 == *origin && w.stream == *stream_id)
                    .map(|(key, _)| key.clone())
                    .collect::<Vec<_>>();
                for key in keys {
                    self.censor(&key, t.cut, &mut out)
                }
                // A retired stream may have carried the origin's prints. Rests
                // still waiting on that origin are no longer observed.
                self.live.remove(origin);
                for (key, w) in &mut self.windows {
                    if key.0 == *origin {
                        for trial in &mut w.trials {
                            trial.covered &= trial.witness.is_some();
                        }
                    }
                }
            }
            if let Op::OrderEntered {
                key,
                listing,
                side,
                immediate,
                post_only,
                limit,
                quantity,
                decision,
                ..
            } = op
            {
                let mode = match (*immediate, *post_only) {
                    (true, false) => Ok(LimitMode::IOC),
                    (false, true) => Ok(LimitMode::POST_ONLY),
                    (false, false) => Ok(LimitMode::GTC),
                    (true, true) => Err("own order both immediate and resting only".to_owned()),
                };
                let decision = decision.as_ref().map(|d| DecisionKey {
                    tape: d.tape,
                    seq: d.seq,
                    cut: d.cut,
                    sha256: d.sha256,
                });
                let issued = match (listing, mode) {
                    (Some(listing), Ok(mode)) => self.register(
                        t, &key.0, listing, &key.2, decision, mode, *side, limit, quantity,
                    ),
                    (None, _) => Err("own order on a listing with no declaration".into()),
                    (Some(_), Err(reason)) => Err(reason),
                };
                match issued {
                    Ok(action) => out.push(action),
                    Err(reason) => *self.refusals.entry(reason).or_default() += 1,
                }
            }
            if let Op::RetireSubscription {
                origin,
                listing,
                stream_id,
                ..
            } = op
            {
                let key = (origin.clone(), scoped_key(listing.id()));
                if self
                    .windows
                    .get(&key)
                    .is_some_and(|w| w.stream == *stream_id)
                {
                    self.censor(&key, t.cut, &mut out)
                }
            }
            let Some(event) = op.event() else { continue };
            if let Event::Determination { listing, .. } | Event::SettlementFinalized { listing } =
                event
            {
                notices.insert(scoped_key(listing.id()), listing);
            }
            if let Event::BookSnapshot {
                origin, listing, ..
            }
            | Event::BookUpdates {
                origin, listing, ..
            } = event
            {
                updates.insert((origin.clone(), scoped_key(listing.id())), listing);
            }
            if let Event::OrderState {
                origin,
                order_id,
                client_order_id,
                ..
            } = event
            {
                if let Err(reason) = self.own(origin, order_id, client_order_id) {
                    *self.refusals.entry(reason).or_default() += 1;
                }
            }
            if let Event::Fill {
                origin,
                order_id,
                side,
                price,
                qty,
                fee,
                ..
            } = event
            {
                if let Err(reason) =
                    self.filled(t, origin, order_id, *side, price, qty, fee, &mut out)
                {
                    *self.refusals.entry(reason).or_default() += 1;
                }
            }
            if let Event::TradePrint {
                origin,
                listing,
                price,
                trade_id,
                qty,
                ..
            } = event
            {
                let key = (origin.clone(), scoped_key(listing.id()));
                if trade_id.is_empty()
                    || !self
                        .prints
                        .insert((origin.clone(), key.1.clone(), trade_id.clone()))
                {
                    continue;
                }
                self.live.insert(origin.clone());
                self.last.insert(key.clone(), price.clone());
                if let Some(w) = self.windows.get_mut(&key) {
                    for trial in &mut w.trials {
                        if trial.own || trial.action.mode.immediate() {
                            continue;
                        }
                        // An observed print strictly through the price is a distinct event
                        // from a queue fill. A trade at the price says nothing about priority.
                        let a = &trial.action;
                        let through = price.compare(&a.limit)
                            == if a.side == Side::Buy {
                                Cmp::Less
                            } else {
                                Cmp::Greater
                            };
                        if through && a.at.monotonic_ns < now && qty.is_positive() {
                            trial.flow.push_back((now, t.cut, qty.clone()));
                        }
                    }
                }
            }
        }
        for (key, listing) in notices {
            for market in self
                .windows
                .keys()
                .filter(|m| m.1 == key)
                .cloned()
                .collect::<Vec<_>>()
            {
                self.censor(&market, t.cut, &mut out);
            }
            self.grade(view, listing, t.cut, &mut out);
        }
        for (key, listing) in updates {
            let Some(book) = view.book(&key.0, listing) else {
                self.censor(&key, t.cut, &mut out);
                continue;
            };
            // A receipt that left the standing book as it was (a top-of-book
            // quote, another socket's copy, a redelivered update) is no
            // change to it: the paths standing on that book go on.
            if book.cut != t.cut {
                continue;
            }
            let depth = Depth::at(book);
            if self.windows.get(&key).is_some_and(|w| {
                w.stream != book.stream_id
                    || w.epoch != book.epoch
                    || w.run != book.sequence_run()
                    || w.stamp > now
            }) {
                self.censor(&key, t.cut, &mut out);
            }
            let w = self.windows.entry(key.clone()).or_insert_with(|| Window {
                stream: book.stream_id,
                epoch: book.epoch,
                run: book.sequence_run(),
                stamp: now,
                depth: depth.clone(),
                venue: None,
                lot: None,
                trials: Vec::new(),
            });
            let mut terms = Terms {
                venue: w.venue.as_deref(),
                unpriced: &mut self.unpriced,
            };
            for trial in &mut w.trials {
                // Close strict earlier horizons against the book which actually stood
                // then. The following update proves continuity; it is not the old price.
                if let Some(before) = now.checked_sub(1) {
                    trial.emit(&mut terms, before, t.cut, &w.depth, false, &mut out);
                }
                // The window was closed above if its clock ran backwards, so
                // every standing trial was issued at or before this instant.
                let elapsed = now.checked_sub(trial.action.at.monotonic_ns);
                if let (true, Some(elapsed)) = (trial.update(&depth), elapsed) {
                    // The fillable quantity fell at this instant: the fill at
                    // every later delay follows from this row and the next.
                    out.push(Emitted::Label(Box::new(tagged(
                        trial.id,
                        trial.fill(&mut terms),
                        t.cut,
                        elapsed,
                        false,
                        t.cut,
                        true,
                    ))));
                }
                trial.emit(&mut terms, now, t.cut, &depth, false, &mut out);
            }
            w.trials
                .retain(|trial| trial.cursor < trial.action.horizons.len());
            w.depth = depth;
            w.stamp = now;
            if view.payout_fix(listing).is_some() {
                continue;
            }
            if let Err(reason) = self.launch(view, t, book, &key, &mut out) {
                *self.refusals.entry(reason).or_default() += 1;
            }
        }
        Ok(out)
    }
}
