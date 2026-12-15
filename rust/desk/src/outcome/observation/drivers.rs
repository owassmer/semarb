//! Open-universe predictive discovery from declared `View` contract metadata
//! and scale-invariant empirical 1:1 return coherence. Zero static ticker,
//! venue, or alias tables. None of these statistical relationships move
//! collateral, convert cash, or remove a settlement world.
use super::{f, instant_ns, q_f64, Law, Path, Series};
use crate::outcome::upstream::Lognormal;
use exact::{
    name::{Agreement, Scoped},
    schema::{Param, ParamValue},
    unit::{Dimension, UnitSpec},
};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use view::{scoped_key, Event, Folded, GuardSource, Key, QuoteGuard};

pub(super) mod hypothesis;
mod surface;
mod transport;

// classified(wire_fact): the annual IV convention is 365 twenty-four-hour days.
const YEAR: f64 = 31_536_000.0;
// classified(estimated_band): annualized 20%-120% cold-start vol envelope before first returns or IV.
pub(super) const INITIAL_VARIANCE: (f64, f64) = (0.20 * 0.20 / YEAR, 1.20 * 1.20 / YEAR);
// classified(estimated_band): prior precision of empirical calibration, in independent windows.
pub(super) const PRIOR_WINDOWS: f64 = 32.0;
// classified(estimated_band): 50 bp residual schedule-alignment risk prior to System One confirmation.
pub(super) const SCHEDULE_RISK: f64 = 0.005;
// classified(estimated_band): 50 bp non-executable quote priority and staleness buffer.
pub(super) const QUOTE_EXECUTION_BUFFER: f64 = 0.005;
// classified(estimated_band): short-horizon jump/model-failure prior floor (50 bp).
const JUMP_FLOOR: f64 = 0.005;
// classified(estimated_band): multi-day jump/model-failure prior ceiling (250 bp).
const JUMP_CAP: f64 = 0.025;
// classified(wire_fact): seconds in an hour.
const HOUR_SECONDS: f64 = 3600.0;
// classified(estimated_band): 1 bp minimum benchmark move before evaluating empirical return coherence.
const MIN_DISCOVERY_MOVE: f64 = 0.0001;
// classified(wire_fact): minimum interval between empirical coherence sweeps per series (1 second).
const DISCOVERY_CADENCE_MS: i64 = 1000;
// classified(wire_fact): 5-second active book recency window bounding empirical candidate scans.
const RECENT_BOOK_WINDOW_NS: u64 = 5_000_000_000;
// classified(estimated_band): same-numeraire 1:1 linear scale band [0.90, 1.10] admitting spot/perps/futures carry while rejecting options/binaries.
const SAME_QUOTE_LINEAR_LO: f64 = 0.90;
// classified(estimated_band): same-numeraire 1:1 linear scale band [0.90, 1.10].
const SAME_QUOTE_LINEAR_HI: f64 = 1.10;
// classified(estimated_band): strict cross-quote parity band [0.98, 1.02] admitting USD<->USDT/USDC parity while rejecting FX/crypto cross-quotes.
const CROSS_QUOTE_PARITY_LO: f64 = 0.98;
// classified(estimated_band): strict cross-quote parity band [0.98, 1.02].
const CROSS_QUOTE_PARITY_HI: f64 = 1.02;
// classified(estimated_band): minimum relative precision (5% of best predictor) to include a secondary lead venue.
const MIN_LEAD_RELATIVE_PRECISION: f64 = 0.05;
// classified(wire_fact): lower clamp protecting logarithms from zero risk.
const RISK_FLOOR: f64 = 1e-12;
// classified(wire_fact): upper risk bound for two-sided betting e-processes.
const RISK_CEIL: f64 = 0.5;

/// Horizon-scaled jump/model-failure prior mass, shrinking cleanly as calibrated trials accumulate.
pub(super) fn jump_mass(exposure_seconds: f64, trials: u64) -> f64 {
    let hours = (exposure_seconds.max(0.0) / HOUR_SECONDS).sqrt();
    let base = (JUMP_FLOOR * (1.0 + hours)).min(JUMP_CAP);
    base * (PRIOR_WINDOWS / (PRIOR_WINDOWS + f(trials)))
}

/// Beta(0.25, 99.75) disagreement model on two readings of the same declared publisher,
/// plus 1.5 posterior standard deviations (~1.0% at 0/0, <0.5% at 0/100, jumping sharply on any miss).
pub(super) fn measurement_error(misses: u64, n: u64) -> f64 {
    // classified(estimated_band): Beta(0.25, 99.75) agreement prior plus 1.5 posterior SDs
    let alpha = 0.25_f64;
    // classified(estimated_band): prior effective sample size
    let prior_n = 100.0_f64;
    // classified(estimated_band): posterior SD multiplier
    let z = 1.5_f64;
    let count = f(n) + prior_n;
    let p = (f(misses) + alpha) / count;
    (p + z * (p * (1.0 - p) / (count + 1.0)).sqrt()).min(1.0)
}

#[derive(Clone, Default)]
struct BookMeta {
    base: Option<String>,
    quote: Option<String>,
    contract_size: Option<f64>,
    direct_series: Option<Vec<u8>>,
    has_legs: bool,
}

fn param_value<'a>(params: &'a [Param], label: &[u8]) -> Option<&'a ParamValue> {
    let mut found = params.iter().filter(|p| p.quantity.id().code() == label);
    let first = &found.next()?.value;
    found.all(|p| p.value == *first).then_some(first)
}

fn param_text(params: &[Param], label: &[u8]) -> Option<String> {
    let bytes = match param_value(params, label)? {
        ParamValue::Asset { asset } => asset.id().code(),
        ParamValue::Quantity { quantity } => quantity.id().code(),
        ParamValue::Inline { text, .. } => text.bytes(),
        ParamValue::Scalar { .. }
        | ParamValue::Instant { .. }
        | ParamValue::Flag { .. }
        | ParamValue::Legs { .. }
        | ParamValue::Agreement { .. }
        | ParamValue::Source { .. } => return None,
    };
    let Ok(text) = std::str::from_utf8(bytes) else {
        return None;
    };
    (!text.is_empty()).then(|| text.to_owned())
}

fn param_scalar(params: &[Param], label: &[u8]) -> Option<f64> {
    let ParamValue::Scalar { value } = param_value(params, label)? else {
        return None;
    };
    let v = q_f64(value);
    (v.is_finite() && v > 0.0).then_some(v)
}

fn extract_book_meta(params: &[Param], has_legs: bool) -> BookMeta {
    if has_legs {
        return BookMeta {
            has_legs: true,
            ..BookMeta::default()
        };
    }
    let contract_size = param_scalar(params, b"contract_size");
    let mut base = param_text(params, b"base_currency")
        .or_else(|| param_text(params, b"base currency"))
        .or_else(|| param_text(params, b"contract_root_unit"))
        .map(|s| s.to_ascii_uppercase());
    let mut quote = param_text(params, b"quote_currency")
        .or_else(|| param_text(params, b"counter currency"))
        .or_else(|| param_text(params, b"settlement currency"))
        .map(|s| s.to_ascii_uppercase());
    let mut direct_series = None;
    if let Some(raw_underlying) = param_text(params, b"underlying_ticker") {
        direct_series = Some(raw_underlying.to_ascii_lowercase().into_bytes());
        if base.is_none() {
            if let Some((lhs, rhs)) = raw_underlying.split_once('/') {
                let b = match lhs.rsplit_once('.') {
                    Some((_, tail)) => tail,
                    None => lhs,
                };
                if !b.is_empty() {
                    base = Some(b.to_ascii_uppercase());
                }
                if quote.is_none() && !rhs.is_empty() {
                    quote = Some(rhs.to_ascii_uppercase());
                }
            } else if raw_underlying.split_once('_').is_none() {
                base = Some(raw_underlying.to_ascii_uppercase());
            }
        }
    }
    if let Some(fam) = param_text(params, b"instrument family")
        .or_else(|| param_text(params, b"uly"))
    {
        if let Some((lhs, rhs)) = fam.split_once('-') {
            if base.is_none() && !lhs.is_empty() {
                base = Some(lhs.to_ascii_uppercase());
            }
            if quote.is_none() && !rhs.is_empty() {
                quote = Some(rhs.to_ascii_uppercase());
            }
        }
    }
    BookMeta {
        base,
        quote,
        contract_size,
        direct_series,
        has_legs: false,
    }
}

fn unit_counter(units: &BTreeMap<Series, UnitSpec>, target: &Series) -> Option<String> {
    let unit = units.get(target)?;
    let Dimension::Asset { asset } = unit.numerator() else {
        return None;
    };
    match std::str::from_utf8(asset.id().code()) {
        Ok(text) => Some(text.to_ascii_uppercase()),
        Err(_) => None,
    }
}

/// Derive canonical `(base, counter)` for any published series from its own declared
/// `UnitSpec`, declared listing aliases (`index_symbol` + `asset_symbol`), and
/// delimiter structure (`/` or `_<TAG>`). Zero hardcoded coin or commodity lists.
fn series_coordinate(
    target: &Series,
    units: &BTreeMap<Series, UnitSpec>,
    aliases: &BTreeMap<Vec<u8>, (String, String)>,
) -> Option<(String, String)> {
    let counter_from_unit = unit_counter(units, target);
    if let Some((b, c)) = aliases.get(&target.id.to_ascii_lowercase()) {
        let counter = match counter_from_unit {
            Some(u) => u,
            None => c.clone(),
        };
        return Some((b.clone(), counter));
    }
    let Ok(id_str) = std::str::from_utf8(&target.id) else {
        return None;
    };
    // 1. Slash-delimited benchmark grammar (`<Category>[.<Sub>].<BASE>/<QUOTE>`, e.g. Pyth).
    if let Some((lhs, rhs)) = id_str.split_once('/') {
        let base_tok = match lhs.rsplit_once('.') {
            Some((_, tail)) => tail,
            None => lhs,
        };
        if !base_tok.is_empty() && !rhs.is_empty() {
            let counter = match counter_from_unit {
                Some(u) => u,
                None => rhs.to_ascii_uppercase(),
            };
            return Some((base_tok.to_ascii_uppercase(), counter));
        }
    }
    // 2. Underscore-tagged `<BASE><COUNTER>_<TAG>` where `<COUNTER>` is the series' own declared unit.
    if let (Some((head, _tag)), Some(counter)) = (id_str.split_once('_'), counter_from_unit) {
        if head.len() > counter.len() {
            let split = head.len() - counter.len();
            if head[split..].eq_ignore_ascii_case(&counter) {
                let base_tok = &head[..split];
                if !base_tok.is_empty() && base_tok.bytes().all(|b| b.is_ascii_alphanumeric()) {
                    return Some((base_tok.to_ascii_uppercase(), counter));
                }
            }
        }
    }
    None
}

struct Touch {
    guard: QuoteGuard,
    bid: f64,
    ask: f64,
    cut: u64,
    wall_ns: u64,
}

fn touch(market: &view::Market, origin: &str, instrument: &Agreement) -> Option<Touch> {
    let book = market.book(origin, instrument);
    let top = market.top(origin, instrument);
    let (bid, ask, cut, stamp) = match (book, top) {
        (Some(b), t) if t.is_none_or(|q| q.cut <= b.cut) => {
            (b.bids.first()?, b.asks.first()?, b.cut, b.updated_at)
        }
        (_, Some(t)) => (t.bids.first()?, t.asks.first()?, t.cut, t.updated_at),
        _ => return None,
    };
    if !bid.qty.is_positive()
        || !ask.qty.is_positive()
        || bid.price.compare(&ask.price) == exact::num::Cmp::Greater
    {
        return None;
    }
    Some(Touch {
        cut,
        wall_ns: stamp.wall_ns,
        bid: q_f64(&bid.price),
        ask: q_f64(&ask.price),
        guard: QuoteGuard {
            source: GuardSource::Book {
                origin: origin.to_owned(),
                listing: instrument.clone(),
            },
            low: Some(bid.price),
            high: Some(ask.price),
        },
    })
}

#[derive(Clone, Copy)]
struct Midpoint {
    value: f64,
    cut: u64,
    wall_ns: u64,
}

/// Live midpoint snapshot across all active books on the SHM overlay (zero static list).
#[derive(Clone, Default)]
pub(super) struct Anchors(BTreeMap<(String, Key), Midpoint>);

impl Anchors {
    pub(super) fn new(market: Option<&view::Market>) -> Self {
        let mut out = Self::default();
        if let Some(m) = market {
            for cell in m.cells() {
                if let Some(t) = touch(m, &cell.origin, &cell.listing) {
                    if t.bid > 0.0 {
                        // classified(wire_fact): arithmetic midpoint coefficient
                        let half = 0.5_f64;
                        out.0.insert(
                            (cell.origin.clone(), scoped_key(cell.listing.id())),
                            Midpoint {
                                value: (t.bid + t.ask) * half,
                                cut: t.cut,
                                wall_ns: t.wall_ns,
                            },
                        );
                    }
                }
            }
        }
        out
    }

    pub(super) fn book(
        &mut self,
        origin: &str,
        listing: &Agreement,
        top: tape::shm::changes::Top,
        made: tape::shm::changes::Made,
    ) {
        let key = (origin.to_owned(), scoped_key(listing.id()));
        let mid = match (top.held, top.bid, top.ask) {
            (true, Some(bid), Some(ask))
                if bid.quantity > 0 && ask.quantity > 0 && bid.price > 0 =>
            {
                let price = |level: tape::shm::changes::Level| {
                    // classified(wire_fact): cell prices are decimal integers scaled by 10^price_scale
                    let ten = 10.0_f64;
                    super::fi(level.price) / ten.powi(i32::from(level.price_scale))
                };
                let (b, a) = (price(bid), price(ask));
                // classified(wire_fact): arithmetic midpoint coefficient
                let half = 0.5_f64;
                (b <= a).then_some(Midpoint {
                    value: (b + a) * half,
                    cut: made.receipt,
                    wall_ns: made.wall_ns,
                })
            }
            _ => None,
        };
        match mid {
            Some(m) => {
                self.0.insert(key, m);
            }
            None => {
                self.0.remove(&key);
            }
        }
    }
}

/// Anytime-valid Ville betting e-process testing H0: book moves do NOT reduce
/// squared log-return prediction error below the null ("no change") baseline.
/// Uses bounded scale-invariant score `x_k = (r_k^2 - e_k^2) / (r_k^2 + e_k^2) in [-1, 1]`
/// and strictly F_{k-1}-predictable Kelly bets `lambda_k in [0, 1/2]`.
/// Zero magic trial-count or error-share cutoffs: promotion occurs iff `E_n >= M / alpha`
/// under exact Ville + union-bound FWER control at the head's declared `risk = alpha`.
#[derive(Default, Clone)]
struct EProcess {
    trials: u64,
    log_e: f64,
    sum_x: f64,
    sum_x2: f64,
    sum_r2: f64,
    sum_e2: f64,
    refuted: bool,
}

impl EProcess {
    fn update(&mut self, r: f64, m: f64, risk: f64) {
        if self.refuted {
            return;
        }
        let e = m - r;
        let r2 = r * r;
        let e2 = e * e;
        let denom = r2 + e2;
        if !(denom.is_finite() && denom > 0.0) {
            return;
        }
        let x = (r2 - e2) / denom;
        // classified(wire_fact): predictable Kelly betting fraction bounded to [0, 1/2] so 1 + lambda * x >= 1/2 > 0
        let half = 0.5_f64;
        let lambda = ((self.sum_x.max(0.0) + half) / (self.sum_x2 + 1.0)).clamp(0.0, half);
        self.log_e += (lambda * x).ln_1p();
        self.trials += 1;
        self.sum_x += x;
        self.sum_x2 += x * x;
        self.sum_r2 += r2;
        self.sum_e2 += e2;
        let alpha = risk.clamp(RISK_FLOOR, RISK_CEIL);
        if self.log_e <= alpha.ln() {
            self.refuted = true;
        }
    }

    fn is_promoted(&self, hypotheses: usize, risk: f64) -> bool {
        if self.refuted || self.trials == 0 || self.sum_e2 >= self.sum_r2 {
            return false;
        }
        let alpha = risk.clamp(RISK_FLOOR, RISK_CEIL);
        let threshold = (super::fu(hypotheses.max(1)) / alpha).ln();
        self.log_e >= threshold
    }
}

#[derive(Default, Clone)]
struct Basis {
    reference_ms: i64,
    cut: u64,
    price: f64,
    reference: f64,
    reference_error: f64,
    error: f64,
    trials: u64,
    eproc: EProcess,
}

/// Online scale-invariant empirical return-coherence accumulator backed by an
/// anytime-valid Ville betting e-process. Nominating step `t_0` contributes zero
/// wealth to `eproc` (eliminating selection bias); strictly subsequent ticks `t_1..`
/// drive promotion at exact `E_n >= M / alpha`.
#[derive(Default, Clone)]
struct Coherence {
    last_ms: i64,
    cut: u64,
    last_spot: f64,
    last_ratio: f64,
    eproc: EProcess,
}

impl Coherence {
    fn is_promoted(&self, hypotheses: usize, risk: f64) -> bool {
        self.eproc.is_promoted(hypotheses, risk)
    }

    fn as_basis(&self) -> Basis {
        let n = f(self.eproc.trials.max(1));
        Basis {
            reference_ms: self.last_ms,
            cut: self.cut,
            price: self.last_ratio,
            reference: self.last_spot,
            reference_error: self.eproc.sum_r2 / n,
            error: self.eproc.sum_e2 / n,
            trials: self.eproc.trials,
            eproc: self.eproc.clone(),
        }
    }
}

/// Declaration-derived metadata catalog wrapped in `Arc` so `Head::snapshot` and
/// `evidence.obs.clone()` are O(1) zero-copy on 160k+ listing universes.
#[derive(Default, Clone)]
struct Catalog {
    book_meta: BTreeMap<Key, BookMeta>,
    series_aliases: BTreeMap<Vec<u8>, (String, String)>,
    asset_price_listings: BTreeSet<Key>,
    fixing_hint_listings: BTreeSet<Key>,
    agreement_fixing_hint: BTreeSet<Key>,
    agreement_parents: BTreeMap<Key, Vec<Key>>,
    origins_of_key: BTreeMap<Key, BTreeSet<String>>,
    price_books: BTreeSet<(String, Key)>,
    opaque_books: BTreeSet<(String, Key)>,
    by_base: BTreeMap<String, BTreeSet<(String, Key)>>,
    by_direct_series: BTreeMap<Vec<u8>, BTreeSet<(String, Key)>>,
}

#[derive(Clone)]
pub(super) struct Public {
    catalog: Arc<Catalog>,
    risk: f64,
    opaque_last: BTreeMap<(String, Key), (i64, u64, f64)>,
    recent_opaque: BTreeMap<(String, Key), u64>,
    basis: BTreeMap<(Series, String, Key), Basis>,
    coherence: BTreeMap<(Series, String, Key), Coherence>,
    last_discovery: BTreeMap<Series, (i64, f64)>,
}

impl Default for Public {
    fn default() -> Self {
        Self::new(RISK_CEIL)
    }
}

impl Public {
    pub(super) fn new(risk: f64) -> Self {
        Self {
            catalog: Arc::default(),
            risk: risk.clamp(RISK_FLOOR, RISK_CEIL),
            opaque_last: BTreeMap::new(),
            recent_opaque: BTreeMap::new(),
            basis: BTreeMap::new(),
            coherence: BTreeMap::new(),
            last_discovery: BTreeMap::new(),
        }
    }

    pub(super) fn has_declarations(&self) -> bool {
        !self.catalog.book_meta.is_empty()
    }

    pub(super) fn is_asset_price_listing(&self, key: &Key) -> bool {
        self.catalog.asset_price_listings.contains(key)
    }

    pub(super) fn has_fixing_hint(&self, key: &Key) -> bool {
        if self.catalog.fixing_hint_listings.contains(key)
            || self.catalog.agreement_fixing_hint.contains(key)
        {
            return true;
        }
        // Walk up to 4 parent agreement hops (e.g. market -> event -> series) matching View::inherit.
        // classified(wire_fact): maximum transitive parent-agreement depth (market -> event -> series -> root)
        let max_depth = 4_usize;
        let mut frontier: Vec<&Key> = match self.catalog.agreement_parents.get(key) {
            Some(parents) => parents.iter().collect(),
            None => return false,
        };
        for _ in 0..max_depth {
            if frontier.is_empty() {
                break;
            }
            let mut next = Vec::new();
            for parent in frontier {
                if self.catalog.agreement_fixing_hint.contains(parent) {
                    return true;
                }
                if let Some(gp) = self.catalog.agreement_parents.get(parent) {
                    next.extend(gp.iter());
                }
            }
            frontier = next;
        }
        false
    }

    pub(super) fn declare_agreement(&mut self, agreement: &Agreement, params: &[Param]) {
        let key = scoped_key(agreement.id());
        let mut has_hint = false;
        let mut parents = Vec::new();
        for p in params {
            if matches!(
                p.quantity.id().code(),
                b"asset_price_market_type"
                    | b"index_symbol"
                    | b"underlying_ticker"
                    | b"settlement_sources"
                    | b"settlement_source"
                    | b"settlement source"
                    | b"primary rules"
                    | b"secondary rules"
            ) {
                has_hint = true;
            }
            if let ParamValue::Agreement { agreement: parent } = &p.value {
                let pk = scoped_key(parent.id());
                if pk != key && !parents.contains(&pk) {
                    parents.push(pk);
                }
            }
        }
        if !has_hint && parents.is_empty() {
            return;
        }
        let cat = Arc::make_mut(&mut self.catalog);
        if has_hint {
            cat.agreement_fixing_hint.insert(key.clone());
        }
        if !parents.is_empty() {
            let entry = cat.agreement_parents.entry(key).or_default();
            for pk in parents {
                if !entry.contains(&pk) {
                    entry.push(pk);
                }
            }
        }
    }

    fn index_book(&mut self, origin: &str, key: &Key, wall_ns: u64) {
        let entry = (origin.to_owned(), key.clone());
        if self.catalog.price_books.contains(&entry) {
            if self.catalog.opaque_books.contains(&entry) {
                self.recent_opaque.insert(entry, wall_ns);
            }
            return;
        }
        if self
            .catalog
            .book_meta
            .get(key)
            .is_some_and(|m| m.has_legs)
        {
            return;
        }
        let cat = Arc::make_mut(&mut self.catalog);
        if let Some(meta) = cat.book_meta.get(key) {
            if meta.has_legs {
                return;
            }
            cat.price_books.insert(entry.clone());
            cat.origins_of_key
                .entry(key.clone())
                .or_default()
                .insert(origin.to_owned());
            let mut linked = false;
            if let Some(base) = &meta.base {
                cat.by_base
                    .entry(base.clone())
                    .or_default()
                    .insert(entry.clone());
                linked = true;
            }
            if let Some(direct) = &meta.direct_series {
                cat.by_direct_series
                    .entry(direct.clone())
                    .or_default()
                    .insert(entry.clone());
                linked = true;
            }
            if linked {
                cat.opaque_books.remove(&entry);
                self.recent_opaque.remove(&entry);
            } else {
                cat.opaque_books.insert(entry.clone());
                self.recent_opaque.insert(entry, wall_ns);
            }
            return;
        }
        // Unlisted / undeclared books never guess base/quote from ticker bytes:
        // they enter Layer B for anytime-valid empirical e-process discovery.
        cat.price_books.insert(entry.clone());
        cat.origins_of_key
            .entry(key.clone())
            .or_default()
            .insert(origin.to_owned());
        cat.opaque_books.insert(entry.clone());
        self.recent_opaque.insert(entry, wall_ns);
    }

    pub(super) fn declare_listing(&mut self, listing: &Agreement, params: &[Param], has_legs: bool) {
        let key = scoped_key(listing.id());
        let mut has_apt = false;
        let mut has_hint = false;
        let mut parents = Vec::new();
        for p in params {
            match p.quantity.id().code() {
                b"asset_price_market_type" => {
                    has_apt = true;
                    has_hint = true;
                }
                b"index_symbol"
                | b"underlying_ticker"
                | b"settlement_sources"
                | b"settlement_source"
                | b"settlement source"
                | b"primary rules"
                | b"secondary rules" => {
                    has_hint = true;
                }
                _ => {}
            }
            if let ParamValue::Agreement { agreement: parent } = &p.value {
                let pk = scoped_key(parent.id());
                if pk != key && !parents.contains(&pk) {
                    parents.push(pk);
                }
            }
        }
        let meta = extract_book_meta(params, has_legs);
        let cat = Arc::make_mut(&mut self.catalog);
        if has_apt {
            cat.asset_price_listings.insert(key.clone());
        }
        if has_hint {
            cat.fixing_hint_listings.insert(key.clone());
        }
        if !parents.is_empty() {
            let entry = cat.agreement_parents.entry(key.clone()).or_default();
            for pk in parents {
                if !entry.contains(&pk) {
                    entry.push(pk);
                }
            }
        }
        if let (Some(idx), Some(sym)) = (
            param_text(params, b"index_symbol"),
            param_text(params, b"asset_symbol").or_else(|| param_text(params, b"base_currency")),
        ) {
            let ccy = match param_text(params, b"asset_price_currency")
                .or_else(|| param_text(params, b"quote_currency"))
            {
                Some(c) => c.to_ascii_uppercase(),
                None => String::new(),
            };
            cat.series_aliases.insert(
                idx.to_ascii_lowercase().into_bytes(),
                (sym.to_ascii_uppercase(), ccy),
            );
        }
        cat.book_meta.insert(key.clone(), meta);
        if has_legs {
            if let Some(origins) = cat.origins_of_key.remove(&key) {
                for o in origins {
                    let pair = (o, key.clone());
                    cat.price_books.remove(&pair);
                    cat.opaque_books.remove(&pair);
                    self.opaque_last.remove(&pair);
                    self.recent_opaque.remove(&pair);
                }
                for books in cat.by_base.values_mut() {
                    books.retain(|(_, k)| k != &key);
                }
                for books in cat.by_direct_series.values_mut() {
                    books.retain(|(_, k)| k != &key);
                }
                self.basis.retain(|(_, _, k), _| k != &key);
                self.coherence.retain(|(_, _, k), _| k != &key);
            }
        } else if let Some(origins) = cat.origins_of_key.get(&key).cloned() {
            for o in origins {
                let entry = (o, key.clone());
                if let Some(m) = cat.book_meta.get(&key) {
                    let mut linked = false;
                    if let Some(base) = &m.base {
                        cat.by_base
                            .entry(base.clone())
                            .or_default()
                            .insert(entry.clone());
                        linked = true;
                    }
                    if let Some(direct) = &m.direct_series {
                        cat.by_direct_series
                            .entry(direct.clone())
                            .or_default()
                            .insert(entry.clone());
                        linked = true;
                    }
                    if linked {
                        cat.opaque_books.remove(&entry);
                        self.recent_opaque.remove(&entry);
                    } else {
                        cat.opaque_books.insert(entry);
                    }
                }
            }
        }
    }

    pub(super) fn reset_basis(&mut self) {
        self.basis.clear();
        self.coherence.clear();
        self.opaque_last.clear();
        self.recent_opaque.clear();
        self.last_discovery.clear();
    }

    pub(super) fn retire(
        &mut self,
        anchors: &mut Anchors,
        origin: &str,
        listing: Option<&Agreement>,
    ) {
        let applies = |who: &str, key: &Key| {
            who == origin
                && listing.is_none_or(|id| id.id().registry() == key.0 && id.id().code() == key.1)
        };
        anchors.0.retain(|(who, key), _| !applies(who, key));
        self.basis.retain(|(_, who, key), _| !applies(who, key));
        self.coherence.retain(|(_, who, key), _| !applies(who, key));
        self.opaque_last.retain(|(who, key), _| !applies(who, key));
        self.recent_opaque.retain(|(who, key), _| !applies(who, key));
        let cat = Arc::make_mut(&mut self.catalog);
        cat.price_books.retain(|(who, key)| !applies(who, key));
        cat.opaque_books.retain(|(who, key)| !applies(who, key));
        if let Some(id) = listing {
            let k = scoped_key(id.id());
            if let Some(origins) = cat.origins_of_key.get_mut(&k) {
                origins.remove(origin);
                if origins.is_empty() {
                    cat.origins_of_key.remove(&k);
                }
            }
        } else {
            cat.origins_of_key.retain(|_, origins| {
                origins.remove(origin);
                !origins.is_empty()
            });
        }
        for books in cat.by_base.values_mut() {
            books.retain(|(who, key)| !applies(who, key));
        }
        for books in cat.by_direct_series.values_mut() {
            books.retain(|(who, key)| !applies(who, key));
        }
    }

    pub(super) fn digest(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"semarb:observation-public:v3");
        let hypotheses = self.catalog.opaque_books.len();
        for ((series, origin, key), b) in &self.basis {
            if b.eproc.refuted {
                continue;
            }
            h.update(origin.len().to_le_bytes());
            h.update(origin.as_bytes());
            for field in [
                &series.publisher.0,
                &series.publisher.1,
                &series.id,
                &key.0,
                &key.1,
            ] {
                h.update(field.len().to_le_bytes());
                h.update(field);
            }
            h.update(b.cut.to_le_bytes());
            h.update(b.reference_ms.to_le_bytes());
            h.update(b.price.to_le_bytes());
            h.update(b.reference.to_le_bytes());
            h.update(b.reference_error.to_le_bytes());
            h.update(b.error.to_le_bytes());
            h.update(b.trials.to_le_bytes());
        }
        for ((series, origin, key), c) in &self.coherence {
            if !c.is_promoted(hypotheses, self.risk) {
                continue;
            }
            h.update(b"coh");
            h.update(origin.len().to_le_bytes());
            h.update(origin.as_bytes());
            for field in [
                &series.publisher.0,
                &series.publisher.1,
                &series.id,
                &key.0,
                &key.1,
            ] {
                h.update(field.len().to_le_bytes());
                h.update(field);
            }
            h.update(c.cut.to_le_bytes());
            h.update(c.last_ms.to_le_bytes());
            h.update(c.last_ratio.to_le_bytes());
            h.update(c.eproc.trials.to_le_bytes());
            h.update(c.eproc.sum_r2.to_le_bytes());
            h.update(c.eproc.sum_e2.to_le_bytes());
        }
        h.finalize().into()
    }

    fn declared_books_for(
        &self,
        series: &Series,
        units: &BTreeMap<Series, UnitSpec>,
    ) -> Vec<(String, Key)> {
        let mut out = BTreeSet::new();
        let id_lower = series.id.to_ascii_lowercase();
        if let Some(direct) = self.catalog.by_direct_series.get(&id_lower) {
            out.extend(direct.iter().cloned());
        }
        if let Some((base, _)) = series_coordinate(series, units, &self.catalog.series_aliases) {
            if let Some(matched) = self.catalog.by_base.get(&base) {
                out.extend(matched.iter().cloned());
            }
        }
        out.into_iter().collect()
    }

    fn quote_compatible(
        &self,
        series: &Series,
        series_counter: Option<&str>,
        key: &Key,
        book_mid: f64,
        spot: f64,
    ) -> bool {
        let Some(meta) = self.catalog.book_meta.get(key) else {
            return false;
        };
        if meta.has_legs {
            return false;
        }
        // Direct declared series link (e.g. venue declares exact underlying_ticker == series.id).
        if meta
            .direct_series
            .as_deref()
            .is_some_and(|d| d == series.id.to_ascii_lowercase().as_slice())
        {
            return true;
        }
        let ratio_unit = book_mid / spot;
        let ratio_scaled = meta.contract_size.map(|cs| (book_mid / cs) / spot);
        let in_band = |lo: f64, hi: f64| {
            (lo..=hi).contains(&ratio_unit)
                || ratio_scaled.is_some_and(|r| (lo..=hi).contains(&r))
        };
        if let (Some(sc), Some(bq)) = (series_counter, meta.quote.as_deref()) {
            if sc == bq {
                // Same declared numeraire: enforce 1:1 economic scale (admits spot/perps/futures
                // carry while rejecting options and binary claims purely by price physics).
                return in_band(SAME_QUOTE_LINEAR_LO, SAME_QUOTE_LINEAR_HI);
            }
        }
        // Cross-quote or unstated quote currency: require strict parity [0.98, 1.02]
        // (admits USD<->USDT/USDC parity; rejects FX/crypto cross-quotes and options).
        in_band(CROSS_QUOTE_PARITY_LO, CROSS_QUOTE_PARITY_HI)
    }

    /// Anchor declared and empirically coherent leading books at the instant a
    /// benchmark becomes usable. Future book changes predict the next publication
    /// through log returns, invariant to quote currencies and contract multipliers.
    pub(super) fn record(
        &mut self,
        view: &Folded,
        events: &[Event],
        cut: u64,
        stamp: view::Stamp,
        paths: &BTreeMap<Series, Path>,
        units: &BTreeMap<Series, UnitSpec>,
    ) -> Result<(), String> {
        if self.catalog.price_books.is_empty() {
            for listing in view.resolved_listings() {
                let key = scoped_key(listing.agreement.id());
                if !self.catalog.book_meta.contains_key(&key) {
                    self.declare_listing(
                        &listing.agreement,
                        &listing.params,
                        !listing.legs.is_empty(),
                    );
                }
            }
            for cell in view.market.cells() {
                let key = scoped_key(cell.listing.id());
                if !self
                    .catalog
                    .book_meta
                    .get(&key)
                    .is_some_and(|m| m.has_legs)
                {
                    self.index_book(&cell.origin, &key, stamp.wall_ns);
                }
            }
        }
        for event in events {
            if let Event::ListingDeclared {
                listing,
                params,
                legs,
                ..
            } = event
            {
                self.declare_listing(listing, params, !legs.is_empty());
            } else if let Event::AgreementTerms { agreement, params } = event {
                self.declare_agreement(agreement, params);
            } else if let Event::BookSnapshot {
                origin, listing, ..
            }
            | Event::BookUpdates {
                origin, listing, ..
            } = event
            {
                let key = scoped_key(listing.id());
                if !self
                    .catalog
                    .book_meta
                    .get(&key)
                    .is_some_and(|m| m.has_legs)
                {
                    self.index_book(origin, &key, stamp.wall_ns);
                }
            }
        }
        self.record_at(
            |origin, key| {
                let id = Agreement::of(Scoped::of(&key.0, &key.1));
                let t = touch(&view.market, origin, &id)?;
                // classified(wire_fact): arithmetic midpoint coefficient
                let half = 0.5_f64;
                (t.bid > 0.0).then_some(Midpoint {
                    value: (t.bid + t.ask) * half,
                    cut: t.cut,
                    wall_ns: t.wall_ns,
                })
            },
            events,
            cut,
            stamp,
            paths,
            units,
        )
    }

    pub(super) fn publication(
        &mut self,
        anchors: &Anchors,
        event: &Event,
        cut: u64,
        stamp: view::Stamp,
        paths: &BTreeMap<Series, Path>,
        units: &BTreeMap<Series, UnitSpec>,
    ) -> Result<(), String> {
        // Ensure any live book present in anchors is indexed for Layer A/B lookup.
        for ((origin, key), mid) in &anchors.0 {
            if !self
                .catalog
                .book_meta
                .get(key)
                .is_some_and(|m| m.has_legs)
            {
                self.index_book(origin, key, mid.wall_ns);
            }
        }
        self.record_at(
            |origin, key| anchors.0.get(&(origin.to_owned(), key.clone())).copied(),
            std::slice::from_ref(event),
            cut,
            stamp,
            paths,
            units,
        )
    }

    fn record_at(
        &mut self,
        midpoint: impl Fn(&str, &Key) -> Option<Midpoint>,
        events: &[Event],
        cut: u64,
        stamp: view::Stamp,
        paths: &BTreeMap<Series, Path>,
        units: &BTreeMap<Series, UnitSpec>,
    ) -> Result<(), String> {
        // classified(wire_fact): nanoseconds in a millisecond
        let ns_per_ms = 1_000_000_i128;
        let risk = self.risk;
        for event in events {
            let Event::StreamTick {
                party,
                quantity,
                valid_at: Some(at),
                value,
                unit,
                ..
            } = event
            else {
                continue;
            };
            if party.id().registry() != super::PUBLISHER {
                continue;
            }
            let series = Series {
                publisher: scoped_key(party.id()),
                id: quantity.id().code().to_vec(),
            };
            let at_ms = i64::try_from(instant_ns(at)?.div_euclid(ns_per_ms))
                .map_err(|_| "publisher clock overflow")?;
            let spot = q_f64(&unit.quantity(value));
            if spot <= 0.0 || !spot.is_finite() || !paths.contains_key(&series) {
                continue;
            }
            // Layer A: Tick-0 declared metadata links with continuous prospective e-process accountability.
            let series_counter = unit_counter(units, &series);
            let declared = self.declared_books_for(&series, units);
            let mut declared_set = BTreeSet::new();
            for (origin, key) in declared {
                declared_set.insert((origin.clone(), key.clone()));
                let Some(t) = midpoint(&origin, &key) else {
                    continue;
                };
                if t.cut > cut || t.wall_ns > stamp.wall_ns || t.value <= 0.0 {
                    continue;
                }
                if !self.quote_compatible(
                    &series,
                    series_counter.as_deref(),
                    &key,
                    t.value,
                    spot,
                ) {
                    continue;
                }
                let basis = self
                    .basis
                    .entry((series.clone(), origin, key))
                    .or_default();
                if basis.cut != 0 && basis.reference_ms >= at_ms {
                    continue;
                }
                let ratio = t.value / spot;
                if basis.price > 0.0 {
                    let residual = (ratio / basis.price).ln();
                    let unchanged = (spot / basis.reference).ln();
                    let book_move = residual + unchanged;
                    basis.trials += 1;
                    basis.reference_error +=
                        (unchanged * unchanged - basis.reference_error) / f(basis.trials);
                    basis.error += (residual * residual - basis.error) / f(basis.trials);
                    if unchanged.abs() >= MIN_DISCOVERY_MOVE {
                        basis.eproc.update(unchanged, book_move, risk);
                    }
                }
                basis.reference_ms = at_ms;
                basis.reference = spot;
                basis.price = ratio;
                basis.cut = t.cut;
            }
            // Layer B: Open-universe anytime-valid Ville e-process discovery strictly over
            // active opaque books lacking a declared base (CDE futures, OKX, Kraken, etc.).
            // Nominating move `t_0` contributes zero wealth to `eproc` (zero selection bias).
            let prev_disc = self.last_discovery.get(&series).copied();
            let sweep = match prev_disc {
                None => true,
                Some((prev_ms, prev_spot)) => {
                    at_ms >= prev_ms + DISCOVERY_CADENCE_MS
                        && prev_spot > 0.0
                        && (spot / prev_spot).ln().abs() >= MIN_DISCOVERY_MOVE
                }
            };
            if sweep && !self.catalog.opaque_books.is_empty() {
                self.last_discovery.insert(series.clone(), (at_ms, spot));
                let cutoff_ns = stamp.wall_ns.checked_sub(RECENT_BOOK_WINDOW_NS);
                if let Some(min_wall) = cutoff_ns {
                    self.recent_opaque.retain(|_, &mut w| w >= min_wall);
                }
                let r_series = prev_disc
                    .filter(|&(_, ps)| ps > 0.0)
                    .map(|(_, ps)| (spot / ps).ln());
                let mut candidates = BTreeSet::<(String, Key)>::new();
                // Always advance existing non-refuted hypotheses for this series.
                let start = (series.clone(), String::new(), (Vec::new(), Vec::new()));
                for ((_, origin, key), coh) in self
                    .coherence
                    .range(start..)
                    .take_while(|((s, ..), _)| s == &series)
                {
                    if !coh.eproc.refuted {
                        candidates.insert((origin.clone(), key.clone()));
                    }
                }
                // Consider actively ticking opaque books for fresh nomination.
                for pair in self.recent_opaque.keys() {
                    if !declared_set.contains(pair) {
                        candidates.insert(pair.clone());
                    }
                }
                for (origin, key) in candidates {
                    let Some(t) = midpoint(&origin, &key) else {
                        continue;
                    };
                    if t.cut > cut || t.wall_ns > stamp.wall_ns || t.value <= 0.0 {
                        continue;
                    }
                    let book_pair = (origin.clone(), key.clone());
                    let prev_book = self.opaque_last.get(&book_pair).copied();
                    let ratio = t.value / spot;
                    let coh_key = (series.clone(), origin, key);
                    if let Some(coh) = self.coherence.get_mut(&coh_key) {
                        if !coh.eproc.refuted && (coh.cut == 0 || coh.last_ms < at_ms) {
                            if coh.last_spot > 0.0 && coh.last_ratio > 0.0 {
                                let r = (spot / coh.last_spot).ln();
                                let old_b = coh.last_ratio * coh.last_spot;
                                let m = (t.value / old_b).ln();
                                if r.abs() >= MIN_DISCOVERY_MOVE {
                                    coh.eproc.update(r, m, risk);
                                }
                            }
                            coh.last_ms = at_ms;
                            coh.cut = t.cut;
                            coh.last_spot = spot;
                            coh.last_ratio = ratio;
                        }
                    } else if let (Some(r), Some((_, _, pb))) = (r_series, prev_book) {
                        if pb > 0.0 && r.abs() >= MIN_DISCOVERY_MOVE {
                            let m = (t.value / pb).ln();
                            let e = m - r;
                            // Nominate when step t_0 strictly beats null (e^2 < r^2);
                            // start eproc fresh at E_0 = 1 so nomination creates zero bias.
                            if e * e < r * r {
                                self.coherence.insert(
                                    coh_key,
                                    Coherence {
                                        last_ms: at_ms,
                                        cut: t.cut,
                                        last_spot: spot,
                                        last_ratio: ratio,
                                        eproc: EProcess::default(),
                                    },
                                );
                            }
                        }
                    }
                    if prev_book.is_none_or(|(pms, _, _)| pms < at_ms) {
                        self.opaque_last.insert(book_pair, (at_ms, t.cut, t.value));
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn at<'a>(&'a self, view: &'a Folded, units: &'a BTreeMap<Series, UnitSpec>) -> Market<'a> {
        Market {
            view,
            public: self,
            units,
            surfaces: surface::Surfaces::read(view),
        }
    }
}

pub(super) struct Market<'a> {
    view: &'a Folded,
    public: &'a Public,
    units: &'a BTreeMap<Series, UnitSpec>,
    surfaces: surface::Surfaces,
}

#[derive(Default)]
pub(super) struct Price {
    pub model: Option<Lognormal>,
    pub engines: BTreeSet<String>,
    pub guards: Vec<QuoteGuard>,
}

pub(super) struct DominantLead {
    pub origin: String,
    pub listing: Agreement,
    pub basis_ratio: f64,
    pub weight: f64,
    pub noise: f64,
    pub bid: f64,
    pub ask: f64,
}

impl Market<'_> {
    fn resolve_surface_pair(&self, target: &Series) -> Option<(String, String)> {
        if let Some(pair) =
            series_coordinate(target, self.units, &self.public.catalog.series_aliases)
        {
            return Some(pair);
        }
        // Transitive equivariance: if an empirically promoted predictor book declares a base
        // currency, inherit that base for options IV lookup (zero ticker-string guessing).
        let counter = unit_counter(self.units, target)?;
        let hypotheses = self.public.catalog.opaque_books.len();
        let start = (target.clone(), String::new(), (Vec::new(), Vec::new()));
        for ((_, _, key), coh) in self
            .public
            .coherence
            .range(start..)
            .take_while(|((s, ..), _)| s == target)
        {
            if !coh.is_promoted(hypotheses, self.public.risk) {
                continue;
            }
            if let Some(base) = self
                .public
                .catalog
                .book_meta
                .get(key)
                .and_then(|m| m.base.clone())
            {
                return Some((base, counter));
            }
        }
        None
    }

    fn quote_asset_of(&self, key: &Key) -> Option<String> {
        self.public
            .catalog
            .book_meta
            .get(key)
            .and_then(|m| m.quote.clone())
    }

    pub(super) fn iv_band(
        &self,
        series: &Series,
        law: &Law,
        levels: (f64, f64),
    ) -> Option<((f64, f64), Vec<QuoteGuard>)> {
        let (base, counter) = self.resolve_surface_pair(series)?;
        let mut band: Option<(f64, f64)> = None;
        let mut guards = Vec::new();
        for (i, level) in [levels.0, levels.1].into_iter().enumerate() {
            if i > 0 && level == levels.0 {
                continue;
            }
            let Some(iv) = self.surfaces.at(&base, &counter, law, level) else {
                continue;
            };
            band = Some(match band {
                None => iv.variance,
                Some((lo, hi)) => (lo.min(iv.variance.0), hi.max(iv.variance.1)),
            });
            for g in iv.guards {
                if !guards.contains(&g) {
                    guards.push(g);
                }
            }
        }
        band.map(|b| (b, guards))
    }

    /// Return the highest-precision non-refuted linear lead book anchored to `law.reference_ms`
    /// for pre-armed conditional trigger compilation (does not require the book to have already
    /// moved after `b.cut`).
    pub(super) fn dominant_lead(&self, series: &Series, law: &Law) -> Option<DominantLead> {
        let series_counter = unit_counter(self.units, series);
        let hypotheses = self.public.catalog.opaque_books.len();
        let mut best: Option<(f64, DominantLead)> = None;
        let mut seen = BTreeSet::new();
        let mut consider = |origin: &str, key: &Key, b: &Basis| {
            if b.eproc.refuted || !seen.insert((origin.to_owned(), key.clone())) {
                return;
            }
            let instrument = Agreement::of(Scoped::of(&key.0, &key.1));
            let Some(t) = touch(&self.view.market, origin, &instrument) else {
                return;
            };
            if b.reference_ms != law.reference_ms || t.bid <= 0.0 || b.price <= 0.0 {
                return;
            }
            let same_quote = match (&series_counter, self.quote_asset_of(key)) {
                (Some(c), Some(q)) => c == &q,
                _ => false,
            };
            // classified(estimated_band): one bp initial common-quote basis error,
            // three bps for distinct quote asset or cross-contract basis, updated by realized returns.
            let prior = if same_quote { 0.0001_f64 } else { 0.0003_f64 };
            let risk = prior.powi(2) + b.error * f(b.trials);
            let persistence = prior.powi(2) + b.reference_error * f(b.trials);
            let noise = (risk / (1.0 + f(b.trials))).sqrt();
            let half_spread = ((t.ask - t.bid) / (t.bid + t.ask)).max(0.0);
            let var = noise * noise + half_spread * half_spread;
            if !(var.is_finite() && var > 0.0) {
                return;
            }
            let prec = 1.0 / var;
            let weight = persistence / (persistence + risk);
            if best.as_ref().is_none_or(|(bp, _)| prec > *bp) {
                best = Some((
                    prec,
                    DominantLead {
                        origin: origin.to_owned(),
                        listing: instrument,
                        basis_ratio: b.price,
                        weight,
                        noise,
                        bid: t.bid,
                        ask: t.ask,
                    },
                ));
            }
        };
        let start = (series.clone(), String::new(), (Vec::new(), Vec::new()));
        for ((_, origin, key), b) in self
            .public
            .basis
            .range(start.clone()..)
            .take_while(|((s, ..), _)| s == series)
        {
            consider(origin, key, b);
        }
        for ((_, origin, key), coh) in self
            .public
            .coherence
            .range(start..)
            .take_while(|((s, ..), _)| s == series)
        {
            if coh.is_promoted(hypotheses, self.public.risk) {
                let b = coh.as_basis();
                consider(origin, key, &b);
            }
        }
        best.map(|(_, lead)| lead)
    }

    pub(super) fn condition(
        &self,
        series: &Series,
        calibrated: &mut super::Calibrated,
        knots: &[exact::num::Q],
    ) -> Result<(BTreeSet<String>, Vec<QuoteGuard>), super::Refusal> {
        let mut engines = BTreeSet::new();
        let mut guards = Vec::new();
        let law = &calibrated.law;
        if law.n_observed == law.n_window {
            return Ok((engines, guards));
        }
        for k in knots {
            for strict in [true, false] {
                let cut = law.boundary(k, strict)?;
                let tie = law.program.places.is_none().then_some(strict);
                if calibrated.statistic.crossed(&cut, tie).is_some() {
                    continue;
                }
                let c = q_f64(&cut);
                if calibrated.market.contains_key(&c.to_bits()) {
                    continue;
                }
                let levels = calibrated.statistic.thresholds(law, c)?;
                let price = self.price(series, law, levels);
                if let Some(model) = price.model {
                    calibrated.market.insert(c.to_bits(), model);
                    engines.extend(price.engines);
                    for guard in price.guards {
                        if !guards.contains(&guard) {
                            guards.push(guard);
                        }
                    }
                }
            }
        }
        Ok((engines, guards))
    }

    pub(super) fn price(&self, series: &Series, law: &Law, levels: (f64, f64)) -> Price {
        let mut out = Price::default();
        if law.n_window == law.n_observed {
            return out;
        }
        let mut variance = (law.s2_lo, law.s2_hi);
        let mut iv_band: Option<(f64, f64)> = None;
        if let Some((base, counter)) = self.resolve_surface_pair(series) {
            for (i, level) in [levels.0, levels.1].into_iter().enumerate() {
                if i > 0 && level == levels.0 {
                    continue;
                }
                let Some(iv) = self.surfaces.at(&base, &counter, law, level) else {
                    continue;
                };
                iv_band = Some(match iv_band {
                    None => iv.variance,
                    Some((lo, hi)) => (lo.min(iv.variance.0), hi.max(iv.variance.1)),
                });
                out.guards.extend(iv.guards);
                out.engines.insert("options surface".into());
            }
        }
        if let Some(iv) = iv_band {
            // Horizon-weighted convex variance combination: short horizons trust live local
            // realized variance; longer horizons transition smoothly to term-matched IV.
            if !law.realized_variance {
                variance = iv;
            } else {
                let span = law.history_seconds.max(0.0);
                let denom = span + law.exposure_seconds.max(0.0);
                let w_rv = if denom > 0.0 { span / denom } else { 0.0 };
                let w_iv = 1.0 - w_rv;
                variance = (
                    w_rv * variance.0 + w_iv * iv.0,
                    w_rv * variance.1 + w_iv * iv.1,
                );
            }
        }
        let series_counter = unit_counter(self.units, series);
        let hypotheses = self.public.catalog.opaque_books.len();
        // Collect all active Layer A (declared, non-refuted) + Layer B (Ville-promoted) predictors
        // and combine them with inverse-variance (signal-to-noise) weighting so tight liquid
        // books dominate without wide/stale books widening the band or churning guards.
        struct LeadSignal {
            prec: f64,
            lo_delta: f64,
            hi_delta: f64,
            guard: QuoteGuard,
            engine: String,
        }
        let mut signals: Vec<LeadSignal> = Vec::new();
        let mut seen = BTreeSet::new();
        let mut collect_basis = |origin: &str, key: &Key, b: &Basis, label: &str| {
            if b.eproc.refuted || !seen.insert((origin.to_owned(), key.clone())) {
                return;
            }
            let instrument = Agreement::of(Scoped::of(&key.0, &key.1));
            let Some(t) = touch(&self.view.market, origin, &instrument) else {
                return;
            };
            if b.reference_ms != law.reference_ms || t.cut <= b.cut || t.bid <= 0.0 || b.price <= 0.0 {
                return;
            }
            let same_quote = match (&series_counter, self.quote_asset_of(key)) {
                (Some(c), Some(q)) => c == &q,
                _ => false,
            };
            // classified(estimated_band): one bp initial common-quote basis error,
            // three bps for distinct quote asset or cross-contract basis, updated by realized returns.
            let prior = if same_quote { 0.0001_f64 } else { 0.0003_f64 };
            let risk = prior.powi(2) + b.error * f(b.trials);
            let persistence = prior.powi(2) + b.reference_error * f(b.trials);
            let noise = (risk / (1.0 + f(b.trials))).sqrt();
            let half_spread = ((t.ask - t.bid) / (t.bid + t.ask)).max(0.0);
            let var = noise * noise + half_spread * half_spread;
            if !(var.is_finite() && var > 0.0) {
                return;
            }
            let w = persistence / (persistence + risk);
            signals.push(LeadSignal {
                prec: 1.0 / var,
                lo_delta: w * (t.bid / b.price * (-noise).exp() - law.reference),
                hi_delta: w * (t.ask / b.price * noise.exp() - law.reference),
                guard: t.guard,
                engine: format!("{origin} {label}"),
            });
        };
        let start = (series.clone(), String::new(), (Vec::new(), Vec::new()));
        for ((_, origin, key), b) in self
            .public
            .basis
            .range(start.clone()..)
            .take_while(|((s, ..), _)| s == series)
        {
            collect_basis(origin, key, b, "lead");
        }
        for ((_, origin, key), coh) in self
            .public
            .coherence
            .range(start..)
            .take_while(|((s, ..), _)| s == series)
        {
            if coh.is_promoted(hypotheses, self.public.risk) {
                let b = coh.as_basis();
                collect_basis(origin, key, &b, "empirical lead");
            }
        }
        let best_prec = signals.iter().fold(0.0_f64, |acc, s| acc.max(s.prec));
        let mut lower = 0.0;
        let mut upper = 0.0;
        let mut weight = 0.0;
        if best_prec > 0.0 {
            let floor_prec = best_prec * MIN_LEAD_RELATIVE_PRECISION;
            for sig in signals {
                if sig.prec < floor_prec {
                    continue;
                }
                lower += sig.prec * sig.lo_delta;
                upper += sig.prec * sig.hi_delta;
                weight += sig.prec;
                out.guards.push(sig.guard);
                out.engines.insert(sig.engine);
            }
        }
        if !out.engines.is_empty() {
            let mean = if weight > 0.0 {
                (
                    law.reference + lower / weight,
                    law.reference + upper / weight,
                )
            } else {
                (law.reference, law.reference)
            };
            let Ok(model) = Lognormal::new(mean, variance) else {
                return Price::default();
            };
            out.model = Some(model);
        }
        out
    }
}
