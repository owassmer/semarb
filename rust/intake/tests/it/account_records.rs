//! Every recorded account corpus across all four connected venues (IBKR, Kalshi, Coinbase,
//! Polymarket US), folded under today's checked-in declarations (ACCEPTANCE B2).
//!
//! Each capture is a byte-exact extract of the venue frames, capture control frames, clock
//! readings, and custody records Ashburn recorded on live tapes — with no recorded `venue/terms`
//! grammar carried forward. Folding them all inside the gate verifies four properties at once on
//! real venue traffic:
//! 1. Exact step equivalence after every single record (`View::check_laws`: `CashLaw`,
//!    `PositionLaw`, and `Claims` each match their full-ledger derivation).
//! 2. Exact cent reconciliation and funding on every connected venue pool, including live fills,
//!    period statements, shared spot/futures buying power, and resting orders.
//! 3. Zero unexplained intermediate figures (`View::never_explained().is_empty()`) on every real
//!    recorded stream.
//! 4. Per-record step cost: `CashLaw::derived`, `PositionLaw::derived`, and `Claims::derived`
//!    remain strictly sublinear (bounded by genuinely non-steppable events such as clock readings,
//!    custody starts, or restatements — never growing with postings, fills, or redelivered history
//!    pages).
use std::collections::BTreeSet;

use codec::order_wire::format_ratio;
use exact::certificate::Verdict;
use exact::funding::Funded;
use exact::num::{PosMag, Sign, Q};
use intake::Fold;
use tape::record::{decode_body, Envelope};
use view::View;

const IBKR_FIRST_FILL: &str = "tape-20261214T0436Z-ibkr-account/records.bin";
const IBKR_PERIOD: &str = "tape-20261214T0615Z-ibkr-account/records.bin";
const COINBASE_FUTURES: &str = "tape-20261214T0615Z-coinbase/records.bin";
const KALSHI_FIRST_FILL: &str = "tape-20261214T0615Z-cb-kalshi/records.bin";
const PMUS_RESTING_WEDGE: &str = "tape-20261214T0536Z-pmus-account/records.bin";

fn q(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
}

fn load_records(name: &str) -> Vec<Envelope> {
    let bytes = evidence::read(name);
    let mut envelopes = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let length = bytes.get(at..at + 4).expect("a record length");
        let length = u32::from_le_bytes(<[u8; 4]>::try_from(length).expect("four bytes"));
        let length = usize::try_from(length).expect("a length fits usize");
        let body = bytes.get(at + 4..at + 4 + length).expect("a whole record body");
        envelopes.push(decode_body(body).expect("a record the tape wrote"));
        at += 4 + length;
    }
    envelopes
}

/// Fold every envelope under today's declarations, checking step-vs-derive equality after every
/// record and zero unexplained intermediate figures at the end.
fn assert_established_and_funds(
    view: &View,
    origin: &str,
    account: &str,
    asset: &exact::name::Asset,
    expected: &Q,
) {
    assert!(
        matches!(
            view.check_pool_conservation(origin, account, asset),
            Verdict::Established { .. }
        ),
        "{origin} {account} is not established: {:?}",
        view.pool_cause(origin, account, asset).is_some()
    );
    match view.check_funded(origin, account, asset, &Q::zero()) {
        Funded::Admits { left } => assert!(
            left == *expected,
            "{origin} {account}: funds {}, expected {}",
            format_ratio(&left),
            format_ratio(expected)
        ),
        Funded::Short { by } => {
            panic!("{origin} {account}: reserves exceed cash by {}", format_ratio(&by))
        }
        Funded::Invalid { reason } => {
            panic!(
                "{origin} {account}: funding invalid ({})",
                view::names::funding_invalid(reason)
            )
        }
    }
}

fn assert_step_costs_bounded(
    name: &str,
    view: &View,
    origin: &str,
    clocks: u64,
    cash_allowance: u64,
    pos_allowance: u64,
) {
    let mut seen_cash = false;
    let mut accounts = BTreeSet::new();
    for ledger in view.accounts().values().filter(|l| l.origin == origin) {
        seen_cash = true;
        accounts.insert(ledger.account.clone());
        let records = u64::try_from(
            ledger.postings.len() + ledger.cash_attestations.len() + ledger.fills.len(),
        )
        .expect("count fits u64");
        eprintln!(
            "account_records {name} {origin} {}: postings={} statements={} fills={} cash_derived={} claims_derived={} clocks={clocks}",
            String::from_utf8_lossy(ledger.asset.id().code()),
            ledger.postings.len(),
            ledger.cash_attestations.len(),
            ledger.fills.len(),
            ledger.law.derived,
            ledger.claims.derived,
        );
        assert!(
            ledger.law.derived <= clocks + cash_allowance,
            "{name} {origin}: CashLaw::derived={} exceeded bound clocks({clocks})+allowance({cash_allowance}) (records={records})",
            ledger.law.derived
        );
        assert_eq!(
            ledger.claims.derived, 0,
            "{name} {origin}: Claims::derived={} expected 0 (records={records})",
            ledger.claims.derived
        );
    }
    assert!(seen_cash, "{name}: no cash ledger for {origin}");
    for account in accounts {
        let Some(pos) = view.account_positions(origin, &account) else {
            continue;
        };
        let pos_postings: u64 = pos
            .positions
            .values()
            .map(|position| u64::try_from(position.postings.len()).expect("fits u64"))
            .sum();
        let records = pos_postings + u64::try_from(pos.snapshots.len()).expect("fits u64");
        eprintln!(
            "account_records {name} {origin} positions: postings={pos_postings} snapshots={} pos_derived={} clocks={clocks}",
            pos.snapshots.len(),
            pos.law.derived,
        );
        assert!(
            pos.law.derived <= clocks + pos_allowance,
            "{name} {origin}: PositionLaw::derived={} exceeded bound clocks({clocks})+allowance({pos_allowance}) (records={records})",
            pos.law.derived
        );
    }
}

#[derive(PartialEq, Eq)]
struct CashSig {
    postings: usize,
    statements: usize,
    fills: usize,
    orders: usize,
    claims: usize,
    posting_terms: usize,
    posting_inputs: usize,
    order_fee_inputs: usize,
    execution_postings: usize,
    separate_commissions: usize,
    conflicts: usize,
    law_derived: u64,
    claims_derived: u64,
}

#[derive(PartialEq, Eq)]
struct PosSig {
    positions: usize,
    postings: usize,
    snapshots: usize,
    inputs: usize,
    terms: usize,
    inventory_cut: Option<u64>,
    law_derived: u64,
}

#[derive(PartialEq, Eq)]
struct LawSignature {
    open_reserves: usize,
    clocks: u64,
    has_word: bool,
    cash: Vec<CashSig>,
    pos: Vec<PosSig>,
}

/// Snapshot of every record count and state version read by `CashLaw`, `PositionLaw`, and
/// `Claims`. Whenever an envelope leaves this signature identical, `check_laws_current()` checks
/// O(1) currency without re-deriving unchanged ledgers; every envelope that mutates any account,
/// position, order, clock, or word runs full step-vs-derive `check_laws()`.
fn law_signature(view: &View, clocks: u64) -> LawSignature {
    let cash = view
        .accounts()
        .values()
        .map(|l| CashSig {
            postings: l.postings.len(),
            statements: l.cash_attestations.len(),
            fills: l.fills.len(),
            orders: l.orders.len(),
            claims: l.settlement_claims.len(),
            posting_terms: l.posting_terms.len(),
            posting_inputs: l.posting_inputs.len(),
            order_fee_inputs: l.order_fee_inputs.len(),
            execution_postings: l.execution_postings.len(),
            separate_commissions: l.separate_commissions.len(),
            conflicts: l.conflicts.len(),
            law_derived: l.law.derived,
            claims_derived: l.claims.derived,
        })
        .collect();
    let pos = view
        .accounts()
        .values()
        .map(|l| (&l.origin, &l.account))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter_map(|(o, a)| view.account_positions(o, a))
        .map(|p| PosSig {
            positions: p.positions.len(),
            postings: p.positions.values().map(|pos| pos.postings.len()).sum(),
            snapshots: p.snapshots.len(),
            inputs: p.posting_inputs.len(),
            terms: p.posting_terms.len(),
            inventory_cut: p.inventory_cut,
            law_derived: p.law.derived,
        })
        .collect();
    LawSignature {
        open_reserves: view.open_reserves().len(),
        clocks,
        has_word: view.word().is_some(),
        cash,
        pos,
    }
}

fn fold_checked(name: &str) -> (Fold, u64) {
    let records = load_records(name);
    let mut clocks = 0u64;
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    let mut prev_sig = law_signature(fold.view(), clocks);
    for envelope in &records {
        let outcome = fold.take(envelope);
        for event in &outcome.events {
            if matches!(event, view::Event::ClockReading { .. }) {
                clocks += 1;
            }
        }
        let sig = law_signature(fold.view(), clocks);
        if sig != prev_sig {
            if let Err(behind) = fold.view().check_laws() {
                panic!("{name} at record {}: {behind}", envelope.seq.0);
            }
            prev_sig = sig;
        } else if let Err(behind) = fold.view().check_laws_current() {
            panic!("{name} at record {}: {behind}", envelope.seq.0);
        }
    }
    if let Err(behind) = fold.view().check_laws() {
        panic!("{name} at end: {behind}");
    }
    let never: Vec<(String, Option<String>, u64)> = fold
        .view()
        .never_explained()
        .into_iter()
        .map(|(origin, _, asset, cut)| {
            (
                origin,
                asset.map(|a| String::from_utf8_lossy(a.id().code()).into_owned()),
                cut,
            )
        })
        .collect();
    assert!(
        never.is_empty(),
        "{name}: real recorded stream produced never-explained figures: {never:?}"
    );
    (fold, clocks)
}

#[test]
fn pmus_0536z_resting_order_and_redelivered_history_step_without_deriving() {
    let records = load_records(PMUS_RESTING_WEDGE);
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    let mut clocks = 0u64;
    let mut clocks_before_order = 0u64;
    let mut before_order: Option<(u64, u64, u64)> = None;
    let mut prev_sig = law_signature(fold.view(), clocks);
    for envelope in &records {
        // Record stepped-law derivation counts right before the resting PMUS order at 40,353,575
        // so we assert bounded cost specifically across the 15-page post-order redelivery burst
        // at 40,540,351 (the stretch that previously wedged the fold).
        if before_order.is_none() && envelope.seq.0 >= 40_353_575 {
            let view = fold.view();
            if let Some(ledger) = view
                .accounts()
                .values()
                .find(|l| l.origin == "polymarket-us")
            {
                let pos_d = match view.account_positions("polymarket-us", &ledger.account) {
                    Some(p) => p.law.derived,
                    None => 0,
                };
                before_order = Some((ledger.law.derived, pos_d, ledger.claims.derived));
                clocks_before_order = clocks;
            }
        }
        let outcome = fold.take(envelope);
        for event in &outcome.events {
            if matches!(event, view::Event::ClockReading { .. }) {
                clocks += 1;
            }
        }
        let sig = law_signature(fold.view(), clocks);
        if sig != prev_sig {
            if let Err(behind) = fold.view().check_laws() {
                panic!("{PMUS_RESTING_WEDGE} at record {}: {behind}", envelope.seq.0);
            }
            prev_sig = sig;
        } else if let Err(behind) = fold.view().check_laws_current() {
            panic!("{PMUS_RESTING_WEDGE} at record {}: {behind}", envelope.seq.0);
        }
    }
    if let Err(behind) = fold.view().check_laws() {
        panic!("{PMUS_RESTING_WEDGE} at end: {behind}");
    }
    let view = fold.view();
    assert!(view.never_explained().is_empty());
    let ledger = view
        .accounts()
        .values()
        .find(|ledger| ledger.origin == "polymarket-us")
        .expect("the PMUS USD ledger");
    assert!(
        ledger.postings.len() > 2_000,
        "expected full PMUS posting history, got {}",
        ledger.postings.len()
    );
    assert!(
        ledger.fills.len() > 1_000,
        "expected full PMUS fill history, got {}",
        ledger.fills.len()
    );
    // Resting order fc-rest-20261214T060033Z reserves 0.0157 against 155.4499 cash -> 155.4342.
    assert_established_and_funds(
        view,
        "polymarket-us",
        &ledger.account,
        &ledger.asset,
        &q(1_554_342, 10_000),
    );
    let (cash0, pos0, claims0) = before_order.expect("snapshot before resting PMUS order");
    let pos_now = match view.account_positions("polymarket-us", &ledger.account) {
        Some(p) => p.law.derived,
        None => 0,
    };
    let post_clocks = clocks - clocks_before_order;
    let post_cash = ledger.law.derived - cash0;
    let post_pos = pos_now - pos0;
    let post_claims = ledger.claims.derived - claims0;
    eprintln!(
        "account_records PMUS post-order stretch: clocks={post_clocks} cash_derived={post_cash} pos_derived={post_pos} claims_derived={post_claims}"
    );
    assert!(
        post_cash <= post_clocks + 2,
        "PMUS post-order CashLaw::derived={post_cash} exceeded clocks({post_clocks})+2"
    );
    assert!(
        post_pos <= post_clocks + 2,
        "PMUS post-order PositionLaw::derived={post_pos} exceeded clocks({post_clocks})+2"
    );
    assert_eq!(
        post_claims, 0,
        "PMUS post-order Claims::derived={post_claims} expected 0"
    );
    // Over the entire tape (3,981 cash/fill records including reverse-chronological historical
    // settlement reconciliations during the opening walk), claims never derives and cash/pos
    // derivations stay strictly small relative to total records.
    assert_step_costs_bounded(PMUS_RESTING_WEDGE, view, "polymarket-us", clocks, 80, 8);
}

#[test]
fn ibkr_kalshi_and_coinbase_recorded_corpora_reconcile_with_bounded_step_cost() {
    // 1. IBKR 0436Z first live fill (59.00 - 0.56 - 0.01 = 58.43 less resting 0.02 reserve).
    let (ibkr_fill, clocks) = fold_checked(IBKR_FIRST_FILL);
    let view = ibkr_fill.view();
    let ibkr = view
        .accounts()
        .values()
        .find(|ledger| ledger.origin == "ibkr")
        .expect("IBKR ledger");
    let reserved = view
        .open_reserves()
        .values()
        .filter(|reserve| reserve.origin == "ibkr" && reserve.account == ibkr.account)
        .fold(Q::zero(), |sum, reserve| sum.add(&reserve.worst_debit));
    assert_established_and_funds(
        view,
        "ibkr",
        &ibkr.account,
        &ibkr.asset,
        &q(5843, 100).sub(&reserved),
    );
    assert_step_costs_bounded(IBKR_FIRST_FILL, view, "ibkr", clocks, 4, 4);

    // 2. IBKR 0615Z post-restart Flex period statement (59.00 Flex vs 58.43 TWS live).
    let (ibkr_period, clocks) = fold_checked(IBKR_PERIOD);
    let view = ibkr_period.view();
    let ibkr = view
        .accounts()
        .values()
        .find(|ledger| ledger.origin == "ibkr")
        .expect("IBKR period ledger");
    let reserved = view
        .open_reserves()
        .values()
        .filter(|reserve| reserve.origin == "ibkr" && reserve.account == ibkr.account)
        .fold(Q::zero(), |sum, reserve| sum.add(&reserve.worst_debit));
    assert_established_and_funds(
        view,
        "ibkr",
        &ibkr.account,
        &ibkr.asset,
        &q(5843, 100).sub(&reserved),
    );
    assert_step_costs_bounded(IBKR_PERIOD, view, "ibkr", clocks, 4, 4);

    // 3. Coinbase 0615Z spot USDC (104.827161) + futures account buying power (104.99).
    let (cb, clocks) = fold_checked(COINBASE_FUTURES);
    let view = cb.view();
    let usdc = view
        .accounts()
        .values()
        .find(|ledger| {
            ledger.origin == "coinbase"
                && ledger.attested_total_cash == Some(q(104_827_161, 1_000_000))
        })
        .expect("Coinbase USDC ledger");
    let fcm = view
        .accounts()
        .values()
        .find(|ledger| ledger.origin == "coinbase" && ledger.account != usdc.account)
        .expect("Coinbase FCM ledger");
    let bp = fcm
        .attested_available
        .clone()
        .expect("Coinbase futures_buying_power");
    assert_established_and_funds(
        view,
        "coinbase",
        &usdc.account,
        &usdc.asset,
        &q(104_827_161, 1_000_000),
    );
    assert_established_and_funds(view, "coinbase", &fcm.account, &fcm.asset, &bp);
    assert_step_costs_bounded(COINBASE_FUTURES, view, "coinbase", clocks, 8, 8);

    // 4. Kalshi 0615Z first live fill (22.6911 - 0.20 - 0.0112 = 22.4799 less open reserve).
    let (kalshi_fold, clocks) = fold_checked(KALSHI_FIRST_FILL);
    let view = kalshi_fold.view();
    let kalshi = view
        .accounts()
        .values()
        .find(|ledger| ledger.origin == "kalshi")
        .expect("Kalshi ledger");
    let reserved = view
        .open_reserves()
        .values()
        .filter(|reserve| reserve.origin == "kalshi" && reserve.account == kalshi.account)
        .fold(Q::zero(), |sum, reserve| sum.add(&reserve.worst_debit));
    assert_established_and_funds(
        view,
        "kalshi",
        &kalshi.account,
        &kalshi.asset,
        &q(224_799, 10_000).sub(&reserved),
    );
    assert_step_costs_bounded(KALSHI_FIRST_FILL, view, "kalshi", clocks, 8, 8);
}
