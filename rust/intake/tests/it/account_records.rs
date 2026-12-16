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
fn native_orders_precede_their_declarations_on_the_2137z_opening_walk() {
    // The original word, order response and the eight pages that establish
    // these listings. No second order response arrives to trigger adoption.
    let records = load_records("tape-20261214T2137Z-pmus-open/records.bin");
    let mut fold = Fold::declared().expect("declarations");
    fold.load_default_venue_terms().expect("terms");
    let mut adopted = 0;
    for receipt in &records {
        let out = fold.take(receipt);
        assert!(out.decode_error.is_none(), "receipt {} refused", receipt.seq.0);
        adopted += out.events.iter().filter(|event| matches!(event,
            view::Event::AccountEvidence { fact: view::AccountFact::HeldOrder { .. }, .. }
        )).count();
        if receipt.seq.0 < 204 {
            continue;
        }
        let view = fold.view();
        let ledger = view.accounts().values().next().expect("PMUS order account");
        assert_eq!(ledger.orders.len(), 30);
        assert_eq!(view.open_reserves().len(), adopted);
        let uncovered = view.orders_without_reserve(ledger).count();
        assert_eq!(uncovered + adopted, 30);
        if receipt.seq.0 < 225_203 {
            assert!(uncovered > 0);
            assert!(!matches!(
                view.check_funded(&ledger.origin, &ledger.account, &ledger.asset, &Q::zero()),
                Funded::Admits { .. }
            ));
        }
        if receipt.seq.0 == 170_432 {
            assert_eq!(uncovered, 1);
        }
    }
    assert_eq!(adopted, 30);
    let view = fold.view();
    let mut debit = Q::zero();
    for (key, reserve) in view.open_reserves() {
        assert!(view.held_order(key));
        debit = debit.add(&reserve.worst_debit);
    }
    assert!(debit == q(256_341, 2_000), "exact aggregate reserve on all 30 tickets");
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

#[test]
fn plane1_custody_mode_matches_full_fold_on_all_four_venues_while_dropping_unpinned_catalog() {
    let corpora = [
        (IBKR_FIRST_FILL, "ibkr"),
        (IBKR_PERIOD, "ibkr"),
        (COINBASE_FUTURES, "coinbase"),
        (KALSHI_FIRST_FILL, "kalshi"),
        (PMUS_RESTING_WEDGE, "polymarket-us"),
    ];

    let mut dropped_any_catalog = false;
    for (name, origin) in corpora {
        let records = load_records(name);

        // 1. The reference publisher also supplies the chain for the catalog evidence.
        let mut reference = Fold::declared().expect("checked-in declarations");
        reference.load_default_venue_terms()
            .expect("published declarations and their documents");
        let mut full = intake::bus::Publisher::new(reference);
        for envelope in &records {
            full.take(envelope).expect("publish the recorded step").expect("full step");
        }
        if let Err(e) = full.view().check_laws() {
            panic!("{name} full check_laws: {e}");
        }

        // 2. Cold unpinned custody fold: drops 100% of catalog listings & books and surfaces
        //    every account-referenced listing whose declaration is missing.
        let mut cold = Fold::declared_custody().expect("checked-in declarations");
        cold.load_default_venue_terms()
            .expect("published declarations and their documents");
        for envelope in &records {
            let _ = cold.take(envelope);
        }
        assert!(cold.view().is_custody_only());
        for listing in cold.view().listings() {
            assert!(
                cold.view().is_pinned(&listing.agreement),
                "{name}: unpinned custody fold held an unpinned catalog listing: {:?}",
                String::from_utf8_lossy(listing.agreement.id().code())
            );
        }
        assert_eq!(
            cold.market().book_count(),
            0,
            "{name}: custody fold must hold 0 market books"
        );
        let cold_unpinned = cold.view().unpinned_account_listings();
        for (item_origin, _) in &cold_unpinned {
            assert!(!item_origin.is_empty(), "{name}: empty origin in unpinned list");
        }
        let mut account_listings: Vec<(String, exact::name::Agreement)> = cold_unpinned.clone();
        for listing in cold.view().listings() {
            if !account_listings.iter().any(|(_, a)| a == &listing.agreement) {
                account_listings.push((origin.to_owned(), listing.agreement));
            }
        }

        // 3. Watch only the account's referenced listings and their
        //    declared parent-agreement lineage, then fold the exact same raw multi-venue stream.
        let mut custody = Fold::declared_custody().expect("checked-in declarations");
        custody
            .load_default_venue_terms()
            .expect("published declarations and their documents");
        for (_, listing) in &account_listings {
            for ancestor in full.view().agreement_lineage(listing) {
                custody.folded_mut().pin_listing(&ancestor);
            }
        }
        // Start the live adoption index before the first native account row.
        // The independently folded cold copy above reconstructs it afterward.
        assert!(custody.view().unpinned_account_listings().is_empty());
        for envelope in &records {
            let _ = custody.take(envelope);
        }
        assert!(custody.view().unpinned_account_listings() == cold_unpinned, "{name}: adoption drift");
        // A watch retains terms as they arrive. Only a recorded catalog answer
        // establishes what custody holds, at the cut the catalog actually saw.
        let stamp = records.last().expect("account records").stamp;
        for (issuer, listing) in &account_listings {
            let Some(pin) = full.view().extract_pin_listing(issuer, listing, full.chain(), None)
                .expect("read the catalog evidence") else { continue };
            let answer = Envelope {
                seq: tape::record::Seq(custody.view().cut_u64()),
                stamp,
                record: intake::pin::encode_record(&pin),
            };
            let result = custody.take(&answer);
            assert!(result.decode_error.is_none(), "{name}: {:?}", result.decode_error);
            assert!(custody.view().held_pin(&view::scoped_key(listing.id())) == Some(&pin.held()));
        }
        if let Err(e) = custody.view().check_laws() {
            panic!("{name} custody check_laws: {e}");
        }
        assert!(
            custody.view().never_explained().is_empty(),
            "{name}: custody fold left unexplained figures"
        );
        assert_eq!(custody.market().book_count(), 0);
        assert!(
            custody.view().listings().len() <= full.view().listings().len(),
            "{name}: custody listings exceeded full"
        );
        if custody.view().listings().len() < full.view().listings().len() {
            dropped_any_catalog = true;
        }
        // Every account listing declared in the full fold must now be pinned and present in custody.
        for (_, listing) in custody.view().unpinned_account_listings() {
            assert!(
                full.view().listing(&listing).is_none(),
                "{name}: account listing declared in full fold stayed unpinned in custody: {:?}",
                String::from_utf8_lossy(listing.id().code())
            );
        }

        // Exact parity on accounts, check_opening_cash, check_pool_conservation, check_funded.
        assert_eq!(
            full.view().accounts().len(),
            custody.view().accounts().len(),
            "{name}: account ledger count mismatch"
        );
        for (key, full_ledger) in full.view().accounts() {
            let Some(cust_ledger) = custody.view().accounts().get(key) else {
                panic!("{name}: missing custody ledger for {:?}", key.1);
            };
            assert!(
                full.view().check_opening_cash(full_ledger)
                    == custody.view().check_opening_cash(cust_ledger),
                "{name}: check_opening_cash mismatch on {}",
                full_ledger.account
            );
            assert!(
                full.view().check_pool_conservation(
                    &full_ledger.origin,
                    &full_ledger.account,
                    &full_ledger.asset,
                ) == custody.view().check_pool_conservation(
                    &cust_ledger.origin,
                    &cust_ledger.account,
                    &cust_ledger.asset,
                ),
                "{name}: check_pool_conservation mismatch on {}",
                full_ledger.account
            );
            assert!(
                full.view().check_funded(
                    &full_ledger.origin,
                    &full_ledger.account,
                    &full_ledger.asset,
                    &Q::zero(),
                ) == custody.view().check_funded(
                    &cust_ledger.origin,
                    &cust_ledger.account,
                    &cust_ledger.asset,
                    &Q::zero(),
                ),
                "{name}: check_funded mismatch on {}",
                full_ledger.account
            );
        }

        // Exact parity on open_reserves.
        assert_eq!(
            full.view().open_reserves().len(),
            custody.view().open_reserves().len(),
            "{name}: open_reserves count mismatch"
        );
        for (rk, full_res) in full.view().open_reserves() {
            let Some(cust_res) = custody.view().open_reserves().get(rk) else {
                panic!("{name}: missing reserve {:?}", rk.2);
            };
            assert!(full_res.worst_debit == cust_res.worst_debit);
            assert!(full_res.worst_loss == cust_res.worst_loss);
            assert!(full_res.original_debit == cust_res.original_debit);
            assert!(full_res.listing == cust_res.listing);
        }

        // Exact parity on account positions & resolve_venue_terms for every pinned account listing.
        let accounts: BTreeSet<String> = full
            .view()
            .accounts()
            .values()
            .filter(|l| l.origin == origin)
            .map(|l| l.account.clone())
            .collect();
        let at = full
            .view()
            .current_utc()
            .expect("corpus has a UTC timestamp");
        for account in &accounts {
            let full_pos = full.view().account_positions(origin, account);
            let cust_pos = custody.view().account_positions(origin, account);
            assert_eq!(full_pos.is_some(), cust_pos.is_some());
            if let (Some(fp), Some(cp)) = (full_pos, cust_pos) {
                assert_eq!(fp.positions.len(), cp.positions.len());
                for (pk, fpl) in &fp.positions {
                    let Some(cpl) = cp.positions.get(pk) else {
                        panic!("{name}: missing position ledger");
                    };
                    assert!(
                        fpl.attestation.as_ref().map(|a| &a.qty)
                            == cpl.attestation.as_ref().map(|a| &a.qty),
                        "{name}: position quantity mismatch"
                    );
                }
            }
            for (item_origin, listing) in &account_listings {
                if item_origin != origin || full.view().listing(listing).is_none() {
                    continue;
                }
                let code = String::from_utf8_lossy(listing.id().code()).into_owned();
                let f_terms = full
                    .view()
                    .resolve_venue_terms(origin, account, &code, None, &[], &at);
                let c_terms = custody
                    .view()
                    .resolve_venue_terms(origin, account, &code, None, &[], &at);
                match (f_terms, c_terms) {
                    (Ok(ft), Ok(ct)) => {
                        assert_eq!(ft.term_ids_used, ct.term_ids_used, "{name} {code}: term_ids_used");
                        assert!(ft.contract_size == ct.contract_size, "{name} {code}: contract_size");
                        assert!(ft.full_payout == ct.full_payout, "{name} {code}: full_payout");
                        assert!(ft.price_tick == ct.price_tick, "{name} {code}: price_tick");
                        assert!(ft.taker_fee == ct.taker_fee, "{name} {code}: taker_fee");
                        assert!(ft.maker_fee == ct.maker_fee, "{name} {code}: maker_fee");
                        assert_eq!(ft.is_binary, ct.is_binary, "{name} {code}: is_binary");
                        assert_eq!(ft.admits_sell, ct.admits_sell, "{name} {code}: admits_sell");
                    }
                    (Err(fe), Err(ce)) => assert_eq!(fe, ce, "{name} {code}: refusal mismatch"),
                    (Ok(_), Err(ce)) => panic!("{name} {code}: full resolved terms but custody failed: {ce}"),
                    (Err(fe), Ok(_)) => panic!("{name} {code}: custody resolved terms but full failed: {fe}"),
                }
            }
        }

        let mut custody_bytes = Vec::new();
        view::encoding::Encoded::encode(custody.view(), &mut custody_bytes);
        let mut full_bytes = Vec::new();
        view::encoding::Encoded::encode(full.view(), &mut full_bytes);
        assert!(
            custody_bytes.len() < 100 * 1024 * 1024,
            "{name}: custody encoded footprint {} exceeded 100 MiB",
            custody_bytes.len()
        );
        eprintln!(
            "plane1_custody_parity {name} ({origin}): full_listings={} custody_listings={} full_bytes={} custody_bytes={} unpinned_discovered={} accounts={} reserves={}",
            full.view().listings().len(),
            custody.view().listings().len(),
            full_bytes.len(),
            custody_bytes.len(),
            cold_unpinned.len(),
            custody.view().accounts().len(),
            custody.view().open_reserves().len(),
        );
    }
    assert!(
        dropped_any_catalog,
        "expected real multi-venue corpora to drop unpinned catalog listings in custody mode"
    );
}

/// One immediate close, four fractional executions. The activity statement
/// names the automatic indicator but only the entry receipt proves API scope.
#[test]
fn private_entry_proves_the_same_fee_scope_to_the_pool_and_the_order() {
    let records = load_records("tape-20261215T0343Z-pmus-unwind/records.bin");
    let (origin, account, client) = records.iter().find_map(|receipt| {
        if let tape::record::Record::OrderIntent {
            origin, account, client_order_id, ..
        } = &receipt.record {
            Some((origin, account, client_order_id))
        } else {
            None
        }
    }).expect("the recorded sell");
    let reply = records.iter().find_map(|receipt| {
        if let tape::record::Record::Frame { channel, payload, .. } = &receipt.record {
            if channel == intake::entry::CHANNEL {
                return Some(serde_json::from_slice::<intake::entry::Reply>(payload).expect("native reply"));
            }
        }
        None
    }).expect("entry acknowledgement");
    assert_eq!(&reply.client, client);
    let native = intake::entry::submitted_id(&reply.body).expect("venue identity");
    for include_reply in [true, false] {
        let mut fold = Fold::declared().expect("declarations");
        fold.load_default_venue_terms().expect("terms");
        for receipt in &records {
            if !include_reply && matches!(&receipt.record,
                tape::record::Record::Frame { channel, .. } if channel == intake::entry::CHANNEL)
            {
                continue;
            }
            let out = fold.take(receipt);
            assert!(out.decode_error.is_none(), "receipt {} refused", receipt.seq.0);
            if matches!(receipt.seq.0, 260 | 1_013_722) {
                let positions = fold.view().account_positions(origin, account).expect("inventory");
                let mark = positions.positions.values().filter_map(|p| p.attestation.as_ref())
                    .find(|p| p.listing.id().code() == b"aachc-nfl-bestrecord-2027-01-10-sf")
                    .expect("recorded unwind");
                let (usd, principal) = mark.total_principal().expect("native position cost");
                let (quantity, cost) = if receipt.seq.0 == 260 {
                    (q(159, 100), q(13674, 10000))
                } else {
                    (q(142, 100), q(12212, 10000))
                };
                assert!(*usd == codec::num::usd_asset() && mark.qty == quantity && principal == &cost);
                assert!(mark.realized_pnl.as_ref().is_some_and(Q::is_zero));
            }
        }
        let view = fold.view();
        let usd = codec::num::usd_asset();
        let ledger = view.account(origin, account, &usd).expect("cash account");
        let mut fees = 0;
        let mut proceeds = Q::zero();
        for (id, inputs) in &ledger.order_fee_inputs {
            if inputs.order_id != native {
                continue;
            }
            let Ok(application) = view.order_fee_application(origin, account, &usd, id) else {
                panic!("missing fee prefix for {id}");
            };
            let posted = view.check_cash_posting(origin, account, &usd, id);
            let principal = format!("trade_p:{}", inputs.record_id);
            let Verdict::Established { checked } =
                view.check_cash_posting(origin, account, &usd, &principal)
            else {
                panic!("unverified principal for {id}");
            };
            proceeds = proceeds.add(&checked);
            if include_reply {
                assert!(matches!(application.check(), Verdict::Established { checked } if checked.is_zero()));
                assert!(matches!(posted, Verdict::Established { checked } if checked.is_zero()));
            } else {
                assert!(application.unresolved_scope.iter().any(|c| c.term == "order_entry"));
                assert!(matches!(application.check(), Verdict::Rejected { .. }));
                // Two keeper statements can still agree on an external
                // posting. They cannot discharge the desk's original debit.
                let key = (origin.clone(), account.clone(), client.clone());
                assert!(view.open_reserves().contains_key(&key));
                assert!(view.capital_release(&key).is_none());
            }
            fees += 1;
        }
        assert_eq!(fees, 4);
        assert!(proceeds == q(1462, 10000));
    }
}

#[test]
fn a_paid_terminal_exit_releases_its_debit_while_the_claim_is_still_open() {
    let mut records = load_records("tape-20261215T0343Z-pmus-unwind/records.bin");
    records.extend(load_records("tape-20261215T0343Z-pmus-unwind/coverage.bin"));
    records.sort_by_key(|receipt| receipt.seq.0);
    let mut fold = Fold::declared().expect("declarations");
    fold.load_default_venue_terms().expect("terms");
    let (inventory, earlier) = records.split_last().expect("the final position statement");
    assert!(matches!(&inventory.record, tape::record::Record::Frame { channel, .. }
        if channel == "rest/positions"));
    let mut exits = 0;
    for receipt in earlier {
        if let tape::record::Record::OrderIntent { origin, account, payload, .. } = &receipt.record {
            let meta: serde_json::Value = serde_json::from_slice(payload).expect("order");
            let wire = codec::order_wire::decode_order_wire(origin, &meta["body"], fold.folded())
                .expect("venue close");
            assert!(wire.reduce_only && wire.side == exact::schema::Side::Sell);
            let listing = fold.view().resolved_listing_by_code(origin, &wire.listing_code)
                .expect("executed listing").agreement;
            let (side, qty) = wire.position_commitment().expect("contracts");
            assert!(qty == q(17, 100));
            let check = |view: &View, quantity: Q, pending: Option<Q>| {
                view.check_close_inventory(origin, account, &listing, side, &quantity, pending.into_iter())
            };
            let allowed = q(142, 100);
            let exceeds = q(145, 100);
            assert!(matches!(check(fold.view(), allowed.clone(), Some(qty.clone())),
                Funded::Admits { left } if left.is_zero()));
            assert!(matches!(check(fold.view(), exceeds.clone(), Some(qty)),
                Funded::Short { by } if by == q(3, 100)));
            assert!(fold.take(receipt).decode_error.is_none());
            assert!(matches!(check(fold.view(), allowed, None),
                Funded::Admits { left } if left.is_zero()));
            assert!(matches!(check(fold.view(), exceeds, None),
                Funded::Short { by } if by == q(3, 100)));
            exits += 1;
        } else {
            assert!(fold.take(receipt).decode_error.is_none(), "receipt {}", receipt.seq.0);
        }
    }
    assert_eq!(exits, 1);
    let (key, held) = fold.view().open_reserves().first_key_value().expect("uncovered execution");
    let key = key.clone();
    let asset = held.asset.clone();
    let loss = held.worst_loss.clone();
    let pool = (key.0.clone(), key.1.clone(), view::scoped_key(asset.id()));
    assert!(fold.view().reserved_debit(&pool) == held.worst_debit);
    assert!(held.worst_debit == q(303, 10000) && loss.is_positive());
    assert!(!matches!(fold.view().check_funded(&key.0, &key.1, &asset, &Q::zero()),
        Funded::Admits { .. }));
    assert!(fold.take(inventory).decode_error.is_none());
    let view = fold.view();
    let retained = view.open_reserves().get(&key).expect("remaining claim risk");
    let listing = retained.listing.as_ref().expect("unwound listing");
    assert!(matches!(view.check_close_inventory(&key.0, &key.1, listing, exact::schema::Side::Sell,
        &q(142, 100), std::iter::empty()), Funded::Admits { left } if left.is_zero()));
    assert!(!matches!(view.check_close_inventory(&key.0, &key.1, listing, exact::schema::Side::Buy,
        &q(1, 100), std::iter::empty()), Funded::Admits { .. }));
    assert!(retained.worst_debit.is_zero() && retained.worst_loss == loss);
    assert!(view.reserved_debit(&pool).is_zero());
    assert!(view.capital_release(&key).is_none());
    assert!(view.check_laws().is_ok());
    let Funded::Admits { left } = view.check_funded(&key.0, &key.1, &asset, &Q::zero()) else {
        panic!("covered exit must make its proceeds spendable");
    };
    assert!(left == q(1310366, 10000));
    assert!(matches!(view.check_funded(&key.0, &key.1, &asset, &left.add(&q(1, 10000))),
        Funded::Short { .. }));
}
