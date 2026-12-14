//! IBKR's first fill, read under the checked-in declarations from the records Ashburn recorded on
//! tape-20261214T0436Z (ACCEPTANCE B2: every account reconciles from trading inception).
//!
//! The desk bought 1 NHS_1226_790000_YES at 0.56, immediate-or-cancel (client order
//! fc-take-20261214T043803Z, perm 1424935702, execution 000187fc.6b1f22e4.01.01). TWS stated the
//! execution (taker: lastLiquidity 2) and its commission report (0.01), and the account's total
//! cash moved from 59.00 to 58.43. TWS states no cash posting for the execution's principal; the
//! execution's own statement under ForecastEx Rule 401(d) is that posting.
//!
//! The records are the ones the IBKR account path reads, copied byte for byte from the tape's
//! ledgers through cut 5,300,000: every record that is not a venue frame (the run, the word, the
//! desk's intents and their outcomes) and every IBKR frame except the release's recorded
//! venue/terms declaration and contract-data replies for other contracts. A release's recorded
//! declaration need not parse under a later grammar; what this control holds is the account law
//! under today's declarations.
use codec::order_wire::format_ratio;
use exact::certificate::Verdict;
use exact::funding::Funded;
use exact::num::{PosMag, Sign, Q};
use intake::Fold;
use tape::record::{decode_body, Envelope, Record};
use view::{AccountLedger, View};

/// Where the records are kept in the private store (`SEMARB_PRIVATE_EVIDENCE`).
const RECORDS: &str = "tape-20261214T0436Z-ibkr-account/records.bin";
/// The execution of the desk's taking order.
const TRADE: &str = "000187fc.6b1f22e4.01.01";
/// The desk's taking order, by the client id it entered under.
const TAKE: &str = "fc-take-20261214T043803Z";

fn q(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
}

/// The pinned records, each in its ledger framing: a little-endian u32 length, then the body.
fn records() -> Vec<Envelope> {
    let bytes = evidence::read(RECORDS);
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

/// Whether `needle` occurs in `bytes`.
fn contains(bytes: &[u8], needle: &[u8]) -> bool {
    let Some(last) = bytes.len().checked_sub(needle.len()) else {
        return false;
    };
    (0..=last).any(|at| bytes.get(at..at + needle.len()) == Some(needle))
}

/// Replace every occurrence of `from` in `bytes` with `to`, of the same length; how many.
fn replace(bytes: &mut [u8], from: &[u8], to: &[u8]) -> usize {
    assert_eq!(from.len(), to.len());
    let mut count = 0;
    let mut at = 0;
    while at + from.len() <= bytes.len() {
        if bytes.get(at..at + from.len()) == Some(from) {
            bytes
                .get_mut(at..at + from.len())
                .expect("in range")
                .copy_from_slice(to);
            count += 1;
            at += from.len();
        } else {
            at += 1;
        }
    }
    count
}

/// The records with the venue charging 0.02 for the execution in place of 0.01, and every
/// balance it states after it a cent lower to match: the cash still adds up, and only the fee
/// differs from the published terms.
fn charged_two_cents(mut records: Vec<Envelope>) -> Vec<Envelope> {
    // CommissionAndFeesReport.commissionAndFees (field 2, a double): 0.01 becomes 0.02.
    let cent = [0x11, 0x7b, 0x14, 0xae, 0x47, 0xe1, 0x7a, 0x84, 0x3f];
    let two_cents = [0x11, 0x7b, 0x14, 0xae, 0x47, 0xe1, 0x7a, 0x94, 0x3f];
    let (mut fees, mut totals) = (0, 0);
    for envelope in &mut records {
        let Record::Frame { origin, payload, .. } = &mut envelope.record else {
            continue;
        };
        if origin != "ibkr" {
            continue;
        }
        // CommissionAndFeesReport is TWS message 259.
        if payload.get(..4) == Some(&259u32.to_be_bytes()[..]) && contains(payload, TRADE.as_bytes()) {
            fees += replace(payload, &cent, &two_cents);
        }
        totals += replace(payload, b"58.43", b"58.42");
    }
    // Each TWS connection states the execution's commission report: the order's and the session's.
    assert_eq!(fees, 2, "the execution's commission report, on both connections");
    assert!(totals > 0, "the balances stated after the fill");
    records
}

/// The records as if the desk had not sent the taking order: its intent and outcomes removed.
fn not_the_desks(records: Vec<Envelope>) -> Vec<Envelope> {
    records
        .into_iter()
        .filter(|envelope| {
            !matches!(
                &envelope.record,
                Record::OrderIntent { client_order_id, .. }
                    | Record::OrderOutcome { client_order_id, .. } if client_order_id == TAKE
            )
        })
        .collect()
}

fn fold(records: &[Envelope]) -> Fold {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and their documents");
    for envelope in records {
        let _ = fold.take(envelope);
        // The law's stepped state is the law over each ledger, after every record.
        if let Err(behind) = fold.view().check_laws() {
            panic!("at record {}: {behind}", envelope.seq.0);
        }
    }
    fold
}

/// The account the fill is in.
fn ledger(view: &View) -> &AccountLedger {
    view.accounts()
        .values()
        .find(|ledger| ledger.origin == "ibkr" && ledger.fills.contains_key(TRADE))
        .expect("the account the execution is in")
}

fn established(view: &View, ledger: &AccountLedger) -> bool {
    matches!(
        view.check_pool_conservation("ibkr", &ledger.account, &ledger.asset),
        Verdict::Established { .. }
    )
}

#[test]
fn the_first_ibkr_fill_is_explained_by_its_principal_and_commission_and_the_pool_stays_funded() {
    let fold = fold(&records());
    let view = fold.view();
    let ledger = ledger(view);
    // The venue's total after the fill, as it states it.
    assert!(ledger.attested_total_cash == Some(q(5843, 100)));
    // 59.00 - 0.56 - 0.01 = 58.43: the principal the execution states and the commission the
    // venue reports.
    let posted = |id: String| ledger.postings.get(&id).map(|posting| posting.amount.clone());
    assert!(posted(format!("fill_p:{TRADE}")) == Some(q(56, 100).neg()));
    assert!(posted(format!("comm:{TRADE}")) == Some(q(1, 100).neg()));
    // Every posting since the opening holds to its declared term, every total since is
    // explained, and the bought contract's position with it.
    assert!(established(view, ledger), "the pool is established after the fill");
    // The pool funds the next order: its cash less what the open order still holds.
    let reserved = view
        .open_reserves()
        .values()
        .filter(|reserve| reserve.origin == "ibkr" && reserve.account == ledger.account)
        .fold(Q::zero(), |sum, reserve| sum.add(&reserve.worst_debit));
    let expected = q(5843, 100).sub(&reserved);
    match view.check_funded("ibkr", &ledger.account, &ledger.asset, &Q::zero()) {
        Funded::Admits { left } => assert!(
            left == expected,
            "funds {}, expected {}",
            format_ratio(&left),
            format_ratio(&expected)
        ),
        Funded::Short { by } => panic!("reserves exceed cash by {}", format_ratio(&by)),
        Funded::Invalid { .. } => panic!("the pool's funding figures are not bound"),
    }
}

#[test]
fn a_commission_off_the_declared_fee_on_the_desks_own_order_is_not_established() {
    let fold = fold(&charged_two_cents(records()));
    let view = fold.view();
    let ledger = ledger(view);
    assert!(ledger.attested_total_cash == Some(q(5842, 100)));
    // The cash adds up (59.00 - 0.56 - 0.02 = 58.42), but ForecastEx's published fee for the
    // taker is 0.01: an order the desk sent is held to its declared terms.
    assert!(!established(view, ledger));
}

#[test]
fn on_an_order_the_desk_did_not_send_the_venues_commission_stands_as_it_states_it() {
    // The commission report is the venue's one statement of the fee (the execution's own fee
    // field states nothing of it), so it stands, at either figure, and the cash it moved
    // explains the total.
    for records in [not_the_desks(records()), not_the_desks(charged_two_cents(records()))] {
        let fold = fold(&records);
        let view = fold.view();
        let ledger = ledger(view);
        assert!(!view.desk_submitted(ledger, "perm:1424935702"));
        assert!(established(view, ledger), "a venue-stated commission stands");
    }
}

/// The records with every balance stated after the fill a cent lower and nothing else changed:
/// the postings no longer explain the venue's figure.
fn balances_a_cent_lower(mut records: Vec<Envelope>) -> Vec<Envelope> {
    let mut totals = 0;
    for envelope in &mut records {
        let Record::Frame { origin, payload, .. } = &mut envelope.record else {
            continue;
        };
        if origin == "ibkr" {
            totals += replace(payload, b"58.43", b"58.42");
        }
    }
    assert!(totals > 0, "the balances stated after the fill");
    records
}

#[test]
fn the_law_names_where_it_stops_with_the_figures_it_compared() {
    // Established: nothing to name.
    let fold_real = fold(&records());
    let view = fold_real.view();
    let real = ledger(view);
    assert!(view.pool_cause("ibkr", &real.account, &real.asset).is_none());

    // A total the postings do not explain: the statement before it (the opening, 59.00), the
    // postings received between (the principal, then the commission), the figure they give
    // (58.43), the venue's (58.42), and the difference.
    let fold_lower = fold(&balances_a_cent_lower(records()));
    let view = fold_lower.view();
    let lower = ledger(view);
    let Some(view::PoolCause::Unexplained(unexplained)) =
        view.pool_cause("ibkr", &lower.account, &lower.asset)
    else {
        panic!("an unexplained total");
    };
    assert_eq!(unexplained.cut, 4_491_192);
    assert!(unexplained.previous == q(59, 1));
    let postings: Vec<(&str, &Q)> = unexplained
        .postings
        .iter()
        .map(|(id, amount)| (id.as_str(), amount))
        .collect();
    let principal = format!("fill_p:{TRADE}");
    let commission = format!("comm:{TRADE}");
    assert!(
        postings
            == vec![
                (principal.as_str(), &q(56, 100).neg()),
                (commission.as_str(), &q(1, 100).neg())
            ]
    );
    assert!(unexplained.expected == q(5843, 100));
    assert!(unexplained.stated == q(5842, 100));
    assert!(unexplained.difference == q(1, 100).neg());

    // A posting off its term: the commission, at the figure the venue charged.
    let fold_charged = fold(&charged_two_cents(records()));
    let view = fold_charged.view();
    let charged = ledger(view);
    let Some(view::PoolCause::Posting { id, amount }) =
        view.pool_cause("ibkr", &charged.account, &charged.asset)
    else {
        panic!("a posting off its term");
    };
    assert_eq!(id, commission);
    assert!(amount == q(2, 100).neg());
}

#[test]
fn the_law_steps_by_the_record_received_and_derives_only_where_a_step_does_not_decide_it() {
    // The state the fold kept is the law over the ledger as it stands (under debug assertions
    // the fold holds that after every account event), and it got there by steps: the times it
    // was derived over the whole ledger are few against the records it read.
    let fold = fold(&records());
    let view = fold.view();
    let ledger = ledger(view);
    let law = &ledger.law;
    assert!(law.opening.is_some());
    assert!(view.opening(ledger) == law.opening);
    let records = u64::try_from(ledger.postings.len() + ledger.cash_attestations.len())
        .expect("a count fits u64");
    assert!(law.derived < records);
}

#[test]
fn a_desks_fee_term_whose_cited_document_is_not_retained_is_refused() {
    // Load the checked-in venue terms and every cited document except `ibkr_commissions_fees`,
    // which governs `ibkr.forecastex_taker_fee` (and not `ibkr.execution_principal`). The
    // principal still reconciles, while the desk's commission posting fails with
    // `PostingTermMissing`.
    let dir = codec::terms::locate_sources_dir().expect("rows/sources");
    let terms = codec::terms::load_venue_terms_dir(&dir).expect("checked-in venue terms");
    let docs = codec::accounting::archived_documents(&dir, &terms).expect("cited documents");
    let mut dropped = 0usize;
    let mut fold = Fold::declared().expect("checked-in declarations");
    let zero_stamp = view::Stamp {
        wall_ns: 0,
        monotonic_ns: 0,
    };
    for ev in &terms {
        fold.folded_mut().apply(0, zero_stamp, ev);
    }
    for ev in &docs {
        if matches!(
            ev,
            view::Event::SourceServed { source, .. }
                if source.id().code() == b"ibkr_commissions_fees"
        ) {
            dropped += 1;
            continue;
        }
        fold.folded_mut().apply(0, zero_stamp, ev);
    }
    assert_eq!(dropped, 1, "expected to withhold ibkr_commissions_fees once");
    for envelope in &records() {
        let _ = fold.take(envelope);
    }
    let view = fold.view();
    let ledger = ledger(view);
    assert!(matches!(
        view.check_pool_conservation("ibkr", &ledger.account, &ledger.asset),
        Verdict::Rejected {
            reason: exact::certificate::RejectReason::PostingTermMissing
        }
    ));
    let Some(view::PoolCause::Posting { id, .. }) =
        view.pool_cause("ibkr", &ledger.account, &ledger.asset)
    else {
        panic!("expected PoolCause::Posting for the unretained fee term");
    };
    assert_eq!(id, format!("comm:{TRADE}"));
}

#[test]
fn a_total_the_postings_do_not_explain_is_pending_until_the_venue_states_one_they_do() {
    // The venue states its total after the fill more than once. With only the first of those
    // a cent lower, the account is pending at it (a statement that does not reflect what was
    // received before it) and established again at the next, which the postings explain.
    let real = fold(&records());
    let totals: Vec<u64> = ledger(real.view())
        .cash_attestations
        .iter()
        .filter(|(_, attested)| attested.total_cash == q(5843, 100))
        .map(|(cut, _)| *cut)
        .collect();
    eprintln!("totals after the fill at cuts {totals:?}");
    let (first, second) = match totals.as_slice() {
        [first, second, ..] => (*first, *second),
        [] | [_] => panic!("the venue states the total after the fill more than once"),
    };
    let mut records = records();
    let mut lowered = 0;
    for envelope in &mut records {
        if envelope.seq.0 >= second {
            continue;
        }
        if let Record::Frame { origin, payload, .. } = &mut envelope.record {
            if origin == "ibkr" {
                lowered += replace(payload, b"58.43", b"58.42");
            }
        }
    }
    assert!(lowered > 0, "the first total after the fill");
    let upto: Vec<Envelope> = records
        .iter()
        .filter(|envelope| envelope.seq.0 < second)
        .cloned()
        .collect();
    let pending = fold(&upto);
    let view = pending.view();
    let account = ledger(view);
    assert!(!established(view, account));
    let Some(view::PoolCause::Unexplained(unexplained)) =
        view.pool_cause("ibkr", &account.account, &account.asset)
    else {
        panic!("an unexplained total");
    };
    assert_eq!(unexplained.cut, first);
    assert!(unexplained.stated == q(5842, 100));
    let resolved = fold(&records);
    let view = resolved.view();
    let account = ledger(view);
    assert!(established(view, account), "the next total is explained");
    assert!(view.pool_cause("ibkr", &account.account, &account.asset).is_none());
    assert!(matches!(
        view.check_opening_cash(account),
        Verdict::Established { checked } if checked == q(5843, 100)
    ));
}

#[test]
fn a_day_two_flex_trade_matching_the_tws_execution_deduplicates_without_conflict_and_disagreements_fail_closed()
{
    let base = records();
    let (last_seq, last_stamp) = {
        let last = base.last().expect("at least one record");
        (last.seq.0, last.stamp)
    };
    let first_fill_pos = base
        .iter()
        .position(|envelope| {
            matches!(
                &envelope.record,
                Record::Frame { origin, payload, .. }
                    if origin == "ibkr" && contains(payload, TRADE.as_bytes())
            )
        })
        .expect("the recorded execution frame");
    let balance_after_fill = base
        .iter()
        .rev()
        .find(|envelope| {
            matches!(
                &envelope.record,
                Record::Frame { origin, payload, .. }
                    if origin == "ibkr"
                        && contains(payload, b"TotalCashValue")
                        && contains(payload, b"58.43")
            )
        })
        .expect("a TotalCashValue attestation stating 58.43")
        .clone();

    let flex_frame = |seq: u64, stamp: tape::clock::Stamp, trade_xml: &str| Envelope {
        seq: tape::record::Seq(seq),
        stamp,
        record: Record::Frame {
            stream_id: 99,
            origin: "ibkr".to_owned(),
            channel: "flex/statement".to_owned(),
            account: String::new(),
            direction: tape::record::Direction::In,
            kind: 200,
            payload: format!(
                r#"<FlexQueryResponse queryName="Ledger" type="AF"><FlexStatements count="1"><FlexStatement accountId="U30490765" fromDate="20260101" toDate="20261214" period="YearToDate" whenGenerated="20261214;120000"><AccountInformation dateOpened="20261204" accountId="U30490765" currency="USD" ibEntity="IBLLC-US" /><CashReport><CashReportCurrency accountId="U30490765" currency="BASE_SUMMARY" levelOfDetail="BaseCurrency" startingCash="0" endingCash="58.43" /></CashReport><OpenPositions /><Trades>{trade_xml}</Trades><CashTransactions><CashTransaction dateTime="20261204;230919" type="Deposits/Withdrawals" amount="10" currency="USD" accountId="U30490765" transactionID="44698300649" /><CashTransaction dateTime="20261204;232056" type="Deposits/Withdrawals" amount="49" currency="USD" accountId="U30490765" transactionID="44700162376" /></CashTransactions></FlexStatement></FlexStatements></FlexQueryResponse>"#
            )
            .into_bytes(),
        },
    };
    let matching_trade = format!(
        r#"<Trade accountId="U30490765" currency="USD" symbol="NHS 261204C00790000" tradeID="9000001" ibExecID="{TRADE}" dateTime="20261213;233804" buySell="BUY" quantity="1" tradePrice="0.56" proceeds="-0.56" taxes="0" ibCommission="-0.01" ibCommissionCurrency="USD" netCash="-0.57" levelOfDetail="EXECUTION" />"#
    );

    // Positive 1 (live order: TWS day-1 execution first, day-2 Flex statement second, followed by
    // another TWS 58.43 attestation): zero duplicate postings, zero conflicts, exact funding.
    let mut tws_then_flex = base.clone();
    let flex_seq = last_seq + 1;
    tws_then_flex.push(flex_frame(flex_seq, last_stamp, &matching_trade));
    tws_then_flex.push(Envelope {
        seq: tape::record::Seq(flex_seq + 1),
        stamp: last_stamp,
        record: balance_after_fill.record.clone(),
    });
    let folded = fold(&tws_then_flex);
    let view = folded.view();
    let acct = ledger(view);
    assert!(acct.conflicts.is_empty(), "conflicts: {:?}", acct.conflicts);
    assert!(
        !acct.postings.contains_key("flex:trade:9000001"),
        "no duplicate flex:trade posting for an ibExecID fill"
    );
    assert!(established(view, acct), "pool stays established after day-2 Flex");
    let reserved = view
        .open_reserves()
        .values()
        .filter(|reserve| reserve.origin == "ibkr" && reserve.account == acct.account)
        .fold(Q::zero(), |sum, reserve| sum.add(&reserve.worst_debit));
    let expected = q(5843, 100).sub(&reserved);
    assert!(matches!(
        view.check_funded("ibkr", &acct.account, &acct.asset, &Q::zero()),
        Funded::Admits { left } if left == expected
    ));

    // Positive 2 (reverse arrival order: Flex arrives after opening and before TWS
    // ExecutionDetails/CommissionReport): identical established verdict, zero conflicts, zero
    // fee/principal weakening.
    let mut flex_then_tws = base.clone();
    let insert_at = (1..=first_fill_pos)
        .rev()
        .find(|&idx| base[idx - 1].seq.0 + 1 < base[idx].seq.0)
        .expect("an unused sequence slot before the first fill frame");
    let early_seq = base[insert_at - 1].seq.0 + 1;
    flex_then_tws.insert(
        insert_at,
        flex_frame(early_seq, base[insert_at].stamp, &matching_trade),
    );
    let folded_early = fold(&flex_then_tws);
    let view_early = folded_early.view();
    let acct_early = ledger(view_early);
    assert!(
        acct_early.conflicts.is_empty(),
        "reverse-order conflicts: {:?}",
        acct_early.conflicts
    );
    assert!(
        established(view_early, acct_early),
        "pool establishes identically when Flex arrives before TWS"
    );

    // Adversarial 1: Flex disagrees on `proceeds` (-0.55 vs TWS -0.56, netCash -0.56) -> conflict,
    // fail closed.
    let mut bad_proceeds = base.clone();
    bad_proceeds.push(flex_frame(
        flex_seq,
        last_stamp,
        &matching_trade
            .replace(r#"proceeds="-0.56""#, r#"proceeds="-0.55""#)
            .replace(r#"netCash="-0.57""#, r#"netCash="-0.56""#),
    ));
    let folded_bad_pr = fold(&bad_proceeds);
    let acct_bad_pr = ledger(folded_bad_pr.view());
    assert!(!acct_bad_pr.conflicts.is_empty(), "proceeds mismatch must conflict");
    assert!(!established(folded_bad_pr.view(), acct_bad_pr));

    // Adversarial 2: Flex disagrees on `ibCommission` (-0.02 vs TWS -0.01, netCash -0.58) ->
    // conflict, fail closed.
    let mut bad_comm = base.clone();
    bad_comm.push(flex_frame(
        flex_seq,
        last_stamp,
        &matching_trade
            .replace(r#"ibCommission="-0.01""#, r#"ibCommission="-0.02""#)
            .replace(r#"netCash="-0.57""#, r#"netCash="-0.58""#),
    ));
    let folded_bad_cm = fold(&bad_comm);
    let acct_bad_cm = ledger(folded_bad_cm.view());
    assert!(!acct_bad_cm.conflicts.is_empty(), "commission mismatch must conflict");
    assert!(!established(folded_bad_cm.view(), acct_bad_cm));

    // Adversarial 3: Flex carries an internal netCash contradiction (-0.58 vs -0.56 + -0.01 + 0) ->
    // rejected at decode (undecoded receipt blocks new orders on the origin, never silently shifts
    // the opening).
    let mut bad_net_fold = Fold::declared().expect("checked-in declarations");
    bad_net_fold
        .load_default_venue_terms()
        .expect("published declarations and their documents");
    for envelope in &base {
        let out = bad_net_fold.take(envelope);
        assert!(out.decode_error.is_none());
    }
    let bad_net_env = flex_frame(
        flex_seq,
        last_stamp,
        &matching_trade.replace(r#"netCash="-0.57""#, r#"netCash="-0.58""#),
    );
    let bad_net_out = bad_net_fold.take(&bad_net_env);
    assert!(
        bad_net_out.decode_error.is_some(),
        "internal netCash contradiction must fail closed at decode"
    );
}
