//! Paired replays of archived Kalshi records. The variant changes one causal coordinate at a
//! time on the same receipt schedule. Neither run sends anything or reads live credentials.

use exact::name::Agreement;
use exact::num::{Mag, PosQ, Q};
use intake::Fold;
use latent::{Latent, LatentState, Payout, PayoutLaw, PayoutLesson};
use tape::clock::Stamp;
use tape::record::{Direction, Envelope, Record, Seq};
use view::{Event, ReconciliationWindow};

fn frame(name: &str, channel: &str) -> Record {
    venue_frame("kalshi", name, channel)
}

fn venue_frame(origin: &str, name: &str, channel: &str) -> Record {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures")
        .join(origin)
        .join(name);
    let data: serde_json::Value =
        serde_json::from_slice(&std::fs::read(file).expect("recorded frame")).expect("json");
    Record::Frame {
        stream_id: 1,
        origin: origin.into(),
        channel: channel.into(),
        account: "member".into(),
        direction: Direction::In,
        kind: if channel == "ws/v2" { 1 } else { 200 },
        payload: serde_json::to_vec(&data["payload"]).expect("payload"),
    }
}

fn decode(cut: u64, record: Record) -> Vec<Event> {
    let result = Fold::declared().expect("checked-in declarations").take(&Envelope {
        seq: Seq(cut),
        stamp: Stamp {
            wall_ns: cut,
            monotonic_ns: cut,
        },
        record,
    });
    assert!(result.decode_error.is_none(), "{:?}", result.decode_error);
    assert!(
        !result.events.is_empty(),
        "record must exercise the decoder"
    );
    result.events
}

fn replay(model: &Latent, listing: &Agreement, steps: &[Vec<Event>]) -> (LatentState, PayoutLaw) {
    let mut view = view::View::new();
    let mut state = LatentState::new();
    for (i, events) in steps.iter().enumerate() {
        let cut = u64::try_from(i).expect("control cut");
        let stamp = view::Stamp {
            wall_ns: cut + 100,
            monotonic_ns: cut + 100,
        };
        view.advance(cut, stamp);
        for event in events {
            view.apply(cut, stamp, event);
        }
        model
            .step(&mut state, &view, stamp, Some("paired"), events)
            .expect("step");
        assert!(state.cut() == Some(&view.cut()));
    }
    let question = Payout {
        listing: listing.clone(),
        whole: PosQ::one(),
        branch: None,
    };
    let issued = model
        .issue_payout(&state, &view, &question)
        .expect("prospective read");
    assert!(
        model
            .payout(&state, &view, &question)
            .expect("repeat")
            .answer
            == issued.reading.answer
    );
    (state, issued.reading.answer)
}

#[path = "factor_controls.rs"]
mod factor_controls;

#[test]
fn a_late_parent_and_revised_strike_are_exported_at_their_own_cuts() {
    use exact::name::{Quantity, Scoped};
    use exact::schema::{Param, ParamValue};
    let listing_frame = decode(
        0,
        frame("catalog/rest_market_binary_strike.json", "rest/markets"),
    );
    let Event::ListingDeclared { params, .. } = &listing_frame[0] else {
        panic!("declaration")
    };
    let parent = params
        .iter()
        .find_map(|p| {
            if let ParamValue::Agreement { agreement } = &p.value {
                Some(agreement.clone())
            } else {
                None
            }
        })
        .expect("market's event");
    let series = Agreement::of(Scoped::of(b"kalshi series", b"KXBTC15M"));
    let parent_event = |agreement| Event::AgreementTerms {
        agreement: parent.clone(),
        params: vec![Param {
            quantity: Quantity::of(Scoped::of(b"term", b"series")),
            value: ParamValue::Agreement { agreement },
        }],
    };
    let mut changed = listing_frame.clone();
    let Event::ListingDeclared { params, .. } = &mut changed[0] else {
        panic!("declaration")
    };
    let strike = params
        .iter_mut()
        .find(|p| p.quantity.id().code() == b"floor strike")
        .expect("strike");
    strike.value = ParamValue::Scalar {
        value: Q::from_u64(47_661),
    };
    let steps = [
        listing_frame,
        vec![parent_event(series.clone())],
        changed.clone(),
        changed,
        vec![parent_event(Agreement::of(Scoped::of(
            b"kalshi series",
            b"reassigned",
        )))],
    ];
    let mut graph = super::Ancestry::default();
    for event in steps.iter().flatten() {
        graph.observe(event);
    }
    let plan = graph.close(std::slice::from_ref(&series));
    let mut reference = Vec::new();
    for projection in [None, Some(&plan)] {
        let mut lag = super::Lag {
            under: vec![series.clone()],
            selected: Default::default(),
            children: Default::default(),
            last_top: Default::default(),
            declared: Default::default(),
            rows: 0,
        };
        let mut view = view::View::new();
        let mut history = Vec::new();
        for (i, batch) in steps.iter().enumerate() {
            let cut = u64::try_from(i).expect("cut");
            let at = view::Stamp {
                wall_ns: 100 + cut,
                monotonic_ns: 10 + cut,
            };
            for event in batch {
                if projection.is_none_or(|p| p.keeps(event)) {
                    view.apply(cut, at, event);
                }
            }
            lag.revisions(&mut history, &view, at, cut, batch, projection)
                .expect("write");
        }
        let text = std::str::from_utf8(&history).expect("CSV");
        assert_eq!(text.lines().count(), 3);
        let labels: Vec<_> = text
            .lines()
            .map(|s| s.split(',').take(4).collect::<Vec<_>>())
            .collect();
        assert_eq!(
            labels,
            [
                vec!["decl", "101", "11", "1"],
                vec!["decl", "102", "12", "2"],
                vec!["unselected", "104", "14", "4"]
            ]
        );
        let revision = text.lines().nth(1).expect("revision");
        let terms = revision.split(',').nth(12).expect("terms field");
        assert!(terms.split(';').any(|term| term == "floor strike=47661"));
        if projection.is_none() {
            reference = history;
        } else {
            assert_eq!(reference, history);
        }
    }
}

#[test]
fn recorded_private_values_cannot_move_the_world_or_its_payout_law() {
    let model = Latent::new(42);
    let print = decode(0, frame("trade_print.json", "ws/v2"));
    let Event::TradePrint { listing, .. } = &print[0] else {
        panic!("missing public trade")
    };
    let balance = decode(
        1,
        frame("account/rest_portfolio_balance.json", "rest/balance"),
    );
    let fills = decode(2, frame("account/rest_portfolio_fills.json", "rest/fills"));
    let order = decode(
        3,
        frame("account/rest_portfolio_orders.json", "rest/orders"),
    );
    let asset = balance
        .iter()
        .find_map(|ev| {
            if let Event::BalanceAttested { asset, .. } = ev {
                Some(asset.clone())
            } else {
                None
            }
        })
        .expect("recorded settlement currency");
    let cap = Event::WordStated {
        acting: vec!["kalshi".into()],
    };
    let window = Event::HistoryWindow {
        origin: "kalshi".into(),
        account: "member".into(),
        asset: asset.clone(),
        stream: "rest/fills".into(),
        required_streams: vec!["rest/fills".into()],
        window: ReconciliationWindow::FromWitnessedOpening {
            opening: Q::one(),
            effective_from: None,
        },
    };
    let intent = Event::OrderSubmitted {
        client_order_id: "paired-control".into(),
        origin: "kalshi".into(),
        account: "member".into(),
        asset,
        worst_debit: Q::one(),
        worst_loss: Q::one(),
        order_intent: None,
        listing: None,
        body_sha256: None,
        body_bytes: 0,
        governing_term_sources: Vec::new(),
    };
    let original = vec![
        print.clone(),
        balance,
        fills,
        order,
        vec![cap, intent, window],
    ];
    let (base, law) = replay(&model, listing, &original);
    let mut violations = Vec::new();
    for case in [
        "balance",
        "posting",
        "fee",
        "order account",
        "authorization",
        "reserve",
        "opening",
        "public trade",
    ] {
        let mut changed = original.clone();
        let mut n = 0;
        for ev in changed.iter_mut().flatten() {
            if let ("balance", Event::BalanceAttested { available, .. }) = (case, &mut *ev) {
                *available = Some(Q::from_u64(900_000));
            } else if let ("posting", Event::CashPosting { amount, .. }) = (case, &mut *ev) {
                *amount = amount.add(&Q::from_u64(1000));
            } else if let ("fee", Event::Fill { fee, .. }) = (case, &mut *ev) {
                *fee = fee.add(&Q::from_u64(1000));
            } else if let ("order account", Event::OrderState { account, .. }) = (case, &mut *ev) {
                account.push_str("-other");
            } else if let ("authorization", Event::WordStated { acting }) = (case, &mut *ev) {
                acting.push("polymarket-us".into());
            } else if let (
                "reserve",
                Event::OrderSubmitted {
                    worst_debit,
                    worst_loss,
                    ..
                },
            ) = (case, &mut *ev)
            {
                *worst_debit = Q::from_u64(42_000);
                *worst_loss = Q::from_u64(25_000);
            } else if let (
                "opening",
                Event::HistoryWindow {
                    window: ReconciliationWindow::FromWitnessedOpening { opening, .. },
                    ..
                },
            ) = (case, &mut *ev)
            {
                *opening = Q::from_u64(90_000);
            } else if let ("public trade", Event::TradePrint { price, .. }) = (case, &mut *ev) {
                *price = Q::one().sub(price);
            } else {
                continue;
            }
            n += 1;
        }
        assert_ne!(n, 0, "missing {case} control");
        let (other, answer) = replay(&model, listing, &changed);
        let changed_sum = other.universe() != base.universe();
        let changed_law = law != answer;
        eprintln!("{case}: {n} perturbations, changed universe={changed_sum}, changed payout={changed_law}");
        if case == "public trade" {
            assert!(
                changed_sum && changed_law,
                "positive control must be sensitive"
            );
        } else {
            let filters_equal = base.len() == other.len()
                && base.subjects().all(|s| {
                    other.subject(s.subject()).is_some_and(|o| {
                        s.state()
                            .iter()
                            .map(|v| v.to_bits())
                            .eq(o.state().iter().map(|v| v.to_bits()))
                            && s.contribution() == o.contribution()
                            && s.records() == o.records()
                    })
                });
            if changed_sum || changed_law || !filters_equal || base.now() != other.now() {
                violations.push(case);
            }
        }
    }
    assert!(violations.is_empty(), "private influences: {violations:?}");
}

fn mutate(record: &Record, change: impl FnOnce(&mut serde_json::Value)) -> Record {
    let mut changed = record.clone();
    let Record::Frame { payload, .. } = &mut changed else {
        panic!("frame")
    };
    let mut json = serde_json::from_slice(payload).unwrap();
    change(&mut json);
    *payload = serde_json::to_vec(&json).unwrap();
    changed
}

#[test]
fn private_wire_terms_never_change_the_inherited_listing_or_its_law() {
    use serde_json::json;
    let public = decode(
        0,
        frame("catalog/rest_market_binary_strike.json", "rest/markets"),
    );
    let Event::ListingDeclared { listing, .. } = &public[0] else {
        panic!("listing")
    };
    let model = Latent::new(51);
    let (base, law) = replay(&model, listing, std::slice::from_ref(&public));
    let mut pairs = Vec::new();
    let balance = frame("account/rest_portfolio_balance.json", "rest/balance");
    for shard in 0..4 {
        pairs.push((
            balance.clone(),
            mutate(&balance, |v| {
                v["balance_breakdown"][shard]["balance"] = json!("777.1234")
            }),
        ));
    }
    // The recorded positions response is empty. Inject exposure on the real parent as
    // an adversarial wire control, not evidence that the account held this position.
    let positions = mutate(
        &frame("account/rest_portfolio_positions.json", "rest/positions"),
        |v| {
            v["event_positions"] = json!([{"event_ticker":"KXBTC15M-26DEC071730","event_exposure_dollars":"1.00","realized_pnl_dollars":"2.00"}]);
        },
    );
    for field in ["event_exposure_dollars", "realized_pnl_dollars"] {
        pairs.push((
            positions.clone(),
            mutate(&positions, |v| {
                v["event_positions"][0][field] = json!("987.65")
            }),
        ));
    }
    let rates = venue_frame(
        "coinbase",
        "account/rest_transaction_summary.json",
        "rest/transaction_summary",
    );
    for field in ["maker_fee_rate", "taker_fee_rate"] {
        pairs.push((
            rates.clone(),
            mutate(&rates, |v| v["fee_tier"][field] = json!("0.1234")),
        ));
    }
    let margin = venue_frame(
        "coinbase",
        "account/rest_cfm_balance_summary.json",
        "rest/balance_summary",
    );
    pairs.push((
        margin.clone(),
        mutate(&margin, |v| {
            v["balance_summary"]["futures_buying_power"]["value"] = json!("237.25")
        }),
    ));
    for (test_index, (original, changed)) in pairs.into_iter().enumerate() {
        let mut terms = Vec::new();
        for wire in [original, changed] {
            let events = decode(1, wire);
            let private: Vec<_> = events
                .iter()
                .filter_map(|e| {
                    if let Event::AccountTerms { params, .. } = e {
                        Some(params.clone())
                    } else {
                        None
                    }
                })
                .collect();
            assert!(!private.is_empty());
            terms.push(private);
            // Accounting may also retain the complete frame as a source. Its
            // bindings, not the individual event's discriminant, determine custody.
            let (state, payout) = replay(&model, listing, &[public.clone(), events]);
            assert_eq!(
                state.world_len(),
                base.world_len(),
                "private case {test_index}"
            );
            assert_eq!(state.universe(), base.universe());
            assert!(state.now() == base.now() && payout == law);
        }
        assert!(terms[0] != terms[1], "mutation must reach private terms");
    }
}

#[test]
fn replay_checks_the_issued_law_at_its_original_cut_before_grading() {
    use desk::settlement::{
        journal::{archive_model, Journal},
        score::{LogLoss, Score},
    };
    use exact::name::Scoped;
    use tape::retention::StorageClass;
    use tape::store::{TapeConfig, TapeWriter};
    let first = 1_796_682_567_963_094_000;
    let second = 1_797_032_090_630_794_701;
    let active = frame("catalog/rest_market_binary_strike.json", "rest/markets");
    let mut settled = active.clone();
    let Record::Frame { payload, .. } = &mut settled else {
        panic!("market")
    };
    *payload = include_bytes!("settled_btc15m.json").to_vec();
    let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXBTC15M-26DEC071730-30"));
    let dir = std::env::temp_dir().join(format!(
        "forecast-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(
        &dir,
        TapeConfig::unbounded().with_blob_dir(dir.join("blobs")),
    )
    .unwrap();
    intake::fixture::declare(&writer, &["kalshi"]);
    let append = |at, record| {
        writer
            .append_batch_stamped(vec![(
                Stamp {
                    wall_ns: at,
                    monotonic_ns: at - first,
                },
                record,
                StorageClass::Permanent,
            )])
            .unwrap();
    };
    append(first, active);
    let mut issuer = Journal::open(&dir, Latent::new(43), Some(dir.join("blobs"))).unwrap();
    issuer.catch_up().unwrap();
    let domain = intake::forecast::NativeDomain {
        factors: vec![intake::forecast::NativeFactor {
            grading: None,
            id: "declared-grade-control".into(),
            asset: (b"asset".to_vec(), b"USD".to_vec()),
            claims: vec![view::scoped_key(listing.id())],
            outcomes: vec![vec!["0".into()], vec!["71/1000".into()], vec!["1".into()]],
            authority: vec![],
        }],
        rows: vec![vec![0], vec![1], vec![2]],
    };
    let m = archive_model(issuer.desk(), domain, None, None, None).unwrap();
    assert!(m.probabilities.iter().any(|v| v.split_once('/').is_some()));
    assert!(m
        .at_receipt(issuer.desk().view(), Seq(2), m.close_wall_ns)
        .is_err());
    let mut future = m.clone();
    future.model_training_cut = m.cut + 1;
    assert!(future.validate(Seq(6), first).is_err());
    let bytes = serde_json::to_vec(&m).unwrap();
    let store = writer.blob_store();
    let reference = (
        store.put(&bytes).unwrap(),
        u64::try_from(bytes.len()).unwrap(),
    );
    // Simulated physical receipts on the original timeline, including a retry.
    append(
        first + 1,
        frame("account/rest_portfolio_balance.json", "rest/balance"),
    );
    append(first + 2, m.record(reference));
    append(first + 3, m.record(reference));
    append(second, settled);
    writer.close("end").unwrap();
    let mut cursor = Journal::audit(&dir, Some(dir.join("blobs"))).unwrap();
    assert_eq!(cursor.advance_before(3).unwrap(), 0..0);
    assert!(cursor.binding(0).is_err());
    assert_eq!(cursor.advance_before(4).unwrap(), 0..1);
    assert_eq!(cursor.binding(0).unwrap().seq, 3);
    assert!(cursor.entries()[0].first_usable.is_none());
    assert_eq!(cursor.advance_before(4).unwrap(), 1..1);
    assert!(cursor.advance_before(3).is_err());
    assert_eq!(cursor.advance_before(5).unwrap(), 1..1);
    assert_eq!(cursor.duplicates(), 1);
    assert!(cursor.entries()[0].grades().is_none());
    assert_eq!(cursor.advance_before(6).unwrap(), 1..1);
    assert!(cursor.entries()[0].grades() == Some(vec![Q::one()]));
    let mut short = Journal::audit(&dir, Some(dir.join("blobs"))).unwrap();
    assert!(short.advance_before(8).is_err());
    assert_eq!(short.advance_before(7).unwrap(), 0..1);
    let mut replay = Journal::audit(&dir, Some(dir.join("blobs"))).unwrap();
    for observer in [&mut issuer, &mut replay] {
        observer.catch_up().unwrap();
        assert_eq!(observer.duplicates(), 1);
        assert_eq!(observer.entries().len(), 1);
        let entry = &observer.entries()[0];
        assert_eq!(entry.issue.seq, 3);
        assert_eq!(entry.issue.manifest.cut, 2);
        assert!(entry.resolved[0] == Some((5, Q::one())));
        let score = Score::joint(&entry.forecast, &entry.grades().unwrap(), 4).unwrap();
        assert!(score.brier.is_positive() && matches!(score.log_loss, LogLoss::Finite(_)));
        assert!(m.at_receipt(observer.desk().view(), Seq(7), first).is_err());
    }
    assert!(
        issuer.entries()[0].forecast.probabilities == replay.entries()[0].forecast.probabilities
    );
    assert!(replay
        .at_economic_cut(replay.tape_identity(), 2, 3, &m.domain)
        .is_err());
    calibration_controls(&replay.entries()[0].issue);
    let old = issuer.desk().latent().unwrap().clone();
    assert!(issuer.learn(f64::NAN).is_err());
    assert_eq!(issuer.desk().latent().unwrap().digest(), old.digest());
    assert_eq!(issuer.learn(0.001).unwrap(), 1);
    assert_eq!(issuer.learn(0.001).unwrap(), 0);
    let fitted = issuer.desk().latent().unwrap();
    assert_ne!(old.encoder_digest(), fitted.encoder_digest());
    let mut restarted = Journal::open(&dir, old, Some(dir.join("blobs"))).unwrap();
    assert_eq!(restarted.train_through_tail(0.001).unwrap(), 1);
    assert_eq!(restarted.desk().latent().unwrap().digest(), fitted.digest());
    assert_eq!(
        restarted.desk().state().unwrap().universe(),
        issuer.desk().state().unwrap().universe()
    );
    std::fs::write(store.path_for(&m.model_sha256), b"tampered").unwrap();
    assert!(Journal::audit(&dir, Some(dir.join("blobs")))
        .unwrap()
        .catch_up()
        .is_err());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn equal_length_public_clause_reversal_moves_the_predictive_state() {
    let original = frame("catalog/rest_market_binary_strike.json", "rest/markets");
    let altered = mutate(&original, |v| {
        let rule = &mut v["markets"][0]["rules_primary"];
        let s = rule.as_str().unwrap();
        let opposite = s.replace("at least", "at most ");
        assert_ne!(s, opposite);
        assert_eq!(s.len(), opposite.len());
        *rule = serde_json::Value::String(opposite);
    });
    let public = decode(0, original);
    let Event::ListingDeclared { listing, .. } = &public[0] else {
        panic!("listing")
    };
    let model = Latent::new(51);
    let (base, a) = replay(&model, listing, std::slice::from_ref(&public));
    let (changed, b) = replay(&model, listing, &[decode(0, altered)]);
    let key = latent::Subject::Agreement(listing.clone());
    assert_ne!(
        base.subject(&key).unwrap().state(),
        changed.subject(&key).unwrap().state()
    );
    assert!(
        a != b,
        "text should reach the payout head, not just the state"
    );
}

/// Four original public GET bodies in chronological order. Receipt stamps for
/// the injected diagnostic bets are synthetic; no credit for these as live bets.
#[test]
fn economic_handoff_rewinds_the_physical_receipt_and_refuses_stale_witnesses() {
    check_handoff(Trial::Serial);
}

#[test]
fn overlapping_forecasts_of_the_same_fix_cannot_spend_the_same_evidence_twice() {
    check_handoff(Trial::SameFix);
}

#[test]
fn a_late_joint_grade_arriving_while_the_next_issue_is_queued_cannot_fund_it() {
    check_handoff(Trial::LateLeg);
}

enum Trial {
    Serial,
    SameFix,
    LateLeg,
}

fn check_handoff(trial: Trial) {
    let overlap = !matches!(trial, Trial::Serial);
    let late = matches!(trial, Trial::LateLeg);
    use desk::settlement::journal::{archive_model, Journal};
    use intake::forecast::{Hypothesis, NativeDomain, NativeFactor, SourceVersion, TestFamily};
    use tape::blob::{digest_hex, sha256_bytes};
    use tape::retention::StorageClass;
    use tape::store::{TapeConfig, TapeWriter};
    let mut rows: Vec<serde_json::Value> =
        serde_json::from_slice(include_bytes!("btc_pair.json")).unwrap();
    if late {
        let eth: Vec<serde_json::Value> =
            serde_json::from_slice(include_bytes!("eth_leg.json")).unwrap();
        rows.extend(eth);
    }
    let dir = std::env::temp_dir().join(format!(
        "shadow-cut-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
    intake::fixture::declare(&writer, &["kalshi"]);
    let append = |wall, rec| {
        writer
            .append_batch_stamped(vec![(
                Stamp {
                    wall_ns: wall,
                    monotonic_ns: wall,
                },
                rec,
                StorageClass::Permanent,
            )])
            .unwrap();
    };
    let raw = |index: usize| {
        let bytes = rows[index]["body"].as_str().unwrap().as_bytes();
        assert_eq!(
            rows[index]["receipt"]["sha256"],
            digest_hex(&sha256_bytes(bytes))
        );
        let mut rec = frame("catalog/rest_market_binary_strike.json", "rest/markets");
        let Record::Frame { payload, .. } = &mut rec else {
            panic!("frame")
        };
        *payload = bytes.to_vec();
        (rows[index]["receipt"]["recorded"].as_u64().unwrap(), rec)
    };
    let mut previous = None;
    let mut issues = Vec::new();
    // The declaration is seq 0, so every tape coordinate below is one later.
    let second = if overlap { 6 } else { 5 };
    for (index, seq) in [(0, 1), (2, second)] {
        let (wall, active) = raw(index);
        append(wall, active);
        let mut journal = Journal::open(&dir, Latent::new(33), None).unwrap();
        journal.catch_up().unwrap();
        let factor = |journal: &Journal, seq| {
            let listing = journal
                .desk()
                .view()
                .listings()
                .into_iter()
                .find(|l| l.records.contains(&Mag::from_u64(seq)))
                .unwrap();
            let source = listing
                .params
                .iter()
                .find_map(|p| {
                    if let exact::schema::ParamValue::Inline { source, text } = &p.value {
                        if p.quantity.id().code() == b"primary rules" {
                            return Some(SourceVersion {
                                registry: source.id().registry().to_vec(),
                                code: source.id().code().to_vec(),
                                sha256: sha256_bytes(text.bytes()),
                                seq,
                            });
                        }
                    }
                    None
                })
                .unwrap();
            NativeFactor {
                grading: None,
                id: format!("nominal:{seq}"),
                asset: (b"asset".to_vec(), b"USD".to_vec()),
                claims: vec![view::scoped_key(listing.agreement.id())],
                outcomes: vec![vec!["0".into()], vec!["1".into()]],
                authority: vec![source],
            }
        };
        let single = NativeDomain {
            factors: vec![factor(&journal, seq)],
            rows: vec![vec![0], vec![1]],
        };
        let mut publish = |journal: &Journal, receipt, domain: &NativeDomain| {
            let (vertices, e) = if domain.factors.len() == 2 {
                (
                    vec![vec!["1/4".into(); 4]],
                    ["0", "2", "0", "2"].map(String::from).to_vec(),
                )
            } else {
                (
                    vec![vec!["1/2".into(); 2]],
                    if overlap {
                        vec!["0".into(), "2".into()]
                    } else {
                        vec!["1/2".into(), "3/2".into()]
                    },
                )
            };
            let family = TestFamily {
                protocol: [7; 32],
                risk: if overlap { "1/2" } else { "1/10" }.into(),
                previous,
                hypotheses: vec![Hypothesis {
                    id: [1; 32],
                    vertices,
                    e,
                    floor: if overlap { "1/2" } else { "0" }.into(),
                }],
            };
            let m =
                archive_model(journal.desk(), domain.clone(), Some(family), None, None).unwrap();
            let bytes = serde_json::to_vec(&m).unwrap();
            let hash = writer.blob_store().put(&bytes).unwrap();
            previous = Some(hash);
            append(
                receipt,
                m.record((hash, u64::try_from(bytes.len()).unwrap())),
            );
            issues.push(m);
        };
        // Interleave a second recorded claim and delay its final receipt
        // into the next issue's queue gap. Only delivery times are simulated.
        let mut wall = wall;
        if late && index == 0 {
            let (when, declaration) = raw(4);
            append(when, declaration);
            journal.catch_up().unwrap();
            wall = when;
            let joint = NativeDomain {
                factors: vec![single.factors[0].clone(), factor(&journal, 2)],
                rows: vec![vec![0, 0], vec![0, 1], vec![1, 0], vec![1, 1]],
            };
            publish(&journal, wall + 2, &joint);
        } else {
            let intervening = if late {
                raw(5).1
            } else {
                frame("account/rest_portfolio_balance.json", "rest/balance")
            };
            append(wall + 1, intervening);
            publish(&journal, wall + 2, &single);
        }
        if overlap {
            journal.catch_up().unwrap();
            publish(&journal, wall + 3, &single);
        }
        let (at, settled) = raw(index + 1);
        append(at, settled);
    }
    writer.close("test").unwrap();
    let mut journal = Journal::audit(&dir, None).unwrap();
    journal.catch_up().unwrap();
    let tape = journal.tape_identity();
    let cut = second + 1;
    let seq = second + 2;
    let query = &issues[if overlap { 2 } else { 1 }];
    let checked = journal
        .at_economic_cut(tape, cut, seq, &query.domain)
        .unwrap();
    assert_eq!(checked.desk.view().cut_u64(), cut);
    assert_eq!(checked.issue.seq, seq);
    assert_eq!(checked.survivors.len(), 1);
    let survivor = &checked.survivors[0];
    let q = |x| intake::forecast::number(x).unwrap();
    if overlap {
        if late {
            // BTC resolves first. Credit only its single-claim stake, even
            // though the auditor has both finals at the issue's physical seq.
            assert!(survivor.wealth == q("3/4"));
            assert!(survivor.pending_stake == q("1/2"));
            assert_eq!(survivor.settled_stakes, 1);
            let mut witness = journal.assessment(2).unwrap();
            assert!(witness.history[0].resolved == [Some((5, Q::one())), None]);
            assert!(journal.entries()[0].resolved[1] == Some((7, Q::one())));
            witness.history[0].resolved[1] = Some((7, Q::one()));
            assert!(witness.invert(&query.domain, 7).is_err());
            witness.history[0].resolved[1] = None;
            witness.history[0].resolved[0] = Some((5, q("1/2")));
            assert!(witness.invert(&query.domain, 7).is_err());
        } else {
            // Two wins on the SAME determination at seq 5. Multiplying 3/2 twice
            // would falsely reject at 2. Stakes 1/2 and 1/4 actually return 7/4
            // including the uncommitted 1/4.
            assert!(survivor.wealth == q("7/4"));
            assert!(survivor.pending_stake.is_zero());
            assert_eq!(survivor.settled_stakes, 2);
            overlap_controls(journal.assessment(3).unwrap());
            // Each physical fix answers two forecasts from distinct
            // original information sets, yet contributes a single update.
            let mut streaming = Journal::open(&dir, Latent::new(33), None).unwrap();
            assert_eq!(streaming.train_through_tail(0.001).unwrap(), 2);
            let learned = streaming.desk().latent().unwrap();
            let mut delayed = Journal::open(&dir, Latent::new(33), None).unwrap();
            delayed.catch_up().unwrap();
            assert!(delayed.learn(f64::NAN).is_err());
            assert_eq!(delayed.learn(0.001).unwrap(), 2);
            assert_eq!(delayed.desk().latent().unwrap().digest(), learned.digest());
            let mut restored = Journal::open(&dir, learned.clone(), None).unwrap();
            assert_eq!(restored.train_through_tail(0.001).unwrap(), 0);
            assert_eq!(restored.desk().latent().unwrap().digest(), learned.digest());
        }
        let outstanding = journal.assessment(1).unwrap();
        assert!(outstanding.history[0].first_usable.is_none());
        assert!(outstanding.history[0].resolved[0].is_none());
        assert!(journal
            .at_economic_cut(tape, 4, 4, &issues[1].domain)
            .is_err());
        let pending = journal
            .at_economic_cut(tape, 9, 9, &issues[3].domain)
            .unwrap();
        let current = &pending.survivors[0];
        // The late first bet pays 1 at seq 7, after the third stake (3/8)
        // was determined. Its return cannot retroactively double that stake.
        assert!(current.wealth == q(if late { "11/8" } else { "7/8" }));
        assert!(current.pending_stake == q(if late { "3/8" } else { "7/8" }));
        assert_eq!(current.settled_stakes, 2);
        assert!(journal.assessment(3).unwrap().history[2].resolved[0].is_none());
        assert!(journal.entries()[2].resolved[0] == Some((10, Q::one())));
    } else {
        assert_eq!(survivor.settled_stakes, 1);
        assert!(survivor.pending_stake.is_zero());
        assert!(survivor.wealth == q("3/2"));
    }
    let claim = query.domain.claims().next().unwrap();
    assert!(checked.desk.view().payout_fix(&claim).is_none());
    assert!(journal.desk().view().payout_fix(&claim).is_some());
    assert_eq!(checked.desk.view().last_stamp().unwrap().wall_ns, raw(2).0);
    assert!(journal
        .at_economic_cut(tape, 2, 3, &issues[0].domain)
        .is_err());
    assert!(journal
        .at_economic_cut(tape, cut + 1, seq, &query.domain)
        .is_err());
    assert!(journal
        .at_economic_cut(tape, cut, seq + 1, &query.domain)
        .is_err());
    let mut foreign = tape;
    foreign[0] ^= 1;
    assert!(journal
        .at_economic_cut(foreign, cut, seq, &query.domain)
        .is_err());
    let mut wrong = query.domain.clone();
    wrong.factors[0].authority[0].sha256[0] ^= 1;
    assert!(journal.at_economic_cut(tape, cut, seq, &wrong).is_err());
    std::fs::remove_file(writer.blob_store().path_for(&query.model_sha256)).unwrap();
    assert!(journal
        .at_economic_cut(tape, cut, seq, &query.domain)
        .is_err());
    std::fs::remove_dir_all(dir).unwrap();
}

/// Adversarial calibration schedules on the replayed issues above. These are
/// arithmetic controls only, not authentic replacements for their receipts.
fn overlap_controls(mut witness: desk::settlement::calibration::ShadowAssessment) {
    let domain = witness.current.manifest.domain.clone();
    let cut = witness.current.manifest.cut;
    let reseal = |s: &mut desk::settlement::calibration::ShadowAssessment, risk: &str| {
        let mut previous = None;
        for issue in s
            .history
            .iter_mut()
            .map(|step| &mut step.issue)
            .chain(std::iter::once(&mut s.current))
        {
            let family = issue.manifest.calibration.as_mut().unwrap();
            family.previous = previous;
            family.risk = risk.into();
            issue.manifest_sha256 =
                tape::blob::sha256_bytes(&serde_json::to_vec(&issue.manifest).unwrap());
            previous = Some(issue.manifest_sha256);
        }
    };
    // Before the first fix the entire test balance is already committed.
    // The second issue still has to be valid but cannot multiply the result.
    witness.history[0]
        .issue
        .manifest
        .calibration
        .as_mut()
        .unwrap()
        .hypotheses[0]
        .floor = "0".into();
    reseal(&mut witness, "1/10");
    let k = witness.invert(&domain, cut).unwrap();
    assert_eq!(k[0].settled_stakes, 1);
    assert!(k[0].pending_stake == Q::one() && k[0].wealth == Q::one());
    // With threshold 2 the exact same return excludes the hypothesis BEFORE
    // the next opening can reserve half the balance and mask the crossing.
    reseal(&mut witness, "1/2");
    assert!(
        matches!(witness.invert(&domain, cut), Err(s) if s == "all conditional hypotheses refuted")
    );
    for i in [1, 2] {
        let bet = &mut witness.history[i]
            .issue
            .manifest
            .calibration
            .as_mut()
            .unwrap()
            .hypotheses[0];
        bet.e[1] = "3".into();
        reseal(&mut witness, "1/10");
        assert!(
            matches!(witness.invert(&domain, cut), Err(s) if s == "refuted calibration e-factor")
        );
        witness.history[i]
            .issue
            .manifest
            .calibration
            .as_mut()
            .unwrap()
            .hypotheses[0]
            .e[1] = "2".into();
    }
    reseal(&mut witness, "1/10");
    witness.history[1].issue.seq = witness.history[0].issue.seq;
    assert!(witness.invert(&domain, cut).is_err());
}

#[test]
fn reader_joint_assignment_identifiers_match_the_independent_doge_projection() {
    use desk::settlement::reader::Projection;
    use tape::blob::digest_hex;
    let bytes = include_bytes!("doge_decision.json");
    let ids: serde_json::Value = serde_json::from_slice(include_bytes!("doge_ids.json")).unwrap();
    let projection = Projection::parse(bytes).unwrap();
    assert_eq!(digest_hex(&projection.reader), ids["reader_sha256"]);
    assert_eq!(digest_hex(&projection.decision), ids["decision_sha256"]);
    assert_eq!(projection.effects.len(), 4);
    for (id, effects) in &projection.effects {
        assert_eq!(effects.len(), 1);
        assert_eq!(digest_hex(&effects[0].0), ids["effect_node_id"]);
        assert_eq!(
            effects[0].1,
            ids["activation_by_assignment"][digest_hex(id)]
        );
    }
    let mut changed: serde_json::Value = serde_json::from_slice(bytes).unwrap();
    changed[3][0] = changed[3][1].clone();
    assert!(Projection::parse(&serde_json::to_vec(&changed).unwrap()).is_err());
}

// Use the real BTC declaration and settled grade in a controlled conditional test.
// The bets and later issue are adversarial controls, not live calibration evidence.
fn calibration_controls(issue: &desk::settlement::calibration::IssuedLaw) {
    use desk::settlement::calibration::{CalibrationStep, IssuedLaw, ShadowAssessment};
    use intake::forecast::{Hypothesis, TestFamily};
    let seal = |i: &mut IssuedLaw| {
        i.manifest_sha256 = tape::blob::sha256_bytes(&serde_json::to_vec(&i.manifest).unwrap())
    };
    let mut first = issue.clone();
    let h = |k, p: [&str; 3], bet: &str| Hypothesis {
        id: [k; 32],
        vertices: vec![p.map(String::from).to_vec()],
        e: vec!["0".into(), "0".into(), bet.into()],
        floor: "0".into(),
    };
    first.manifest.calibration = Some(TestFamily {
        protocol: [4; 32],
        risk: "1/10".into(),
        previous: None,
        hypotheses: vec![
            h(1, ["9/10", "0", "1/10"], "10"),
            h(2, ["0", "0", "1"], "1"),
        ],
    });
    seal(&mut first);
    let domain = first.manifest.domain.clone();
    let no_history = ShadowAssessment {
        current: first.clone(),
        history: vec![],
    };
    let issued_at = no_history.current.manifest.cut;
    assert_eq!(no_history.invert(&domain, issued_at).unwrap().len(), 2);
    let mut current = first.clone();
    current.manifest.cut = 5;
    current.seq = 6;
    current.manifest.calibration.as_mut().unwrap().previous = Some(first.manifest_sha256);
    seal(&mut current);
    let mut shadow = ShadowAssessment {
        current,
        history: vec![CalibrationStep {
            issue: first,
            first_usable: Some(4),
            resolved: vec![Some((4, Q::one()))],
        }],
    };
    let k = shadow.invert(&domain, 5).unwrap();
    assert_eq!(k.len(), 1);
    assert_eq!(k[0].id, [2; 32]);
    assert!(k[0].domain.projection == vec![vec![Q::zero()], vec![Q::zero()], vec![Q::one()]]);
    let mut different = domain.clone();
    different.rows.swap(0, 1);
    assert!(shadow.invert(&different, 5).is_err());
    shadow.history[0].resolved[0] = Some((5, Q::one()));
    assert!(shadow.invert(&domain, 5).is_err());
    shadow.history[0].resolved[0] = Some((4, Q::one()));
    shadow.history[0].first_usable = None;
    assert!(shadow.invert(&domain, 5).is_err());
    shadow.history[0].first_usable = Some(4);
    for (first, second) in [("11", "1"), ("10", "10")] {
        let old = &mut shadow.history[0].issue;
        let hs = &mut old.manifest.calibration.as_mut().unwrap().hypotheses;
        hs[0].e[2] = first.into();
        hs[1] = h(2, ["9/10", "0", "1/10"], second);
        seal(old);
        shadow
            .current
            .manifest
            .calibration
            .as_mut()
            .unwrap()
            .previous = Some(old.manifest_sha256);
        seal(&mut shadow.current);
        assert!(shadow.invert(&domain, 5).is_err());
    }
    shadow.history.clear();
    assert!(shadow.invert(&domain, 5).is_err());
}

#[test]
fn native_rows_are_equivariant_on_the_recorded_pmus_range_ladder() {
    use latent::JointDomain;
    let events = decode(
        0,
        venue_frame(
            "polymarket-us",
            "catalog/rest_events_price_range.json",
            "rest/events",
        ),
    );
    let mut view = view::View::new();
    let stamp = view::Stamp {
        wall_ns: 1_796_807_414_483_763_000,
        monotonic_ns: 1,
    };
    for event in &events {
        view.apply(0, stamp, event);
    }
    let claims: Vec<_> = view.listings().into_iter().map(|l| l.agreement).collect();
    assert_eq!(claims.len(), 28);
    let mut state = LatentState::new();
    let model = Latent::new(26);
    model.step(&mut state, &view, stamp, None, &events).unwrap();
    // Nominal single-winner rows plus adversarial interior grades. This is a
    // supplied support control, not an assertion about venue void treatment.
    let mut outcomes = Vec::new();
    for i in 0..claims.len() {
        for q in ["1", "71/1000", "57/100"] {
            let mut row = vec![Q::zero(); claims.len()];
            row[i] = intake::forecast::number(q).unwrap();
            outcomes.push(row);
        }
    }
    let mut domain = JointDomain { claims, outcomes };
    let unary = model
        .payout(
            &state,
            &view,
            &Payout {
                listing: domain.claims[0].clone(),
                whole: PosQ::one(),
                branch: None,
            },
        )
        .unwrap();
    let one = model
        .joint(
            &state,
            &view,
            JointDomain {
                claims: vec![domain.claims[0].clone()],
                outcomes: vec![vec![Q::zero()], vec![Q::one()]],
            },
        )
        .unwrap();
    assert!(one.probabilities == unary.answer.probabilities());
    let law = model.joint(&state, &view, domain.clone()).unwrap();
    assert_eq!(law.probabilities.len(), 84);
    assert!(law.probabilities.iter().fold(Q::zero(), |s, p| s.add(p)) == Q::one());
    assert!(
        law.marginal(
            &domain.claims[0],
            &intake::forecast::number("71/1000").unwrap()
        ) == Some(law.probabilities[1].clone())
    );
    assert!(law.probabilities[0] != law.probabilities[1]);
    domain.claims.reverse();
    for row in &mut domain.outcomes {
        row.reverse();
    }
    domain.outcomes.reverse();
    let perm = model.joint(&state, &view, domain.clone()).unwrap();
    assert!(perm.probabilities.iter().rev().eq(law.probabilities.iter()));
    domain.outcomes[0].pop();
    assert!(model.joint(&state, &view, domain).is_err());
}

#[test]
fn the_same_payout_can_report_different_underlying_values() {
    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(include_bytes!("btc_pair.json")).unwrap();
    let mut frame = frame("catalog/rest_market_binary_strike.json", "rest/markets");
    let Record::Frame { payload, .. } = &mut frame else {
        panic!("market frame")
    };
    *payload = rows[1]["body"].as_str().unwrap().as_bytes().to_vec();
    let mut events = decode(0, frame);
    let index = events
        .iter()
        .position(|e| matches!(e, Event::Determination { .. }))
        .unwrap();
    let Event::Determination {
        listing,
        stated_underlying: Some(report),
        ..
    } = &events[index]
    else {
        panic!("expected a published observation")
    };
    assert_eq!(report.text, "47400.24");
    let subject = latent::Subject::Agreement(listing.clone());
    let model = Latent::new(43);
    let read = |events: &[Event]| {
        let mut view = view::View::new();
        let stamp = view::Stamp {
            wall_ns: 1,
            monotonic_ns: 1,
        };
        for event in events {
            view.apply(0, stamp, event);
        }
        let mut state = LatentState::new();
        model.step(&mut state, &view, stamp, None, events).unwrap();
        state.subject(&subject).unwrap().state().to_vec()
    };
    let observed = read(&events);
    let Event::Determination {
        stated_underlying, ..
    } = &mut events[index]
    else {
        unreachable!()
    };
    let other: serde_json::Value = serde_json::from_str(rows[3]["body"].as_str().unwrap()).unwrap();
    let text = other["market"]["expiration_value"].as_str().unwrap();
    let report = stated_underlying.as_mut().unwrap();
    report.text = text.to_owned();
    report.value = Some(intake::forecast::number(text).unwrap());
    assert_ne!(read(&events), observed);
    let Event::Determination {
        stated_underlying, ..
    } = &mut events[index]
    else {
        unreachable!()
    };
    *stated_underlying = None;
    assert_ne!(read(&events), observed);
}

#[test]
fn a_recorded_market_replaces_the_active_head_only_after_its_fix() {
    use desk::{settlement::Prospective, Desk};
    use exact::name::Scoped;
    use tape::retention::StorageClass;
    use tape::store::{TapeConfig, TapeWriter};

    // Real pre-close listing captured at 2026-12-07 22:29:27.963094 UTC, then the body of
    // GET /trade-api/v2/markets/KXBTC15M-26DEC071730-30 received at 1797032090630794701 ns.
    // SHA-256 440517bb8ce3713084f4b944357d790fb83282ec8670a65777d903610a526a5c.
    // This is a replay control, not credit for a live prediction. The monotonic origin is local.
    let first = 1_796_682_567_963_094_000;
    let second = 1_797_032_090_630_794_701;
    let active = frame("catalog/rest_market_binary_strike.json", "rest/markets");
    let mut settled = active.clone();
    let Record::Frame { payload, .. } = &mut settled else {
        panic!("market frame")
    };
    *payload = include_bytes!("settled_btc15m.json").to_vec();
    let dir = std::env::temp_dir().join(format!(
        "zstar-fit-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open scratch tape");
    intake::fixture::declare(&writer, &["kalshi"]);
    writer
        .append_batch_stamped(vec![
            (
                Stamp {
                    wall_ns: first,
                    monotonic_ns: 0,
                },
                active,
                StorageClass::Permanent,
            ),
            (
                Stamp {
                    wall_ns: second,
                    monotonic_ns: second - first,
                },
                settled,
                StorageClass::Permanent,
            ),
        ])
        .expect("record both receipts");
    writer.close("control").expect("seal");
    let model = Latent::new(43);
    let original = *model.digest();
    let mut desk = Prospective::new(Desk::open(&dir, model).expect("desk"));
    let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXBTC15M-26DEC071730-30"));
    desk.step_one().expect("declaration");
    desk.step_one().expect("first receipt");
    desk.issue_payout(listing.clone(), PosQ::one())
        .expect("open at issue");
    assert!(desk.fit(0.01).expect("no settlement").is_none());
    desk.step_one().expect("second receipt");
    assert!(desk.issued()[0].resolution.as_ref().expect("fix").amount == Q::one());
    assert!(desk.issue_payout(listing, PosQ::one()).is_err());
    assert!(desk.fit(f64::NAN).is_err());
    assert!(!desk.issued()[0].consumed);
    assert_eq!(desk.desk().latent().expect("unchanged").digest(), &original);
    let result = desk.fit(0.01).expect("train").expect("one update");
    let installed = desk.desk().latent().expect("installed");
    assert_ne!(installed.digest(), &original);
    assert_eq!(installed.digest(), result.fit.model.digest());
    assert!(installed.fitted_through() == Some(&result.through));
    assert_eq!(desk.issued()[0].forecast.reading.evidence.weights, original);
    assert!(desk.fit(0.01).expect("idempotent").is_none());
    std::fs::remove_dir_all(dir).expect("remove scratch tape");
}

#[test]
fn a_late_resolution_can_teach_a_new_head_but_not_a_different_encoder() {
    let model = Latent::new(43);
    let mut view = view::View::new();
    let mut state = LatentState::new();
    let stamp = view::Stamp {
        wall_ns: 100,
        monotonic_ns: 100,
    };
    let public = decode(0, frame("trade_print.json", "ws/v2"));
    for event in &public {
        view.apply(0, stamp, event);
    }
    model
        .step(&mut state, &view, stamp, None, &public)
        .expect("public step");
    // Use the two actual outcomes to test delayed-label ordering, not trading performance.
    // Neither settlement has entered the view at the point we capture the two inputs.
    let settlements = decode(
        1,
        frame(
            "account/rest_portfolio_settlements.json",
            "rest/settlements",
        ),
    );
    let observations: Vec<_> = settlements
        .iter()
        .filter_map(|event| {
            let Event::Determination {
                listing,
                value,
                basis,
                ..
            } = event
            else {
                return None;
            };
            let question = Payout {
                listing: listing.clone(),
                whole: PosQ::one(),
                branch: None,
            };
            let issued = model
                .issue_payout(&state, &view, &question)
                .expect("issued");
            Some((issued, value, *basis))
        })
        .collect();
    assert_eq!(observations.len(), 2);
    let lessons: Vec<_> = observations
        .iter()
        .map(|(issued, amount, basis)| PayoutLesson {
            issued,
            amount,
            basis: *basis,
        })
        .collect();
    let first = model
        .fit_payouts(&lessons[1..], &Mag::from_u64(3), 0.01)
        .expect("first label");
    assert_ne!(model.digest(), first.model.digest());
    assert!(first
        .model
        .fit_payouts(&lessons[..1], &Mag::from_u64(2), 0.01)
        .is_err());
    assert!(Latent::new(44)
        .fit_payouts(&lessons[..1], &Mag::from_u64(4), 0.01)
        .is_err());
    let second = first
        .model
        .fit_payouts(&lessons[..1], &Mag::from_u64(4), 0.01)
        .expect("late label");
    assert_ne!(first.model.digest(), second.model.digest());
    assert!(second.model.fitted_through() == Some(&Mag::from_u64(4)));
    assert_eq!(observations[0].0.reading.evidence.weights, *model.digest());
}
