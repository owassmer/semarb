//! Downstream controls use original public BTC declarations and determinations.
//! The intervening diagnostic bets are deliberately constructed; they are not
//! represented as live calibration success or as a funded trading history.

use std::path::PathBuf;

use desk::decide::{decide_view, DecideConfig, ShadowAssessment};
use desk::settlement::journal::{archive_model, Journal};
use exact::instant::UtcInstant;
use exact::num::Mag;
use intake::forecast::{Hypothesis, NativeDomain, NativeFactor, SourceVersion, TestFamily};
use latent::Latent;
use reading::corpus::Corpus;
use tape::blob::{digest_hex, sha256_bytes};
use tape::clock::Stamp;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeWriter};

struct RecordedIssues {
    dir: PathBuf,
    journal: Journal,
}

impl Drop for RecordedIssues {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn recorded_issues() -> RecordedIssues {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT_DIR: AtomicU64 = AtomicU64::new(0);
    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(include_bytes!("../src/bin/zstar/btc_pair.json")).unwrap();
    let dir = std::env::temp_dir().join(format!(
        "assessed-decisions-{}-{}-{}",
        std::process::id(),
        NEXT_DIR.fetch_add(1, Ordering::Relaxed),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
    intake::fixture::declare(&writer, &["kalshi"]);
    let append = |wall_ns, record| {
        writer
            .append_batch_stamped(vec![(
                Stamp {
                    wall_ns,
                    monotonic_ns: wall_ns,
                },
                record,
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
        (
            rows[index]["receipt"]["recorded"].as_u64().unwrap(),
            Record::Frame {
                stream_id: 1,
                origin: "kalshi".into(),
                channel: "rest/markets".into(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: bytes.to_vec(),
            },
        )
    };
    let mut previous = None;
    for (index, source_seq) in [(0, 1), (2, 4)] {
        let (wall, frame) = raw(index);
        append(wall, frame);
        let mut issuer = Journal::open(&dir, Latent::new(33), None).unwrap();
        issuer.catch_up().unwrap();
        let view = issuer.desk().view();
        let listing = view
            .listings()
            .into_iter()
            .find(|listing| listing.records.contains(&Mag::from_u64(source_seq)))
            .unwrap();
        let authority = listing
            .params
            .iter()
            .filter_map(|param| {
                if let exact::schema::ParamValue::Inline { source, text } = &param.value {
                    Some(SourceVersion {
                        registry: source.id().registry().to_vec(),
                        code: source.id().code().to_vec(),
                        sha256: sha256_bytes(text.bytes()),
                        seq: source_seq,
                    })
                } else {
                    None
                }
            })
            .collect();
        let proposal = NativeDomain {
            factors: vec![NativeFactor {
                grading: None,
                id: "btc-payout".into(),
                asset: (b"asset".to_vec(), b"USD".to_vec()),
                claims: vec![view::scoped_key(listing.agreement.id())],
                outcomes: vec![vec!["0".into()], vec!["1".into()]],
                authority,
            }],
            rows: vec![vec![0], vec![1]],
        };
        let domain =
            desk::economic::shadow::native_domain(view, &Corpus::from_view(view), &proposal)
                .unwrap();
        let mut family = TestFamily {
            protocol: [7; 32],
            risk: "1/10".into(),
            previous,
            hypotheses: vec![Hypothesis {
                id: [1; 32],
                vertices: vec![vec!["1/2".into(), "1/2".into()]],
                e: vec!["1/2".into(), "3/2".into()],
                floor: "0".into(),
            }],
        };
        // Reissue on the second claim before it settles. The last issue sees
        // the full stake on its predecessor in escrow, not the later grade.
        let issues = if index == 0 { 1 } else { 2 };
        for offset in 1..=issues {
            issuer.catch_up().unwrap();
            let manifest = archive_model(
                issuer.desk(),
                domain.clone(),
                Some(family.clone()),
                None,
                None,
            )
            .unwrap();
            let bytes = serde_json::to_vec(&manifest).unwrap();
            let digest = writer.blob_store().put(&bytes).unwrap();
            family.previous = Some(digest);
            let reference = (digest, u64::try_from(bytes.len()).unwrap());
            append(wall + offset, manifest.record(reference));
            if offset == 2 {
                // A retransmission is a receipt, not another independent calibration stake.
                append(wall + offset + 1, manifest.record(reference));
            }
        }
        previous = family.previous;
        let (settled_at, determination) = raw(index + 1);
        append(settled_at, determination);
    }
    writer.close("recorded-assessment-control").unwrap();
    let mut journal = Journal::audit(&dir, None).unwrap();
    journal.catch_up().unwrap();
    RecordedIssues { dir, journal }
}

#[test]
fn live_issue_audit_does_not_reopen_market_segments() {
    let fixture=recorded_issues();
    let tape=&fixture.dir;
    let mut cold=desk::execution::ExecutionJournal::open(tape,None,None).unwrap();
    cold.catch_up().unwrap();
    let (expected,comparisons)=cold.select().unwrap();
    assert!(expected.is_none());
    let verdict = comparisons.last().expect("even a closed forecast has an audit");
    assert_eq!(verdict["refused"], "no current forecast window");
    assert_eq!(verdict["audited_issues"], 3);
    assert_eq!(verdict["last_audited_issue"], 6);
    assert_eq!(verdict["duplicate_receipts"], 1);
    let writer=TapeWriter::open_live(tape,TapeConfig::unbounded()).unwrap();
    let mut hot=desk::execution::ExecutionJournal::live(tape,None,None).unwrap();
    // Leave the signed model blobs in place but move every market and ledger
    // segment away. A fresh replay now has no evidence from which to select.
    let parked=tape.join("parked");
    std::fs::create_dir(&parked).unwrap();
    for file in std::fs::read_dir(tape).unwrap() {
        let file=file.unwrap();
        if file.path().extension()==Some(std::ffi::OsStr::new("zst")) {
            std::fs::rename(file.path(),parked.join(file.file_name())).unwrap();
        }
    }
    assert!(Journal::audit(tape,None).is_err());
    let (choice,hot_comparisons)=hot.select().unwrap();
    assert!(choice.is_none());
    assert_eq!(hot_comparisons,comparisons);
    for file in std::fs::read_dir(&parked).unwrap(){let file=file.unwrap();std::fs::rename(file.path(),tape.join(file.file_name())).unwrap();}
    writer.close("verified").unwrap();
}

fn assessment(fixture: &RecordedIssues) -> ShadowAssessment {
    let issue = &fixture.journal.entries()[1].issue;
    ShadowAssessment::from_journal(
        &fixture.journal,
        fixture.journal.tape_identity(),
        issue.manifest.cut,
        issue.seq,
        &issue.manifest.domain,
        None,
    )
    .unwrap()
}

#[test]
fn recorded_assessment_keeps_exact_decision_and_paired_output_separate() {
    let fixture = recorded_issues();
    let assessment = assessment(&fixture);
    assert_eq!(assessment.view().cut_u64(), 5);
    assert_eq!(assessment.issue().seq, 5);
    assert_eq!(assessment.survivors().len(), 1);
    assert!(assessment.survivors()[0].wealth == intake::forecast::number("3/2").unwrap());
    let claim = assessment.issue().manifest.domain.claims().next().unwrap();
    assert!(assessment.view().payout_fix(&claim).is_none());
    assert!(fixture.journal.desk().view().payout_fix(&claim).is_some());

    let corpus = Corpus::from_view(assessment.view());
    let baseline = decide_view(assessment.view(), &corpus, None, &DecideConfig::default());
    let assessed = decide_view(
        assessment.view(),
        &corpus,
        Some(&assessment),
        &DecideConfig::default(),
    );
    let exact = desk::persistence::canonical_payload(baseline.economic.as_ref().unwrap()).unwrap();
    assert!(baseline.shadow.is_none());
    assert_eq!(
        exact,
        desk::persistence::canonical_payload(assessed.economic.as_ref().unwrap()).unwrap()
    );
    let shadow = assessed
        .shadow
        .as_ref()
        .unwrap()
        .as_ref()
        .expect("an authenticated native law reaches the economic decision");
    assert!(!shadow.admitted);
    assert!(shadow.selected.is_empty());
    assert_eq!(
        shadow.failure.as_deref(),
        Some("native cash pools require keeper attestations")
    );
    assert_eq!(
        shadow.input_identity["assessment"]["manifest_sha256"],
        serde_json::json!(assessment.issue().manifest_sha256)
    );
    assert_eq!(
        shadow.input_identity["assessment"]["survivors"][0]["id"],
        serde_json::json!(assessment.survivors()[0].id)
    );
    let mut bytes = Vec::new();
    desk::persistence::write_assessed_payload(&assessment, &assessed, &mut bytes).unwrap();
    let paired: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(paired["exact"], exact);
    assert_eq!(paired["assessment"]["evidence_cut"], 5);
    assert_eq!(paired["assessment"]["issue_seq"], 5);
    assert_eq!(
        paired["assessment"]["issued_law_sha256"],
        serde_json::json!(assessment.issue().manifest_sha256)
    );
    assert_eq!(
        paired["shadow"]["decision"],
        desk::persistence::canonical_payload(shadow).unwrap()
    );
    let prepared =
        desk::persistence::prepare(assessment.view(), assessed.economic.as_ref().unwrap()).unwrap();
    desk::persistence::compare_record(&prepared.record, assessment.view()).unwrap();
    let Record::EconomicDecision { cut, schema, .. } = prepared.record else {
        panic!("economic record")
    };
    assert!(desk::persistence::compare_record(
        &Record::EconomicDecision {
            cut,
            schema,
            payload: bytes,
        },
        assessment.view(),
    )
    .is_err());
}

#[test]
fn paired_receipt_keeps_pending_evidence_out_of_available_wealth() {
    let fixture = recorded_issues();
    let journal = &fixture.journal;
    let issue = &journal.entries()[2].issue;
    let assessment = ShadowAssessment::from_journal(
        journal,
        journal.tape_identity(),
        issue.manifest.cut,
        issue.seq,
        &issue.manifest.domain,
        None,
    )
    .unwrap();
    assert_eq!(assessment.view().cut_u64(), 6);
    assert!(journal.entries()[1].resolved[0].is_some());
    assert!(journal.assessment(2).unwrap().history[1].resolved[0].is_none());
    let view = assessment.view();
    let corpus = Corpus::from_view(view);
    let baseline = decide_view(view, &corpus, None, &DecideConfig::default());
    let assessed = decide_view(view, &corpus, Some(&assessment), &DecideConfig::default());
    let shadow = assessed.shadow.as_ref().unwrap().as_ref().unwrap();
    let id = [1_u8; 32];
    let expected = serde_json::json!([{
        "id": id,
        "wealth": "0",
        "pending_stake": "3/2",
        "settled_stakes": 1,
    }]);
    assert_eq!(shadow.input_identity["assessment"]["survivors"], expected);
    let mut bytes = Vec::new();
    desk::persistence::write_assessed_payload(&assessment, &assessed, &mut bytes).unwrap();
    let paired: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(paired["assessment"]["survivors"], expected);
    assert_eq!(
        paired["exact"],
        desk::persistence::canonical_payload(baseline.economic.as_ref().unwrap()).unwrap()
    );
}

#[test]
fn shadow_reconstructs_each_physical_issue_before_its_grade_and_detects_tampering() {
    use desk::shadow::{IssuedComparisons, ShadowReplay};
    use std::fs;
    let fixture = recorded_issues();
    let dir = fixture.dir.join("comparisons");
    let file = |seq: u64| {
        dir.join(format!(
            "{}-{seq}.json",
            digest_hex(&fixture.journal.tape_identity())
        ))
    };
    let mut history = ShadowReplay::open(&fixture.dir, None, None).unwrap();
    let mut writer = IssuedComparisons::default();
    history.advance_to(6).unwrap();
    let first = history.evaluate().unwrap();
    let missing = IssuedComparisons::default().through(&first, &dir, true);
    assert!(missing.is_err() && !dir.exists());
    let count = writer.through(&first, &dir, false).unwrap();
    assert_eq!(writer.economic_records(), 5);
    assert_eq!((count.paired, count.refused, count.duplicates), (1, 1, 0));
    let refused: serde_json::Value = serde_json::from_slice(&fs::read(file(2)).unwrap()).unwrap();
    assert_eq!(refused["kind"], "assessment_refused");
    assert_eq!(refused["reason"], "no prior resolved calibration evidence");
    assert!(!file(6).exists());
    let tail = history.poll().unwrap().unwrap();
    let exact = desk::persistence::canonical_payload(tail.decision()).unwrap();
    let count = writer.through(&tail, &dir, false).unwrap();
    assert_eq!(
        writer.economic_records(),
        6,
        "advance by one, not a new prefix"
    );
    for i in 1..=2 {
        let assessment = desk::shadow::assessment_at(&fixture.journal, i).unwrap();
        let decision = decide_view(
            assessment.view(),
            &Corpus::from_view(assessment.view()),
            Some(&assessment),
            &DecideConfig::default(),
        );
        let mut cold = Vec::new();
        desk::persistence::write_assessed_payload(&assessment, &decision, &mut cold).unwrap();
        assert_eq!(cold, fs::read(file(assessment.issue().seq)).unwrap());
    }
    assert_eq!((count.paired, count.refused, count.duplicates), (1, 0, 1));
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 3);
    let verified = std::process::Command::new(env!("CARGO_BIN_EXE_desk"))
        .arg("verify-shadow")
        .arg(&fixture.dir)
        .arg("--shadow-output")
        .arg(&dir)
        .output()
        .unwrap();
    assert!(
        verified.status.success(),
        "{}",
        String::from_utf8_lossy(&verified.stderr)
    );
    assert_eq!(
        String::from_utf8(verified.stdout).unwrap().trim(),
        "paired=2 refused=1 duplicates=1"
    );
    let original = fs::read(file(6)).unwrap();
    let pair: serde_json::Value = serde_json::from_slice(&original).unwrap();
    assert_eq!(pair["assessment"]["evidence_cut"], 6);
    assert_eq!(pair["assessment"]["survivors"][0]["pending_stake"], "3/2");
    assert_eq!(pair["exact"]["cut"], 6);
    assert_eq!(pair["shadow"]["decision"]["cut"], 6);
    assert_ne!(exact["cut"], pair["exact"]["cut"]);
    assert_eq!(
        exact,
        desk::persistence::canonical_payload(tail.decision()).unwrap()
    );
    let mut cold = ShadowReplay::open(&fixture.dir, None, None).unwrap();
    let cold_cut = cold.poll().unwrap().unwrap();
    let report = IssuedComparisons::default()
        .through(&cold_cut, &dir, true)
        .unwrap();
    assert_eq!(
        (report.paired, report.refused, report.duplicates),
        (2, 1, 1)
    );
    assert!(history.poll().unwrap().is_none());
    let mut corrupted = original.clone();
    corrupted.push(b' ');
    fs::write(file(6), &corrupted).unwrap();
    for verify in [false, true] {
        let mut cursor = IssuedComparisons::default();
        assert!(cursor.through(&cold_cut, &dir, verify).is_err());
        assert!(cursor.through(&cold_cut, &dir, verify).is_err());
        assert_eq!(fs::read(file(6)).unwrap(), corrupted);
    }
    fs::write(file(6), original).unwrap();
    assert!(IssuedComparisons::default()
        .through(&cold_cut, &dir, false)
        .is_ok());
}

#[test]
fn equal_issue_ids_do_not_license_a_substituted_physical_prefix() {
    use desk::shadow::{IssuedComparisons, ShadowReplay};
    use std::fs;
    use tape::store::TapeReader;
    let fixture = recorded_issues();
    let dir = &fixture.dir;
    let mut history = ShadowReplay::open(dir, None, None).unwrap();
    let cut = history.poll().unwrap().unwrap();
    // Same first record, all issue manifests, wall times, and settlement amounts.
    // Only a receipt's monotonic clock differs, after origin and before reissue.
    let copy = dir.join("replacement");
    let writer = TapeWriter::open(&copy, TapeConfig::unbounded()).unwrap();
    let mut original = TapeReader::open(dir).unwrap();
    while let Some(mut record) = original.read_next().unwrap() {
        if record.seq.0 == 2 {
            record.stamp.monotonic_ns -= 1;
        }
        writer
            .append_batch_stamped(vec![(record.stamp, record.record, StorageClass::Permanent)])
            .unwrap();
    }
    writer.close("replacement").unwrap();
    drop(writer);
    for (index, path) in tape::store::list_ledger_segments(&copy).unwrap() {
        let (_, old) = tape::store::list_ledger_segments(dir)
            .unwrap()
            .into_iter()
            .find(|(i, _)| *i == index)
            .unwrap();
        fs::rename(path, old).unwrap();
    }
    let mut cursor = IssuedComparisons::default();
    let out = dir.join("must-not-appear");
    let Err(err) = cursor.through(&cut, &out, false) else {
        panic!("changed physical prefix");
    };
    assert_eq!(
        err,
        "journal and exact follower read different physical prefixes"
    );
    assert!(!out.exists());
    assert!(cursor.through(&cut, &out, false).is_err());
}

#[test]
fn foreign_view_and_time_override_do_not_change_the_exact_branch() {
    let fixture = recorded_issues();
    let assessment = assessment(&fixture);
    let mut replay = desk::Desk::open_view_only(&fixture.dir).unwrap();
    for _ in 0..assessment.view().cut_u64() {
        replay.step_one().unwrap().unwrap();
    }
    let corpus = Corpus::from_view(replay.view());
    let foreign = decide_view(
        replay.view(),
        &corpus,
        Some(&assessment),
        &DecideConfig::default(),
    );
    let baseline = decide_view(replay.view(), &corpus, None, &DecideConfig::default());
    assert!(foreign
        .shadow
        .as_ref()
        .unwrap()
        .as_ref()
        .is_err_and(|reason| reason == "shadow requires the assessment's authenticated View"));
    assert_eq!(
        desk::persistence::canonical_payload(foreign.economic.as_ref().unwrap()).unwrap(),
        desk::persistence::canonical_payload(baseline.economic.as_ref().unwrap()).unwrap(),
    );

    let now = assessment.view().current_utc().unwrap();
    let config = DecideConfig {
        evaluation_time: Some(UtcInstant::on(
            now.clock().clone(),
            now.ticks_ns().plus(&Mag::from_u64(1)),
            now.precision().clone(),
        )),
        ..DecideConfig::default()
    };
    let shifted = decide_view(assessment.view(), &corpus, Some(&assessment), &config);
    let shifted_baseline = decide_view(assessment.view(), &corpus, None, &config);
    assert!(shifted
        .shadow
        .as_ref()
        .unwrap()
        .as_ref()
        .is_err_and(|reason| reason == "shadow evaluation time differs from its evidence cut"));
    assert_eq!(
        desk::persistence::canonical_payload(shifted.economic.as_ref().unwrap()).unwrap(),
        desk::persistence::canonical_payload(shifted_baseline.economic.as_ref().unwrap()).unwrap(),
    );
    let mut bytes = Vec::new();
    desk::persistence::write_assessed_payload(&assessment, &shifted, &mut bytes).unwrap();
    let paired: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        paired["shadow"]["error"],
        "shadow evaluation time differs from its evidence cut"
    );
    assert_eq!(
        paired["exact"],
        desk::persistence::canonical_payload(shifted_baseline.economic.as_ref().unwrap()).unwrap()
    );
    let mut wrong_cut = shifted;
    wrong_cut.cut += 1;
    assert!(
        desk::persistence::write_assessed_payload(&assessment, &wrong_cut, &mut Vec::new(),)
            .is_err()
    );
}

#[test]
fn public_domain_preserves_interior_atoms_and_rejects_foreign_coordinates() {
    let fixture = recorded_issues();
    let assessment = assessment(&fixture);
    let view = assessment.view();
    let corpus = Corpus::from_view(view);
    let domain = &assessment.issue().manifest.domain;
    let mut graded = domain.clone();
    graded.factors[0].outcomes.insert(1, vec!["71/1000".into()]);
    graded.rows = vec![vec![0], vec![1], vec![2]];
    let compiled = desk::economic::shadow::native_domain(view, &corpus, &graded).unwrap();
    assert!(compiled.payouts().unwrap()[1][0] == intake::forecast::number("71/1000").unwrap());

    let mut wrong_claim = domain.clone();
    wrong_claim.factors[0].claims[0]
        .1
        .extend_from_slice(b"-foreign");
    let mut wrong_asset = domain.clone();
    wrong_asset.factors[0].asset.1 = b"EUR".to_vec();
    let mut wrong_source = domain.clone();
    wrong_source.factors[0].authority[0].sha256[0] ^= 1;
    let mut outside_payout = domain.clone();
    outside_payout.factors[0].outcomes[1][0] = "2".into();
    for changed in [wrong_claim, wrong_asset, wrong_source, outside_payout] {
        assert!(desk::economic::shadow::native_domain(view, &corpus, &changed).is_err());
    }
    let mut foreign_tape = fixture.journal.tape_identity();
    foreign_tape[0] ^= 1;
    assert!(
        ShadowAssessment::from_journal(&fixture.journal, foreign_tape, 4, 4, domain, None,)
            .is_err()
    );
    assert!(ShadowAssessment::from_journal(
        &fixture.journal,
        fixture.journal.tape_identity(),
        5,
        4,
        domain,
        None,
    )
    .is_err());
}

#[test]
fn amended_inline_authority_requires_the_record_containing_its_new_bytes() {
    let fixture = recorded_issues();
    let assessment = assessment(&fixture);
    let mut view = assessment.view().clone();
    let mut domain = assessment.issue().manifest.domain.clone();
    let listing = view.listing(&domain.claims().next().unwrap()).unwrap();
    let authority = &mut domain.factors[0].authority[0];
    let source = exact::name::Source::of(exact::name::Scoped::of(
        &authority.registry,
        &authority.code,
    ));
    let mut parameter = listing.params.iter().find(|parameter| {
        matches!(&parameter.value, exact::schema::ParamValue::Inline { source: actual, .. } if *actual == source)
    }).unwrap().clone();
    let exact::schema::ParamValue::Inline { text, .. } = &mut parameter.value else {
        panic!("retained public inline source")
    };
    let mut changed = text.bytes().to_vec();
    changed.extend_from_slice(b"\nDiagnostic amendment for receipt binding.");
    *text = exact::text::Text::of(changed);
    authority.sha256 = sha256_bytes(text.bytes());
    let amended_at = view.cut_u64();
    view.apply(
        amended_at,
        view::Stamp {
            wall_ns: 1_796_835_491_000_000_000,
            monotonic_ns: amended_at,
        },
        &view::Event::ListingDeclared {
            listing: listing.agreement,
            constituting_source: listing.constituting_source,
            params: vec![parameter],
            legs: Vec::new(),
        },
    );
    let corpus = Corpus::from_view(&view);
    assert!(
        desk::economic::shadow::native_domain(&view, &corpus, &domain).is_err(),
        "a real new body cannot be backdated to an unrelated older listing receipt"
    );
    domain.factors[0].authority[0].seq = amended_at;
    desk::economic::shadow::native_domain(&view, &corpus, &domain)
        .expect("the actual declaring record binds the amended bytes");
}
