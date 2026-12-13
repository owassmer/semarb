//! Simultaneous BTC and ETH declarations, recorded prices and final grades.
//! Submission clock, sequenced top levels, family and basket are controls.
use super::*;
use crate::settlement::journal::{recorded_observation, Issuer, Journal};
use serde_json::{json, Value};
use tape::{
    clock::Stamp,
    record::{Direction, Record},
    retention::StorageClass,
    store::{TapeConfig, TapeWriter},
};

fn original(body: &str) -> Vec<Value> {
    let entries: Vec<Value> = serde_json::from_str(body).unwrap();
    for row in &entries {
        let bytes = row["body"].as_str().unwrap().as_bytes();
        assert_eq!(
            tape::blob::digest_hex(&sha256_bytes(bytes)),
            row["receipt"]["sha256"]
        );
    }
    entries
}

#[test]
fn native_joint_issue_binds_every_book_and_replays_the_original_law() -> Result<(), String> {
    let btc = original(include_str!("../../bin/zstar/btc_pair.json"));
    let eth = original(include_str!("../../bin/zstar/eth_leg.json"));
    let stamp = |row: &Value| row["receipt"]["recorded"].as_u64().unwrap();
    let dir = std::env::temp_dir().join(format!(
        "native-joint-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
    let append = |wall_ns, record| {
        let seq = writer.next_seq().0;
        assert_eq!(
            writer
                .append_batch_stamped(vec![(
                    Stamp {
                        wall_ns,
                        monotonic_ns: wall_ns
                    },
                    record,
                    StorageClass::Permanent
                )])
                .unwrap(),
            1
        );
        seq
    };
    let frame = |channel: &str, payload| Record::Frame {
        stream_id: 1,
        origin: "kalshi".into(),
        channel: channel.into(),
        account: String::new(),
        direction: Direction::In,
        kind: 200,
        payload,
    };
    let mut ids = Vec::new();
    let mut books = Vec::new();
    for row in [&btc[0], &eth[0]] {
        let bytes = row["body"].as_str().unwrap().as_bytes();
        let parsed: Value = serde_json::from_slice(bytes).unwrap();
        let m = &parsed["markets"][0];
        let seq = append(stamp(row), frame("rest/markets", bytes.to_vec()));
        ids.push((seq, m["ticker"].as_str().unwrap().to_string()));
        let body = json!({"type":"orderbook_snapshot","sid":1,"seq":ids.len(),"sending_ts_ms":stamp(row)/1_000_000,"msg":{"market_ticker":m["ticker"],"yes_dollars_fp":[[m["yes_bid_dollars"],m["yes_bid_size_fp"]]],"no_dollars_fp":[[m["no_bid_dollars"],m["yes_ask_size_fp"]]]}});
        books.push(append(
            stamp(row),
            frame("ws/v2", serde_json::to_vec(&body).unwrap()),
        ));
    }
    let mut issuer = Issuer::open(&dir, latent::Latent::new(43), None)?;
    let cut = issuer.advance()?;
    let desk = issuer.desk();
    let factors = ids
        .iter()
        .map(|(seq, ticker)| {
            let name = Agreement::of(Scoped::of(b"kalshi market", ticker.as_bytes()));
            let listing = desk.view().listing(&name).unwrap();
            let authority = listing
                .params
                .iter()
                .filter_map(|p| {
                    if let ParamValue::Inline { source, text } = &p.value {
                        Some(SourceVersion {
                            registry: source.id().registry().to_vec(),
                            code: source.id().code().to_vec(),
                            seq: *seq,
                            sha256: sha256_bytes(text.bytes()),
                        })
                    } else {
                        None
                    }
                })
                .collect();
            NativeFactor {
                id: ticker.clone(),
                asset: (b"asset".to_vec(), b"USD".to_vec()),
                claims: vec![scoped_key(name.id())],
                outcomes: vec![vec!["0".into()], vec!["1".into()]],
                authority,
            }
        })
        .collect();
    let domain = NativeDomain {
        factors,
        rows: vec![vec![0, 0], vec![1, 0], vec![0, 1], vec![1, 1]],
    };
    let at = stamp(&eth[0]);
    let scenarios = |fills: Value| {
        (0..4).map(|j|json!({"settlement_row":j,"elapsed_ns":900000000000_u64,"successor":"open","released":false,"weight":"1","fills":fills})).collect::<Vec<_>>()
    };
    let plan = json!({"schema":2,"risk":"1/20","roles":[{"id":"pair","windows":[{"from_ns":at,"before_ns":at+1000000000,"domain":domain,
        "hypotheses":[{"id":vec![1u8;32],"e":["1","1","1","1"],"floor":"1/2","vertices":[["1/4","1/4","1/4","1/4"],["1/2","0","0","1/2"]]}]}],
        "responses":{"estimator_sha256":vec![3u8;32],"horizon_ns":900000000000_u64,"baskets":[{"tag":"hold","legs":[],"outcomes":scenarios(json!([]))},
        {"tag":"joint","legs":[{"origin":"kalshi","claim":0,"quantity":"3","buy":true,"condition":"limit_ioc","limit":"ask"},{"origin":"kalshi","claim":1,"quantity":"1","buy":true,"condition":"limit_gtc","limit":"bid"}],"outcomes":scenarios(json!([[],[]]))}]}}]});
    let compile = |v: &Value| {
        let raw = serde_json::to_vec(v).unwrap();
        let reference = (
            desk.blob_store().put(&raw).unwrap(),
            u64::try_from(raw.len()).unwrap(),
        );
        let program = Program::parse(&raw)?;
        program.derive(desk, reference, "pair", ids[0].1.as_bytes(), None)
    };
    let mut foreign = plan.clone();
    foreign["roles"][0]["windows"][0]["domain"]["factors"][1]["authority"][0]["sha256"] =
        json!(vec![0u8; 32]);
    assert!(compile(&foreign).is_err());
    let mut missing = plan.clone();
    missing["roles"][0]["responses"]["baskets"][1]["legs"]
        .as_array_mut()
        .unwrap()
        .pop();
    assert!(compile(&missing).is_err());
    let mut late = plan.clone();
    late["roles"][0]["windows"][0]["from_ns"] = json!(at + 1);
    assert!(compile(&late).is_err());
    let f = compile(&plan)?;
    assert_eq!(f.evidence, books);
    let m = recorded_observation(desk, f)?;
    assert_eq!(m.cut, cut);
    assert_eq!(m.domain, domain);
    assert_eq!(m.probabilities.len(), 4);
    assert!(books.iter().all(|s| m.evidence_seqs.contains(s)));
    let bytes = serde_json::to_vec(&m).unwrap();
    let loc = (
        writer.blob_store().put(&bytes).unwrap(),
        u64::try_from(bytes.len()).unwrap(),
    );
    append(at + 1, m.record(loc));
    let mut live = Journal::audit(&dir, None)?;
    live.catch_up()?;
    assert_eq!(live.binding(0)?.manifest, m);
    assert!(live.entries()[0].grades().is_none());
    let mut finals = [&btc[1], &eth[1]];
    finals.sort_by_key(|row| stamp(row));
    for (i, row) in finals.into_iter().enumerate() {
        let seq = append(
            stamp(row),
            frame(
                "rest/markets",
                row["body"].as_str().unwrap().as_bytes().to_vec(),
            ),
        );
        live.catch_up()?;
        let entry = &live.entries()[0];
        // ETH (second factor) arrives first; no partially labeled lesson.
        assert!(entry.resolved[1 - i]
            .as_ref()
            .is_some_and(|(s, q)| *s == seq && *q == Q::one()));
        assert_eq!(entry.grades().is_some(), i == 1);
    }
    let mut cold = Journal::audit(&dir, None)?;
    cold.catch_up()?;
    assert_eq!(cold.binding(0)?.manifest, m);
    let grade = cold.entries()[0]
        .grades()
        .ok_or("unresolved joint outcome")?;
    assert_eq!(grade.len(), 2);
    assert!(domain.payouts()?.contains(&grade));
    assert!(live.entries()[0].grades().as_ref() == Some(&grade));
    let w = cold.assessment(0)?;
    let registered = Program::parse(&serde_json::to_vec(&plan).unwrap())?;
    registered.check_population(&w)?;
    assert_eq!(w.invert(&domain, cut)?.len(), 1);
    // A fresh public family with no past grade is not an executable law.
    assert!(
        matches!(cold.at_economic_cut(cold.tape_identity(),cut,cut,&domain),Err(reason) if reason=="no prior resolved calibration evidence")
    );
    let mut learner = Journal::open(&dir, latent::Latent::new(43), None)?;
    assert_eq!(learner.train_through_tail(0.001)?, 1);
    assert_eq!(learner.learn(0.001)?, 0);
    assert_ne!(learner.desk().latent().unwrap().digest(), &m.weights_sha256);
    assert_eq!(learner.binding(0)?.manifest, m);
    writer.close("test").unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    Ok(())
}
