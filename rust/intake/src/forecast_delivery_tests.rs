use super::*;
use crate::Fold;
use tape::{blob::sha256_bytes, clock::Stamp, record::Direction};

const WALL: u64 = 1_796_961_337_917_580_000;

fn append(fold: &mut Fold, origin: String, channel: String, payload: Vec<u8>, kind: u16) {
    let seq = fold.view().cut_u64();
    let receipt = fold.take(&Envelope {
        seq: Seq(seq),
        stamp: Stamp {
            wall_ns: WALL + seq,
            monotonic_ns: seq,
        },
        record: Record::Frame {
            origin,
            channel,
            payload,
            stream_id: 1,
            kind,
            direction: Direction::In,
            account: String::new(),
        },
    });
    if let Some(error) = receipt.decode_error {
        panic!("{error}");
    }
}

fn recorded() -> (Fold, Manifest) {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    let mut fold = Fold::declared().expect("checked-in declarations");
    for f in crate::provenance::load_scoped_bundle(&root.join("sources"), |name| name == "coinbase")
        .unwrap()
        .frames
    {
        append(&mut fold, f.origin, f.channel, f.payload, 200);
    }
    let data =
        std::fs::read(root.join("evidence/fixtures/coinbase/rest_product_spot.json")).unwrap();
    let frame: serde_json::Value = serde_json::from_slice(&data).unwrap();
    append(
        &mut fold,
        "coinbase".into(),
        "rest/product".into(),
        serde_json::to_vec(&frame["payload"]).unwrap(),
        200,
    );
    // Inside levels of the BTC-USD snapshot at physical receipt 211152
    // of ceibo-before-stop.YSXKWAxh/prefix, advanced trade sequence 24.
    let snapshot =
        include_bytes!("../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json");
    append(
        &mut fold,
        "coinbase".into(),
        "ws/advanced".into(),
        snapshot.to_vec(),
        1,
    );
    let view = fold.view();
    let listing = view
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap();
    let book = fold.market().book("coinbase", &listing.agreement).unwrap();
    let d = delivery(view, &listing)
        .unwrap()
        .unwrap()
        .public(&scoped_key(listing.agreement.id()));
    let mut evidence = d.records.clone();
    evidence.push(book.cut);
    let order = PublicOrder {
        claim: 0,
        origin: d.origin.clone(),
        buy: true,
        quantity: "0.0001".into(),
        limit: "46517.37".into(),
        book_seq: book.cut,
    };
    let menu = PublicMenu {
        deliveries: vec![d.clone()],
        residual_grade: None,
        orders: vec![order],
        alternatives: vec![vec![0]],
        refusals: vec![],
    };
    let encoded = serde_json::to_vec(&menu).unwrap();
    let deadline = WALL + 1_000_000_000;
    let model = br#"{"rows":[[]],"probabilities":["1"]}"#;
    let m = Manifest {
        kind: "forecast".into(),
        schema: 1,
        cut: view.cut_u64(),
        model_training_cut: 0,
        weights_sha256: sha256_bytes(model),
        model_sha256: sha256_bytes(model),
        model_bytes: model.len().try_into().unwrap(),
        domain: NativeDomain {
            factors: vec![],
            rows: vec![vec![]],
        },
        calibration: Some(TestFamily {
            protocol: sha256_bytes(&encoded),
            risk: "1/20".into(),
            previous: None,
            hypotheses: vec![],
        }),
        close_wall_ns: deadline,
        probabilities: vec!["1".into()],
        evidence_seqs: evidence,
        sources: d.sources,
        reading: None,
        market: None,
        observation: Some(Observation {
            plan_sha256: sha256_bytes(&encoded),
            plan_bytes: encoded.len().try_into().unwrap(),
            role: "acquire".into(),
            before_ns: deadline,
            menu: Some(menu),
        }),
    };
    (fold, m)
}

#[test]
fn standalone_exchange_has_a_unit_law_and_a_real_action_deadline() {
    let (fold, m) = recorded();
    let wall = WALL + m.cut;
    let receipt = |candidate: &Manifest| candidate.at_receipt(fold.folded(), Seq(m.cut), wall);
    assert!(m.domain.payouts().unwrap() == vec![Vec::<Q>::new()]);
    assert!(receipt(&m).expect("exchange before deadline") == vec![Q::one()]);
    assert!(m
        .at_receipt(fold.folded(), Seq(m.cut), m.close_wall_ns)
        .is_err());
    for rows in [vec![], vec![vec![], vec![]], vec![vec![0]]] {
        let mut bad = m.clone();
        bad.domain.rows = rows;
        assert!(receipt(&bad).is_err());
    }
    let mut bad = m.clone();
    bad.probabilities[0] = "1/2".into();
    assert!(receipt(&bad).is_err());
    let mut bad = m.clone();
    bad.close_wall_ns += 1;
    assert!(receipt(&bad).is_err());
    let mut bad = m.clone();
    bad.observation = None;
    assert!(receipt(&bad).is_err());
    let changes: [fn(&mut PublicMenu); 10] = [
        |menu| menu.deliveries.clear(),
        |menu| menu.orders.clear(),
        |menu| menu.deliveries[0].sources[0].sha256[0] ^= 1,
        |menu| menu.deliveries[0].base.1.push(0),
        |menu| menu.deliveries[0].units = "2".into(),
        |menu| menu.orders[0].quantity = "0.000000001".into(),
        |menu| menu.orders[0].quantity = "0.00000001".into(),
        |menu| menu.orders[0].quantity = "3400.00000001".into(),
        |menu| menu.orders[0].book_seq = u64::MAX,
        |menu| menu.deliveries[0].term_id.push('!'),
    ];
    for change in changes {
        let mut bad = m.clone();
        change(bad.observation.as_mut().unwrap().menu.as_mut().unwrap());
        assert!(receipt(&bad).is_err());
    }
}

#[test]
fn ticket_uses_the_physical_book_at_the_exclusive_pricing_cut() {
    let (mut fold, mut m) = recorded();
    let order = |m: &mut Manifest, seq| {
        m.observation
            .as_mut()
            .unwrap()
            .menu
            .as_mut()
            .unwrap()
            .orders[0]
            .book_seq = seq;
    };
    let snapshot = m.cut - 1;
    let mut bad = m.clone();
    order(&mut bad, m.evidence_seqs[0]);
    assert!(bad.validate(Seq(m.cut), WALL + m.cut).is_ok());
    assert!(bad
        .at_receipt(fold.folded(), Seq(m.cut), WALL + m.cut)
        .is_err());

    // First level of each successive update in physical receipts 211153..=211155.
    for update in [
        r#"{"channel":"l2_data","timestamp":"2026-12-11T03:55:27.86614389Z","sequence_num":25,"events":[{"type":"update","product_id":"BTC-EUR","updates":[{"side":"bid","event_time":"2026-12-11T03:55:27.823081Z","price_level":"43204.39","new_quantity":"0"}]}]}"#,
        r#"{"channel":"l2_data","timestamp":"2026-12-11T03:55:27.866259265Z","sequence_num":26,"events":[{"type":"update","product_id":"ZEC-USD","updates":[{"side":"bid","event_time":"2026-12-11T03:55:27.816661Z","price_level":"739.36","new_quantity":"0.88645807"}]}]}"#,
        r#"{"channel":"l2_data","timestamp":"2026-12-11T03:55:27.86785695Z","sequence_num":27,"events":[{"type":"update","product_id":"BTC-USD","updates":[{"side":"bid","event_time":"2026-12-11T03:55:27.823042Z","price_level":"46515.32","new_quantity":"0"}]}]}"#,
    ] {
        append(
            &mut fold,
            "coinbase".into(),
            "ws/advanced".into(),
            update.as_bytes().to_vec(),
            1,
        );
    }
    let cut = fold.view().cut_u64();
    let receipt = |candidate: &Manifest| candidate.at_receipt(fold.folded(), Seq(cut), WALL + cut);
    receipt(&m).expect("a later delta does not reprice the original ticket");
    m.cut = cut;
    m.evidence_seqs.push(cut - 1);
    assert!(m.validate(Seq(cut), WALL + cut).is_ok());
    assert!(receipt(&m).is_err(), "superseded snapshot is still cited");
    order(&mut m, cut - 1);
    receipt(&m).expect("updated book with its snapshot");
    m.evidence_seqs.retain(|seq| *seq != snapshot);
    assert!(
        receipt(&m).is_err(),
        "a delta alone cannot establish the book"
    );
}
