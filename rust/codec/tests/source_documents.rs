use exact::schema::SourceVersion;
use view::{Event, Stamp, View};

#[test]
fn binary_fee_schedule_citations_bind_the_original_pdf_and_prepared_text() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = codec::provenance::load_source_bundle(&dir).expect("retained source bundle");
    let declaration = bundle.declarations.iter().find_map(|event| {
        if let Event::VenueTermDeclared(term) = event {
            (term.id == "kalshi.taker_fee_quadratic").then(|| term.clone())
        } else { None }
    }).expect("actual published fee declaration");
    let mut view = View::new();
    for event in codec::accounting::archived_documents(&dir, &bundle.declarations) {
        view.apply(1, Stamp { wall_ns: 1, monotonic_ns: 1 }, &event);
    }
    assert!(view.retained_governing_source(&declaration).is_none(), "binary PDF bytes are not UTF-8 citation text");
    assert!(view.prepare_source_texts().expect("original PDF extraction") > 0);
    let version = view.retained_governing_source(&declaration).expect("published PDF and exact extracted citation");
    let prepared = view.source_text(&version).expect("bound PDF text");
    assert!(prepared.original() == &version);
    assert_eq!(prepared.extractor(), "pdf-extract/0.12.1");
    assert!(!prepared.pages().is_empty());
    assert_eq!(view.prepare_source_texts().expect("cached source preparation"), 0);
    let mut changed = declaration;
    changed.provenance[0].from = "constructed fee formula absent from the issuer PDF".to_owned();
    assert!(view.retained_governing_source(&changed).is_none());
}

#[test]
fn native_fractional_settlement_retains_the_authoritative_response() {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/rest_settlement_fractional.json"
    )).expect("retained native response fixture");
    let bytes = serde_json::to_vec(&fixture["payload"]).expect("native JSON");
    let events = codec::decode_frame("polymarket-us", "rest/settlement", "", 0, &bytes)
        .expect("authoritative settlement response");
    let fixes: Vec<_> = events.iter().filter_map(|event| {
        if let Event::Determination { value, preliminary, .. } = event {
            Some((value, preliminary))
        } else {
            None
        }
    }).collect();
    assert_eq!(fixes.len(), 1);
    assert!(fixes[0].0 == &codec::num::parse_q_str("control", "settlement", "value", "0.57").expect("decimal"));
    assert!(!fixes[0].1);
    assert!(events.iter().any(|event| matches!(event,
        Event::SourceServed { body: Some(body), .. } if body == &bytes)));

    let mut malformed = fixture["payload"].clone();
    malformed.as_object_mut().unwrap().remove("slug");
    assert!(codec::decode_frame("polymarket-us", "rest/settlement", "", 0,
        &serde_json::to_vec(&malformed).unwrap()).is_err());
    malformed = fixture["payload"].clone();
    malformed["settlement"] = serde_json::Value::Null;
    assert!(codec::decode_frame("polymarket-us", "rest/settlement", "", 0,
        &serde_json::to_vec(&malformed).unwrap()).is_err());
}

#[test]
fn raw_document_frames_restore_exact_governing_bytes() {
    let url = "https://example.test/terms.pdf";
    let bytes = b"%PDF-1.7\n\x00governing source bytes\xff";
    let events = codec::decode_frame("issuer_document", url, "", 0, bytes).expect("document frame");
    let [Event::SourceServed {
        source,
        digest,
        body,
        ..
    }] = events.as_slice()
    else {
        panic!("raw governing bytes must use the canonical source revision event");
    };
    assert_eq!(body.as_deref(), Some(bytes.as_slice()));
    let version = SourceVersion {
        source: source.clone(),
        digest: digest.clone(),
    };
    let mut replay = View::new();
    for event in &events {
        replay.apply(
            1,
            Stamp {
                wall_ns: 1,
                monotonic_ns: 1,
            },
            event,
        );
    }
    assert_eq!(
        replay
            .retained_source(&version)
            .expect("retained source")
            .bytes(),
        bytes
    );
    let digest_events = codec::decode_frame("issuer", url, "", 0, version.digest.bytes())
        .expect("legacy digest observation");
    let mut digest_only = View::new();
    for event in &digest_events {
        digest_only.apply(
            1,
            Stamp {
                wall_ns: 1,
                monotonic_ns: 1,
            },
            event,
        );
    }
    assert!(!digest_only.has_retained_source(&version));
}

#[test]
fn governing_fetch_and_raw_source_frames_share_one_verified_revision() {
    let url = "https://example.test/terms";
    let hash = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    let envelope = serde_json::json!({
        "source_url": url,
        "status": 200,
        "sha256_hex": hash,
        "body_b64": "YWJj",
        "etag": "v1",
        "published_unix_ns": 1000,
        "content_type": "text/plain"
    });
    let raw = codec::decode_frame("issuer_document", url, "", 0, b"abc").expect("raw bytes");
    let fetched = codec::decode_frame(
        "issuer",
        "http/governing",
        "",
        0,
        &serde_json::to_vec(&envelope).expect("envelope"),
    )
    .expect("governing capture");
    let mut view = View::new();
    for (cut, events) in [(0, &raw), (1, &fetched)] {
        for event in events {
            view.apply(
                cut,
                Stamp {
                    wall_ns: cut,
                    monotonic_ns: cut,
                },
                event,
            );
        }
    }
    let [Event::SourceServed { source, digest, .. }] = fetched.as_slice() else {
        panic!("governing capture must use canonical revision event");
    };
    let version = SourceVersion {
        source: source.clone(),
        digest: digest.clone(),
    };
    assert!(view.has_retained_source(&version));
    assert_eq!(
        view.retained_source(&version).expect("retained").bytes(),
        b"abc"
    );
    assert!(matches!(
        view.source_resolution(source),
        view::SourceResolution::Active {
            has_body: true,
            revision_count: 1,
            ..
        }
    ));

    let mut changed = envelope;
    changed["body_b64"] = serde_json::json!("YWJk");
    assert!(codec::decode_frame(
        "issuer",
        "http/governing",
        "",
        0,
        &serde_json::to_vec(&changed).expect("changed envelope")
    )
    .is_err());
}

#[test]
fn posting_law_requires_its_named_document_and_can_retain_a_historical_revision() {
    use exact::name::{Scoped, Source};
    use view::RetainedSourceDocument;

    let terms = codec::terms::decode_venue_terms(include_bytes!(
        "../../../rows/sources/polymarket-us.json"
    ))
    .expect("actual posting declarations");
    let mut declaration = terms
        .into_iter()
        .find_map(|event| {
            if let Event::VenueTermDeclared(term) = event {
                if term.id == "pmus.execution_principal" {
                    return Some(term);
                }
            }
            None
        })
        .expect("native principal law");
    let bytes = include_bytes!("../../../rows/evidence/sources/199c041efa03adaeea32854844d0bc808631ae4ce08d6e2fb2927019d2d6b5c9.md");
    let stamp = Stamp {
        wall_ns: 1,
        monotonic_ns: 1,
    };
    let mut view = View::new();
    view.apply(
        1,
        stamp,
        &RetainedSourceDocument::from_bytes(
            Source::of(Scoped::of(b"governing-document", b"unrelated-source")),
            bytes.to_vec(),
        )
        .into_event(),
    );
    assert!(view.retained_governing_source(&declaration).is_none());
    let source = Source::of(Scoped::of(
        b"governing-document",
        declaration.provenance[0].doc_key.as_bytes(),
    ));
    let original = RetainedSourceDocument::from_bytes(source.clone(), bytes.to_vec());
    let version = original.version().clone();
    view.apply(2, stamp, &original.into_event());
    assert!(view
        .retained_governing_source(&declaration)
        .is_some_and(|found| found == version));

    let mut amendment =
        RetainedSourceDocument::from_bytes(source, b"constructed later issuer amendment".to_vec())
            .into_event();
    let Event::SourceServed { supersedes, .. } = &mut amendment else {
        panic!("source event");
    };
    *supersedes = Some(version.digest.clone());
    view.apply(3, stamp, &amendment);
    assert!(
        view.retained_governing_source(&declaration)
            .is_some_and(|found| found == version),
        "an explicitly cited historical rule remains available for historical postings"
    );
    declaration.provenance[0].from = "passage absent from the actual source".to_owned();
    assert!(view.retained_governing_source(&declaration).is_none());
}
