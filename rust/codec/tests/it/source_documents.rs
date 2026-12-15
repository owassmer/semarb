use exact::schema::SourceVersion;
use view::{Event, Stamp};

#[test]
fn raw_document_frames_restore_exact_governing_bytes() {
    let url = "https://example.test/terms.pdf";
    let bytes = b"%PDF-1.7\n\x00governing source bytes\xff";
    let events = codec::declared_frame("issuer_document", url, "", 0, bytes).expect("document frame");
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
    let mut replay = view::Folded::default();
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
            .bytes(None)
            .expect("bytes the state holds")
            .as_ref(),
        bytes
    );
    let digest_events = codec::declared_frame("issuer", url, "", 0, version.digest.bytes())
        .expect("legacy digest observation");
    let mut digest_only = view::Folded::default();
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
    let raw = codec::declared_frame("issuer_document", url, "", 0, b"abc").expect("raw bytes");
    let fetched = codec::declared_frame(
        "issuer",
        "http/governing",
        "",
        0,
        &serde_json::to_vec(&envelope).expect("envelope"),
    )
    .expect("governing capture");
    let mut view = view::Folded::default();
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
        view.retained_source(&version).expect("retained").bytes(None).expect("bytes the state holds").as_ref(),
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
    assert!(codec::declared_frame(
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
        "../../../../rows/sources/polymarket-us.json"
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
    let bytes = include_bytes!("../../../../rows/evidence/sources/199c041efa03adaeea32854844d0bc808631ae4ce08d6e2fb2927019d2d6b5c9.md");
    let stamp = Stamp {
        wall_ns: 1,
        monotonic_ns: 1,
    };
    let mut view = view::Folded::default();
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
    let source = declaration.provenance[0].version.source.clone();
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
    // The view holds retention by version. Whether a quoted passage is in the version is held by
    // reading's control over every declared citation, where the text layer exists.
    declaration.provenance[0].version.digest = exact::schema::Digest::from_bytes(&[7; 32])
        .expect("a digest no revision has");
    assert!(view.retained_governing_source(&declaration).is_none());
}

/// A term that cites a PDF is retained once the publisher's PDF is served under the cited source:
/// the view holds retention by version, for any body. Before, its rule scanned the body for the
/// quoted anchors as UTF-8 bytes, which no PDF could pass, so IBKR's ForecastEx terms and Kalshi's
/// fee terms were never retained.
#[test]
fn a_term_citing_a_pdf_is_retained_by_its_cited_version() {
    use view::RetainedSourceDocument;

    let stamp = Stamp {
        wall_ns: 1,
        monotonic_ns: 1,
    };
    for (rows, id) in [
        (
            include_bytes!("../../../../rows/sources/ibkr.json").as_slice(),
            "ibkr.forecastex_price_tick",
        ),
        (
            include_bytes!("../../../../rows/sources/kalshi.json").as_slice(),
            "kalshi.taker_fee_quadratic",
        ),
    ] {
        let declaration = codec::terms::decode_venue_terms(rows)
            .expect("declarations")
            .into_iter()
            .find_map(|event| {
                if let Event::VenueTermDeclared(term) = event {
                    if term.id == id {
                        return Some(term);
                    }
                }
                None
            })
            .expect("the declared term");
        let mut view = view::Folded::default();
        assert!(view.retained_governing_source(&declaration).is_none());
        let mut cited_a_pdf = false;
        for (cut, citation) in (1u64..).zip(&declaration.provenance) {
            cited_a_pdf |= citation.file.rsplit('.').next() == Some("pdf");
            let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../rows/evidence")
                .join(&citation.file);
            let served = RetainedSourceDocument::from_bytes(
                citation.version.source.clone(),
                std::fs::read(path).expect("the cited document"),
            );
            assert!(served.version() == &citation.version, "{id}: the cited bytes");
            view.apply(cut, stamp, &served.into_event());
        }
        assert!(cited_a_pdf, "{id} cites a PDF");
        let retained = view.retained_governing_sources(&declaration).expect("retained");
        assert!(declaration.provenance.iter().all(|c| retained.contains(&c.version)), "{id}");
    }
}
