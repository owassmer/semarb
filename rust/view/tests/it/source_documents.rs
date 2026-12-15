use exact::name::{Scoped, Source};
use exact::schema::{Digest, SourceVersion};
use view::{Event, Folded, RetainedSourceDocument, Stamp};

fn source() -> Source {
    Source::of(Scoped::of(b"url", b"https://example.test/governing-terms"))
}

fn apply(view: &mut Folded, cut: u64, event: &Event) {
    view.apply(
        cut,
        Stamp {
            wall_ns: cut,
            monotonic_ns: cut,
        },
        event,
    );
}

#[test]
fn document_hash_uses_the_retained_bytes() {
    let document = RetainedSourceDocument::from_bytes(source(), b"abc".to_vec());
    // SHA-256's standard short-message known answer, independent of the constructor's output.
    let expected =
        Digest::from_lower_hex(b"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
            .expect("known SHA-256 digest");
    assert!(document.version().digest == expected);
    assert_eq!(document.bytes(None).expect("held bytes").as_ref(), b"abc");
    let mut view = view::Folded::default();
    apply(&mut view, 0, &document.clone().into_event());
    assert!(view.has_retained_source(document.version()));
    assert_eq!(
        view.retained_source(document.version())
            .expect("retained")
            .bytes(None)
            .expect("bytes the state holds")
            .as_ref(),
        b"abc"
    );
    let altered = RetainedSourceDocument::from_bytes(source(), b"abd".to_vec());
    assert!(!view.has_retained_source(altered.version()));
}

#[test]
fn a_digest_observation_does_not_establish_document_retention() {
    let document = RetainedSourceDocument::from_bytes(source(), b"governing text".to_vec());
    let mut view = view::Folded::default();
    apply(
        &mut view,
        0,
        &Event::SourceServed {
            source: source(),
            digest: document.version().digest.clone(),
            version_tag: None,
            published_at: None,
            effective_at: None,
            supersedes: None,
            content_type: None,
            body: None,
            body_len: None,
            body_stored: false,
        },
    );
    assert!(!view.has_retained_source(document.version()));
    apply(&mut view, 1, &document.clone().into_event());
    assert!(view.has_retained_source(document.version()));
}

#[test]
fn replay_retains_each_source_version_and_its_source_identity() {
    let first = RetainedSourceDocument::from_bytes(source(), b"terms before amendment".to_vec());
    let second = RetainedSourceDocument::from_bytes(source(), b"terms after amendment".to_vec());
    let events = [first.clone().into_event(), second.clone().into_event()];
    let mut live = view::Folded::default();
    let mut replay = view::Folded::default();
    for (cut, event) in events.iter().enumerate() {
        let cut = u64::try_from(cut).expect("two events");
        apply(&mut live, cut, event);
        apply(&mut replay, cut, event);
    }
    for document in [&first, &second] {
        assert!(live.has_retained_source(document.version()));
        assert_eq!(
            live.retained_source(document.version())
                .expect("live bytes")
                .bytes(None)
                .expect("bytes the state holds"),
            replay
                .retained_source(document.version())
                .expect("replayed bytes")
                .bytes(None)
                .expect("bytes the state holds"),
        );
    }
    let different_source = SourceVersion {
        source: Source::of(Scoped::of(b"url", b"https://example.test/another-source")),
        digest: first.version().digest.clone(),
    };
    assert!(!live.has_retained_source(&different_source));
}

#[test]
fn a_body_with_another_digest_cannot_close_retained_source_evidence() {
    let document = RetainedSourceDocument::from_bytes(source(), b"governing text".to_vec());
    let mut observation = document.clone().into_event();
    let Event::SourceServed { body, .. } = &mut observation else {
        panic!("canonical source event");
    };
    *body = Some(b"different bytes".to_vec());
    let mut view = view::Folded::default();
    apply(&mut view, 0, &observation);
    assert!(!view.has_retained_source(document.version()));
    assert!(matches!(
        view.source_resolution(&source()),
        view::SourceResolution::Active {
            has_body: false,
            ..
        }
    ));
    apply(&mut view, 1, &document.clone().into_event());
    assert!(view.has_retained_source(document.version()));
    assert!(matches!(
        view.source_resolution(&source()),
        view::SourceResolution::Active {
            has_body: true,
            revision_count: 1,
            ..
        }
    ));
}

/// A body the fold read from the tape's blob store (`body_stored`, as hydration delivers it, the
/// bytes beside it) is checked by the state against the digest and the declared length and then
/// kept by its digest: the state keeps no bytes of it, and so neither does its encoded form, yet
/// it is retained evidence. A bare `body_stored` with no bytes stays no evidence (the state's own
/// control, `retained_source_requires_original_bytes_despite_blob_storage_flag`). Its bytes come back
/// only through a blob read, and only those bytes: a read that is not given, gives other bytes,
/// or gives a length other than the recorded one is refused by name. A body made from a frame's
/// own bytes is held in the state, as before.
#[test]
fn a_stored_body_is_held_by_its_digest_and_read_only_through_the_blob_store() {
    use view::encoding::Encoded;
    let body: Vec<u8> = (0..4096u32).flat_map(|n| n.to_le_bytes()).collect();
    let document = RetainedSourceDocument::from_bytes(source(), body.clone());
    let version = document.version().clone();
    let len = u64::try_from(body.len()).expect("a length");
    let served = |body: Option<Vec<u8>>, body_stored: bool| Event::SourceServed {
        source: source(),
        digest: version.digest.clone(),
        version_tag: None,
        published_at: None,
        effective_at: None,
        supersedes: None,
        content_type: Some("application/pdf".to_owned()),
        body,
        body_len: Some(len),
        body_stored,
    };

    let mut stored = Folded::default();
    apply(&mut stored, 1, &served(Some(body.clone()), true));
    let lineage = stored.source_lineage(&source()).expect("the source's lineage");
    let revision = lineage.active().expect("its revision");
    assert!(
        revision.body.as_ref().is_some_and(RetainedSourceDocument::is_stored),
        "the state keeps a checked stored body by its digest"
    );
    assert!(revision.has_body() && stored.has_retained_source(&version), "a checked stored body is retained evidence");
    let mut encoded = Vec::new();
    stored.view.encode(&mut encoded);
    assert!(encoded.len() < body.len(), "the encoded state holds the body's bytes: {} bytes", encoded.len());

    let retained = stored.retained_source(&version).expect("retained");
    let from_store = |_: &[u8; 32]| -> Result<Vec<u8>, String> { Ok(body.clone()) };
    assert_eq!(retained.bytes(Some(&from_store)).expect("read through the blob store").as_ref(), body.as_slice());
    let refused = |read: Option<view::BlobRead<'_>>| match retained.bytes(read) {
        Ok(_) => panic!("a stored body was read where it must be refused"),
        Err(why) => why,
    };
    let at: String = version.digest.bytes().iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(
        refused(None),
        format!("stored body of url https://example.test/governing-terms at {at}: no blob read was given to read it"),
        "a stored body read with no blob read"
    );
    let mut other = body.clone();
    other[0] ^= 1;
    let tampered = |_: &[u8; 32]| -> Result<Vec<u8>, String> { Ok(other.clone()) };
    assert_eq!(refused(Some(&tampered)), format!("stored body at {at}: its bytes are not its digest's"));
    let short = |_: &[u8; 32]| -> Result<Vec<u8>, String> { Ok(body[1..].to_vec()) };
    assert_eq!(refused(Some(&short)), format!("stored body at {at}: {} bytes where {len} are recorded", body.len() - 1));
    let missing = |_: &[u8; 32]| -> Result<Vec<u8>, String> { Err("missing".to_owned()) };
    assert_eq!(refused(Some(&missing)), format!("stored body at {at}: missing"));

    let mut held = Folded::default();
    apply(&mut held, 1, &served(Some(body.clone()), false));
    let revision = held.source_lineage(&source()).expect("lineage").active().expect("revision");
    assert!(
        revision.body.as_ref().is_some_and(|document| !document.is_stored()),
        "a body made from a frame's own bytes is held in the state"
    );
    assert_eq!(
        held.retained_source(&version).expect("retained").bytes(None).expect("held bytes").as_ref(),
        body.as_slice()
    );
}
