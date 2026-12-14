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
    assert_eq!(document.bytes(), b"abc");
    let mut view = view::Folded::default();
    apply(&mut view, 0, &document.clone().into_event());
    assert!(view.has_retained_source(document.version()));
    assert_eq!(
        view.retained_source(document.version())
            .expect("retained")
            .bytes(),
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
                .bytes(),
            replay
                .retained_source(document.version())
                .expect("replayed bytes")
                .bytes(),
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
