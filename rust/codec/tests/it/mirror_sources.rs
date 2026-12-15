//! A native mirror declaration must resolve to the retained publisher bytes. These controls
//! use the checked-in ForecastEx rulebook and declaration, including binary PDF provenance.

use exact::name::{Agreement, Quantity, Scoped, Source};
use exact::num::Mag;
use exact::schema::{Param, ParamValue};
use view::liquidity::MirrorResolutionError;
use view::{Event, RetainedSourceDocument, Stamp, VenueTermRule, View};

const DOCUMENT: &[u8] = include_bytes!(
    "../../../../rows/evidence/sources/0e75e196d592706afed916e99ec78846c6660d53836c25de38c94c89866f0a0a.pdf"
);

fn source() -> Source {
    Source::of(Scoped::of(
        b"governing-document",
        b"forecastex_rulebook_pdf",
    ))
}

fn listing() -> Agreement {
    Agreement::of(Scoped::of(b"ibkr", b"CFBTC_12102616_46000_NO"))
}

fn stamp() -> Stamp {
    Stamp {
        wall_ns: 1_796_880_000_000_000_000,
        monotonic_ns: 1,
    }
}

fn declaration_events() -> Vec<Event> {
    codec::terms::decode_venue_terms(include_bytes!("../../../../rows/sources/ibkr.json"))
        .expect("archived declarations")
}

#[test]
fn mirror_identity_requires_the_declared_source_namespace() {
    let mut term = declaration_events()
        .into_iter()
        .find_map(|event| {
            let Event::VenueTermDeclared(term) = event else { return None };
            matches!(term.rule, VenueTermRule::SharedBookMirror(_)).then_some(term)
        })
        .expect("cited mirror");
    let identity = codec::liquidity::mirror_term_identity(&term).unwrap();
    let c = &mut term.provenance[0];
    assert_eq!(identity["provenance"][0]["doc_key"], c.document_label().as_ref());
    let body = RetainedSourceDocument::from_bytes(c.version.source.clone(), DOCUMENT.to_vec());
    assert!(body.version() == &c.version);
    c.version.source = Source::of(Scoped::of(b"another-authority", c.version.source.id().code()));
    assert!(codec::liquidity::mirror_term_identity(&term).is_err());
}

fn declared_view() -> view::Folded {
    let mut view = view::Folded::default();
    view.apply(
        0,
        stamp(),
        &Event::ListingDeclared {
            listing: listing(),
            constituting_source: Source::of(Scoped::of(b"ibkr", b"tws/v228")),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"exchange")),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"exchange", b"FORECASTX")),
                },
            }],
            legs: vec![],
        },
    );
    for event in declaration_events() {
        if matches!(&event, Event::VenueTermDeclared(term)
            if matches!(term.rule, VenueTermRule::SharedBookMirror(_)))
        {
            view.apply(1, stamp(), &event);
        }
    }
    view
}

fn resolve(
    view: &View,
) -> Result<Option<view::liquidity::SharedBookMirrorBinding>, MirrorResolutionError> {
    view.shared_book_mirror_binding(
        "ibkr",
        &listing(),
        &view::terms::utc_from_wall_ns(stamp().wall_ns),
    )
}

#[test]
fn archived_pdf_is_loaded_and_bound_to_the_native_mirror_law() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let mut view = declared_view();
    for event in codec::accounting::archived_documents(&dir, &declaration_events())
        .expect("every cited document is archived")
    {
        view.apply(7, stamp(), &event);
    }
    let binding = match resolve(&view) {
        Ok(Some(binding)) => binding,
        _ => panic!("actual archived source must bind"),
    };
    assert_eq!(
        binding.canonical_listing.id().code(),
        b"CFBTC_12102616_46000_YES"
    );
    assert!(binding.records.contains(&Mag::from_u64(7)));
    let version = RetainedSourceDocument::from_bytes(source(), DOCUMENT.to_vec())
        .version()
        .clone();
    assert_eq!(
        view.retained_source(&version)
            .expect("original PDF retained")
            .bytes(None)
            .expect("bytes the state holds")
            .as_ref(),
        DOCUMENT
    );
}

#[test]
fn recorded_source_bundle_decodes_original_bytes_without_a_reader_filesystem_import() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = codec::provenance::load_source_bundle(&dir).expect("source bundle");
    let mut view = declared_view();
    let mut expected_record = None;
    for (index, frame) in bundle.frames.iter().enumerate() {
        let seq = u64::try_from(index).expect("source record index") + 10;
        if frame.origin == codec::provenance::DOCUMENT_ORIGIN
            && frame.channel == "forecastex_rulebook_pdf"
        {
            assert_eq!(frame.payload, DOCUMENT);
            expected_record = Some(seq);
        }
        for event in codec::declared_frame(&frame.origin, &frame.channel, "", 1, &frame.payload)
            .expect("recorded source")
        {
            view.apply(seq, stamp(), &event);
        }
    }
    let binding = match resolve(&view) {
        Ok(Some(binding)) => binding,
        _ => panic!("recorded PDF licenses mirror"),
    };
    let seq = expected_record.expect("PDF has its own record");
    assert!(binding.records.contains(&Mag::from_u64(seq)));
    let lineage = view
        .source_lineage(&source())
        .expect("declared publisher identity");
    assert_eq!(
        lineage.active().expect("retained revision").observed_cut,
        seq
    );
}

#[test]
fn citation_digest_without_bytes_wrong_source_and_corrupted_body_cannot_license_mirror() {
    let original = RetainedSourceDocument::from_bytes(source(), DOCUMENT.to_vec());
    let mut absent = declared_view();
    assert!(matches!(
        resolve(&absent),
        Err(MirrorResolutionError::MissingRetainedSource { .. })
    ));

    let mut digest_only = original.clone().into_event();
    let Event::SourceServed { body, .. } = &mut digest_only else {
        panic!("source event");
    };
    *body = None;
    absent.apply(7, stamp(), &digest_only);
    assert!(matches!(
        resolve(&absent),
        Err(MirrorResolutionError::MissingRetainedSource { .. })
    ));

    let mut wrong_source = declared_view();
    wrong_source.apply(
        7,
        stamp(),
        &RetainedSourceDocument::from_bytes(
            Source::of(Scoped::of(b"governing-document", b"unrelated-document")),
            DOCUMENT.to_vec(),
        )
        .into_event(),
    );
    assert!(matches!(
        resolve(&wrong_source),
        Err(MirrorResolutionError::MissingRetainedSource { .. })
    ));

    let mut corrupted = declared_view();
    let mut corrupted_event = original.into_event();
    let Event::SourceServed { body, .. } = &mut corrupted_event else {
        panic!("source event");
    };
    *body = Some(b"different bytes with the original claimed digest".to_vec());
    corrupted.apply(7, stamp(), &corrupted_event);
    assert!(matches!(
        resolve(&corrupted),
        Err(MirrorResolutionError::MissingRetainedSource { .. })
    ));
}

#[test]
fn amendment_or_unordered_source_conflict_invalidates_a_previous_mirror_binding() {
    let original = RetainedSourceDocument::from_bytes(source(), DOCUMENT.to_vec());
    let mut changed = declared_view();
    changed.apply(7, stamp(), &original.clone().into_event());
    assert!(matches!(resolve(&changed), Ok(Some(_))));
    let mut amendment =
        RetainedSourceDocument::from_bytes(source(), b"issuer amendment control".to_vec())
            .into_event();
    let Event::SourceServed { supersedes, .. } = &mut amendment else {
        panic!("source event");
    };
    *supersedes = Some(original.version().digest.clone());
    changed.apply(8, stamp(), &amendment);
    assert!(matches!(
        resolve(&changed),
        Err(MirrorResolutionError::SupersededSource { .. })
    ));

    let mut conflict = declared_view();
    conflict.apply(7, stamp(), &original.into_event());
    let Event::SourceServed { supersedes, .. } = &mut amendment else {
        panic!("source event");
    };
    *supersedes = None;
    conflict.apply(8, stamp(), &amendment);
    assert!(matches!(
        resolve(&conflict),
        Err(MirrorResolutionError::ConflictingSource { .. })
    ));
}
