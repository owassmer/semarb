//! Integration tests for `reading`:
//! 1. Real archived Kalshi PDF extraction (`SourceText::read`, `sections`, `clauses`, `cite`).
//! 2. Complete Kalshi `market -> event -> series -> PDF` governing chain through `codec` + `view`
//!    + `reading::corpus::Rulebook`.
//! 3. `Corpus` `Governs` push-reference retention across `receive` (unread), `Served::Known`
//!    (owed), `Served::Disputed` (disputed), and explicit removal via `file`.
//! 4. `Compiled::at` multi-listing threshold groups and conditional cash cells.

use std::fs;
use std::path::PathBuf;
use std::sync::Arc;

use codec::declared_frame;
use exact::name::{Agreement, Scoped, Source};
use exact::schema::{Digest, SourceVersion};
use reading::corpus::{Corpus, Document, Reference, ReferenceKind, Rulebook};
use reading::rules::Compiled;
use reading::source_text::SourceText;
use serde_json::json;
use sha2::{Digest as _, Sha256};
use view::{Event, Stamp, View};

fn stamp(ns: u64) -> Stamp {
    Stamp {
        wall_ns: ns,
        monotonic_ns: ns,
    }
}

fn archived_pdf_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(
        "../../rows/evidence/sources/0d6bcc7868679ff70bbd9dbde3a505c3d6c30af04bc34b37ca0e782a7e589bdd.pdf",
    )
}

#[test]
fn archived_kalshi_pdf_extracts_sections_clauses_and_valid_citations() {
    let bytes = fs::read(archived_pdf_path()).expect("archived CPI PDF");
    let sha = Sha256::digest(&bytes);
    let digest = Digest::from_bytes(sha.as_slice()).expect("32-byte digest");
    let source = Source::of(Scoped::of(
        b"url",
        b"https://kalshi-public-docs.s3.amazonaws.com/contract_terms/KXCPI.pdf",
    ));
    let doc = Document::of(SourceVersion { source, digest }, Arc::from(bytes)).expect("doc");

    let text = SourceText::read(&doc).expect("read archived PDF");
    let document_pages = pdf_extract::Document::load_mem(doc.bytes())
        .expect("page directory")
        .get_pages();
    assert_eq!(text.page_count(), document_pages.len());
    for (index, page_number) in document_pages.keys().enumerate() {
        let number = index + 1;
        let page = text.page(number).expect("page text");
        let layout = text.layout(number).expect("page geometry");
        assert_eq!(layout.number, *page_number);
        for glyph in &layout.glyphs {
            let range = glyph.bytes.clone();
            let cite = text.cite(number, range.clone()).expect("glyph address");
            assert_eq!(text.text_at(&cite).expect("glyph text"), &page[range]);
            assert!(glyph.transform.iter().all(|value| value.is_finite()));
        }
    }
    let page1 = text.page(1).expect("page 1");
    assert!(!page1.is_empty());
    let sections = text.sections().expect("sections");
    assert!(!sections.is_empty());
    let mut verified_headings = 0usize;
    for sec in &sections {
        let heading = text.text_at(&sec.heading).expect("heading text");
        assert!(!heading.is_empty());
        verified_headings += 1;
    }
    assert!(
        verified_headings >= 1,
        "expected parsed sections from archived PDF"
    );
    let end = page1.len().min(32);
    // Align to UTF-8 char boundary
    let mut cut = end;
    while cut > 0 && !page1.is_char_boundary(cut) {
        cut -= 1;
    }
    let cited = text.cite(1, 0..cut).expect("cite span on page 1");
    assert_eq!(text.text_at(&cited).expect("text_at"), &page1[..cut]);
    let geometry = text.layout(1).expect("first page layout");
    let glyph = geometry
        .glyphs
        .iter()
        .find(|glyph| !glyph.bytes.is_empty() && glyph.bytes.start > 0)
        .expect("a positioned glyph");
    let enclosed = text
        .cite(1, glyph.bytes.start..page1.len())
        .expect("page suffix");
    let relative = 0..glyph.bytes.len();
    let nested = text
        .subpassage(&enclosed, relative.clone())
        .expect("glyph within suffix");
    assert!(
        nested
            == text
                .cite(1, glyph.bytes.clone())
                .expect("direct glyph cite")
    );
    assert_eq!(
        text.relative_range(&enclosed, &nested)
            .expect("relative glyph range"),
        relative
    );
    let prefix = text
        .cite(1, 0..glyph.bytes.start)
        .expect("disjoint page prefix");
    assert!(text.relative_range(&enclosed, &prefix).is_err());
}

#[test]
fn invalid_later_page_does_not_publish_the_successful_prefix() {
    let mut pdf = pdf_extract::Document::load(archived_pdf_path()).expect("archived CPI rules");
    let pages = pdf.get_pages();
    assert!(
        pages.len() > 1,
        "the real archive provides a valid prefix for the control"
    );
    let (_, &last) = pages.last_key_value().expect("last page");
    pdf.get_object_mut(last)
        .expect("page object")
        .as_dict_mut()
        .expect("page dictionary")
        .set(
            "MediaBox",
            pdf_extract::Object::Array(vec![pdf_extract::Object::Integer(0)]),
        );
    let mut bytes = Vec::new();
    pdf.save_to(&mut bytes)
        .expect("archive with malformed later page");
    let digest = Digest::from_bytes(&Sha256::digest(&bytes)).expect("digest");
    let source = Source::of(Scoped::of(
        b"fixture",
        b"archived CPI terms with broken last page",
    ));
    let doc = Document::of(SourceVersion { source, digest }, Arc::from(bytes)).expect("document");
    assert!(matches!(
        SourceText::read(&doc),
        Err(reading::source_text::Fault::Pdf(_))
    ));
}

#[test]
fn kalshi_market_event_series_pdf_chain_and_governs_push_closure_hold() {
    let mut view = View::new();
    let pdf_url = "https://kalshi-public-docs.s3.amazonaws.com/contract_terms/KXCPI.pdf";

    // 1. Series declares governing PDF URL
    let series_json = serde_json::to_vec(&json!({
        "series": [{
            "ticker": "KXCPI",
            "contract_terms_url": pdf_url,
            "fee_type": "quadratic"
        }]
    }))
    .expect("json");
    for ev in declared_frame("kalshi", "rest/series", "", 1, &series_json).expect("series") {
        view.apply(0, stamp(1), &ev);
    }

    // 2. Event links KXCPI-26DEC -> KXCPI series, and nested markets link -> event
    let event_json = serde_json::to_vec(&json!({
        "events": [{
            "event_ticker": "KXCPI-26DEC",
            "series_ticker": "KXCPI",
            "markets": [
                {
                    "ticker": "KXCPI-26DEC-T25",
                    "event_ticker": "KXCPI-26DEC",
                    "market_type": "binary",
                    "settlement_bounds_type": "default",
                    "strike_type": "greater_or_equal",
                    "floor_strike": "2.5",
                    "notional_value_dollars": "1.0000",
                    "rules_primary": "If CPI YoY is at least 2.5, then the market resolves to Yes."
                },
                {
                    "ticker": "KXCPI-26DEC-T30",
                    "event_ticker": "KXCPI-26DEC",
                    "market_type": "binary",
                    "settlement_bounds_type": "default",
                    "strike_type": "greater_or_equal",
                    "floor_strike": "3.0",
                    "notional_value_dollars": "1.0000",
                    "rules_primary": "If CPI YoY is at least 3.0, then the market resolves to Yes."
                }
            ]
        }]
    }))
    .expect("json");
    for ev in declared_frame("kalshi", "rest/events", "", 1, &event_json).expect("events") {
        view.apply(1, stamp(2), &ev);
    }

    let m25 = Agreement::of(Scoped::of(b"kalshi market", b"KXCPI-26DEC-T25"));
    let pdf_source = Source::of(Scoped::of(b"url", pdf_url.as_bytes()));
    let mut corpus = Corpus::default();

    // Before serving PDF, Rulebook closure MUST report PDF as owed through market->event->series!
    let rb = Rulebook::listing(&view, &m25).expect("rulebook");
    let closure_before = rb.close(&corpus);
    assert!(
        closure_before.owed.contains(&pdf_source),
        "market -> event -> series -> PDF must surface unserved PDF in closure.owed"
    );

    // Serve the archived PDF + file an amendment that Governs the PDF
    let pdf_bytes = fs::read(archived_pdf_path()).expect("pdf bytes");
    let pdf_digest = Digest::from_bytes(Sha256::digest(&pdf_bytes).as_slice()).expect("digest");
    let pdf_doc = Document::of(
        SourceVersion {
            source: pdf_source.clone(),
            digest: pdf_digest.clone(),
        },
        Arc::from(pdf_bytes),
    )
    .expect("pdf doc");
    corpus.file(pdf_doc, Vec::new()).expect("file pdf");
    view.apply(
        2,
        stamp(3),
        &Event::SourceServed {
            source: pdf_source.clone(),
            digest: pdf_digest,
            version_tag: None,
            published_at: None,
            effective_at: None,
            supersedes: None,
            content_type: Some("application/pdf".to_owned()),
            body: None,
            body_len: None,
            body_stored: false,
        },
    );

    let amend_src = Source::of(Scoped::of(b"notice", b"kalshi-amendment-1"));
    let a1_bytes = b"Amendment 1 governs KXCPI.pdf.".to_vec();
    let a1_digest = Digest::from_bytes(Sha256::digest(&a1_bytes).as_slice()).expect("d1");
    let a1_doc = Document::of(
        SourceVersion {
            source: amend_src.clone(),
            digest: a1_digest.clone(),
        },
        Arc::from(a1_bytes),
    )
    .expect("a1");
    let passage = a1_doc.passage(0..11).expect("passage");
    corpus
        .file(
            a1_doc,
            vec![Reference {
                passage,
                target: pdf_source.clone(),
                kind: ReferenceKind::Governs,
            }],
        )
        .expect("file a1");
    view.apply(
        3,
        stamp(4),
        &Event::SourceServed {
            source: amend_src.clone(),
            digest: a1_digest,
            version_tag: None,
            published_at: None,
            effective_at: None,
            supersedes: None,
            content_type: Some("text/plain".to_owned()),
            body: None,
            body_len: None,
            body_stored: false,
        },
    );

    // Closure of m25 pulls in BOTH pdf_source and the governing amendment!
    let rb = Rulebook::listing(&view, &m25).expect("rulebook");
    let cl = rb.close(&corpus);
    assert!(cl.owed.is_empty());
    assert!(cl.disputed.is_empty());
    assert!(cl.documents.iter().any(|d| d.version().source == amend_src));

    // When a NEW unfiled body of the amendment arrives (`receive`), closure MUST surface it in
    // `unread` (NOT silently drop the Governs push edge!).
    let a2_bytes = b"Amendment 2 revised terms for KXCPI.pdf.".to_vec();
    let a2_digest = Digest::from_bytes(Sha256::digest(&a2_bytes).as_slice()).expect("d2");
    let a2_doc = Document::of(
        SourceVersion {
            source: amend_src.clone(),
            digest: a2_digest.clone(),
        },
        Arc::from(a2_bytes),
    )
    .expect("a2");
    corpus.receive(a2_doc.clone());
    // Also mark view's served digest as disputed (conflicting digest for same source)!
    view.apply(
        4,
        stamp(5),
        &Event::SourceServed {
            source: amend_src.clone(),
            digest: a2_digest,
            version_tag: None,
            published_at: None,
            effective_at: None,
            supersedes: None,
            content_type: Some("text/plain".to_owned()),
            body: None,
            body_len: None,
            body_stored: false,
        },
    );
    let rb = Rulebook::listing(&view, &m25).expect("rulebook");
    let cl_disputed = rb.close(&corpus);
    assert!(
        cl_disputed.disputed.contains(&amend_src),
        "disputed governing amendment MUST surface in closure.disputed"
    );

    // Unviewed corpus closure (no dispute override) surfaces the newly received unfiled amendment
    // in `scope.unread`!
    let cl_unread = corpus.close(std::slice::from_ref(&pdf_source));
    assert!(
        cl_unread
            .unread
            .iter()
            .any(|d| d.version().source == amend_src),
        "revised unfiled governing amendment MUST surface in closure.unread"
    );

    // Once a2 is filed WITHOUT Governs(pdf_source), the push edge is cleanly removed.
    corpus.file(a2_doc, Vec::new()).expect("file a2 no-governs");
    let cl_after = corpus.close(std::slice::from_ref(&pdf_source));
    assert!(!cl_after
        .documents
        .iter()
        .any(|d| d.version().source == amend_src));

    // Compiled::at compiles BOTH threshold markets into one shared value group with 2*2+1 = 5 cells
    // (<2.5, ==2.5, (2.5, 3.0), ==3.0, >3.0)!
    let compiled = Compiled::at(&view, &corpus);
    assert_eq!(compiled.declarations, 2);
    assert_eq!(compiled.shared_values.len(), 1);
    assert_eq!(
        compiled.shared_values[0]
            .cash
            .as_ref()
            .expect("cash cells")
            .len(),
        5
    );
}

#[test]
fn corpus_from_view_with_loader_verifies_blob_digests_and_rejects_tampering() {
    let mut view = View::new();
    let pdf_src = Source::of(Scoped::of(b"url", b"https://kalshi.com/rules/kxcpi.pdf"));
    let real_bytes = b"Kalshi CPI Official Rulebook Canonical PDF Bytes".to_vec();
    let digest_arr: [u8; 32] = Sha256::digest(&real_bytes)
        .as_slice()
        .try_into()
        .expect("32 bytes");
    let digest = Digest::from_bytes(&digest_arr).expect("digest");

    view.apply(
        1,
        stamp(1),
        &Event::SourceServed {
            source: pdf_src.clone(),
            digest,
            version_tag: Some("v1".to_owned()),
            published_at: None,
            effective_at: None,
            supersedes: None,
            content_type: Some("application/pdf".to_owned()),
            body: None,
            body_len: Some(u64::try_from(real_bytes.len()).expect("len")),
            body_stored: true,
        },
    );

    // Positive control: loader returns exact bytes matching SHA-256 -> Corpus loads cleanly.
    let loaded = Corpus::from_view_with_loader(&view, |sha| -> Result<Vec<u8>, &'static str> {
        assert_eq!(sha, &digest_arr);
        Ok(real_bytes.clone())
    })
    .expect("verified blob load");
    let cl = loaded.close(std::slice::from_ref(&pdf_src));
    assert_eq!(cl.documents.len(), 1);
    assert_eq!(cl.documents[0].bytes(), real_bytes.as_slice());

    // Adversarial control 1: tampered bytes (1-bit flip) MUST fail closed on SHA-256 verification.
    let mut tampered = real_bytes.clone();
    tampered[0] ^= 0x01;
    match Corpus::from_view_with_loader(&view, |_| -> Result<Vec<u8>, &'static str> {
        Ok(tampered.clone())
    }) {
        Ok(_) => panic!("tampered blob must be rejected"),
        Err(err) => assert_eq!(
            err,
            "document digest verification failed: the bytes differ from the source version's digest"
        ),
    }

    // Adversarial control 2: missing blob loader error MUST propagate fail-closed.
    match Corpus::from_view_with_loader(&view, |_| -> Result<Vec<u8>, &'static str> {
        Err("blob not found")
    }) {
        Ok(_) => panic!("missing blob must fail closed"),
        Err(err) => assert_eq!(err, "blob load failed: blob not found"),
    }
}
