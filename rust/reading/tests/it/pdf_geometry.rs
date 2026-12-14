//! Real-archive geometric PDF reading-order audit across every archived PDF in
//! `rows/evidence/sources/` (15 live venue rulebooks, fact sheets, fee schedules, and filings).

use std::path::Path;

use reading::archive::Archive;
use reading::source_text::SourceText;
use serde_json::Value;

#[test]
fn all_archived_governing_pdfs_reconstruct_geometrically_with_explicit_diagnostics(
) -> Result<(), String> {
    let source_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/sources");
    let manifest_bytes =
        std::fs::read(source_dir.join("manifest.json")).map_err(|e| e.to_string())?;
    let manifest: Value = serde_json::from_slice(&manifest_bytes).map_err(|e| e.to_string())?;
    let archive = Archive::open(&source_dir).map_err(|e| e.to_string())?;

    let mut pdf_count = 0usize;
    let mut total_pages = 0usize;
    let mut multi_column_pages = 0usize;
    let mut diverged_pages = 0usize;
    let mut empty_text_pages = 0usize;

    let docs = manifest["documents"]
        .as_array()
        .ok_or("manifest documents missing")?;
    for entry in docs {
        let file = entry["file"].as_str().ok_or("missing file")?;
        let Some((_, ext)) = file.rsplit_once('.') else {
            continue;
        };
        if ext != "pdf" {
            continue;
        }
        let doc_key = entry["doc_key"].as_str().ok_or("missing doc_key")?;
        let hex_sha = entry["sha256"].as_str().ok_or("missing sha256")?;
        let digest =
            exact::schema::Digest::from_lower_hex(hex_sha.as_bytes()).ok_or("invalid sha256")?;
        let source = exact::name::Source::of(exact::name::Scoped::of(
            b"governing-document",
            doc_key.as_bytes(),
        ));
        let version = exact::schema::SourceVersion { source, digest };
        let doc = archive.document(version).map_err(|e| e.to_string())?;
        let text = SourceText::read(&doc).map_err(|e| format!("{doc_key}: {e}"))?;
        assert!(text.page_count() > 0, "{doc_key} had zero pages");
        pdf_count += 1;

        let mut doc_multi = 0usize;
        let mut doc_div = 0usize;
        let mut doc_empty = 0usize;
        for page_num in 1..=text.page_count() {
            let geo = text
                .geometric_page(page_num)
                .ok_or_else(|| format!("{doc_key} missing geometric page {page_num}"))?;
            total_pages += 1;
            if !geo.has_text_layer {
                empty_text_pages += 1;
                doc_empty += 1;
            }
            if geo.columns > 1 {
                multi_column_pages += 1;
                doc_multi += 1;
            }
            if geo.stream_order_diverged {
                diverged_pages += 1;
                doc_div += 1;
            }
            // Discriminating-eye integrity guard: geometric reconstruction must preserve
            // whole words (never explode a page into single-character tokens).
            if geo.has_text_layer {
                let raw_words = text
                    .page(page_num)
                    .ok_or("missing raw page")?
                    .split_whitespace()
                    .count();
                let geo_words = geo.text.split_whitespace().count();
                if raw_words >= 20 {
                    assert!(
                        geo_words <= raw_words * 2,
                        "{doc_key} p.{page_num} exploded tokens: raw={raw_words} geo={geo_words}"
                    );
                }
            }
        }
        eprintln!(
            "  {doc_key}: pages={} multi_col={doc_multi} diverged={doc_div} empty={doc_empty}",
            text.page_count()
        );
    }

    assert!(
        pdf_count >= 15,
        "expected at least 15 real archived PDFs, audited {pdf_count}"
    );
    assert!(total_pages > 0);
    eprintln!(
        "pdf_geometry_audit: pdfs={pdf_count} pages={total_pages} multi_column={multi_column_pages} stream_order_diverged={diverged_pages} scanned_no_text={empty_text_pages}"
    );
    Ok(())
}
