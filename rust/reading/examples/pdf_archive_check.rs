//! Check positioned text and citation round trips on every PDF in a digest-pinned archive.
//! Usage: pdf_archive_check ARCHIVE_ROOT

use std::path::Path;

use exact::name::{Scoped, Source};
use exact::schema::SourceVersion;
use reading::archive::Archive;
use reading::corpus::Document;
use reading::source_text::SourceText;
use serde_json::json;

#[derive(Default)]
struct Counts {
    pages: usize,
    glyphs: usize,
    drawings: usize,
    pages_without_glyphs: usize,
}

fn check(document: &Document) -> Result<Counts, String> {
    let text = SourceText::read(document).map_err(|e| e.to_string())?;
    let mut counts = Counts::default();
    for number in 1..=text.page_count() {
        let page = text.page(number).ok_or("page text missing")?;
        let layout = text.layout(number).ok_or("page geometry missing")?;
        let whole = text
            .cite(number, 0..page.len())
            .map_err(|e| e.to_string())?;
        counts.pages += 1;
        counts.glyphs += layout.glyphs.len();
        counts.drawings += layout.drawings.len();
        if layout.glyphs.is_empty() {
            counts.pages_without_glyphs += 1;
        }
        let mut prior = 0;
        for glyph in &layout.glyphs {
            let range = glyph.bytes.clone();
            if range.start < prior {
                return Err(format!("page {number} glyph ranges overlap"));
            }
            prior = range.end;
            let cite = text
                .subpassage(&whole, range.clone())
                .map_err(|e| e.to_string())?;
            if text
                .relative_range(&whole, &cite)
                .map_err(|e| e.to_string())?
                != range
            {
                return Err(format!("page {number} relative glyph address differs"));
            }
            if text.text_at(&cite).map_err(|e| e.to_string())? != &page[range] {
                return Err(format!("page {number} glyph text differs"));
            }
        }
        if layout
            .drawings
            .iter()
            .any(|drawing| drawing.after_glyphs > layout.glyphs.len())
        {
            return Err(format!("page {number} drawing address lies after its page"));
        }
    }
    Ok(counts)
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [root] = args.as_slice() else {
        return Err("usage: pdf_archive_check ARCHIVE_ROOT".to_owned());
    };
    let archive = Archive::open(Path::new(root)).map_err(|e| e.to_string())?;
    let mut objects = 0;
    let mut pdfs = 0;
    let mut checked = 0;
    let mut failures = 0;
    let mut total = Counts::default();
    for digest in archive.digests() {
        objects += 1;
        let name = digest.lower_hex();
        let bytes = match archive.bytes(&digest) {
            Ok(bytes) => bytes,
            Err(error) => {
                failures += 1;
                println!(
                    "{}",
                    json!({"digest": String::from_utf8_lossy(&name), "archive_error": error.to_string()})
                );
                continue;
            }
        };
        if bytes.get(..5) != Some(b"%PDF-") {
            continue;
        }
        pdfs += 1;
        let source = Source::of(Scoped::of(b"archive object", &name));
        let doc = Document::of(SourceVersion { source, digest }, bytes.into())
            .map_err(|e| e.to_string())?;
        match check(&doc) {
            Ok(counts) => {
                checked += 1;
                total.pages += counts.pages;
                total.glyphs += counts.glyphs;
                total.drawings += counts.drawings;
                total.pages_without_glyphs += counts.pages_without_glyphs;
            }
            Err(error) => {
                failures += 1;
                println!(
                    "{}",
                    json!({"digest": String::from_utf8_lossy(&name), "pdf_error": error})
                );
            }
        }
    }
    println!(
        "{}",
        json!({"digest_pinned_objects": objects, "pdfs": pdfs, "checked_pdfs": checked, "pages": total.pages, "glyphs": total.glyphs, "drawings": total.drawings, "pages_without_glyphs": total.pages_without_glyphs, "errors": failures})
    );
    if pdfs == 0 || failures != 0 {
        return Err("archive PDF verification failed".to_owned());
    }
    Ok(())
}
