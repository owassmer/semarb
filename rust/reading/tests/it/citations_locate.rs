//! Every passage a venue's declaration cites is in the document version it cites. The view holds
//! that a cited version's bytes are retained; whether the quoted passage is in them is decided
//! here, where the document's text layer exists (a PDF's pages, a workbook's cells), for every
//! declaration under rows/sources against the documents under rows/evidence.
use reading::corpus::Document;
use reading::source_text::SourceText;
use std::path::Path;
use view::Event;

#[test]
fn every_declared_citation_locates_in_its_document() {
    let rows = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows");
    let mut declarations: Vec<_> = std::fs::read_dir(rows.join("sources"))
        .expect("rows/sources")
        .map(|entry| entry.expect("entry").path())
        .filter(|path| path.extension().is_some_and(|e| e == "json"))
        .collect();
    declarations.sort();
    let mut located = 0usize;
    let mut failures = Vec::new();
    for path in &declarations {
        let name = path.file_name().expect("name").to_string_lossy().into_owned();
        let bytes = std::fs::read(path).expect("declaration");
        let events = match codec::terms::decode_venue_terms(&bytes) {
            Ok(events) => events,
            Err(e) => panic!("{name} does not decode: {e:?}"),
        };
        for event in &events {
            let Event::VenueTermDeclared(term) = event else {
                continue;
            };
            for citation in &term.provenance {
                let at = format!("{name} {} from {:?}", term.id, citation.from);
                let document = match std::fs::read(rows.join("evidence").join(&citation.file)) {
                    Ok(document) => document,
                    Err(e) => {
                        failures.push(format!("{at}: {} unread: {e}", citation.file));
                        continue;
                    }
                };
                let outcome = Document::of(citation.version.clone(), document.into())
                    .map_err(|e| format!("{e:?}"))
                    .and_then(|doc| {
                        SourceText::read(&doc)
                            .and_then(|layer| layer.quoted_passages(citation).map(|_| ()))
                            .map_err(|e| e.to_string())
                    });
                match outcome {
                    Ok(()) => located += 1,
                    Err(why) => failures.push(format!("{at}: {why}")),
                }
            }
        }
    }
    assert!(located > 0, "no citation was read");
    assert!(
        failures.is_empty(),
        "{} of {} citations do not locate:\n{}",
        failures.len(),
        located + failures.len(),
        failures.join("\n")
    );
}
