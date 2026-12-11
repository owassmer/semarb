//! Recordable local declarations and their original, content-addressed governing artifacts.
//!
//! The collector records this bundle before it starts dependent streams. Readers consume those
//! frames through the ordinary decoder; they never import a later checkout at a fictitious cut.

use std::fs;
use std::path::Path;

use view::Event;

use crate::DecodeError;

pub const DOCUMENT_ORIGIN: &str = "governing-document";

pub struct SourceFrame {
    pub origin: String,
    pub channel: String,
    pub payload: Vec<u8>,
}

pub struct SourceBundle {
    pub declarations: Vec<Event>,
    pub frames: Vec<SourceFrame>,
}

/// Read every declaration in a directory and every locally retained citation with matching
/// bytes. Missing archived versions remain acquisition obligations in the resulting View.
/// Directory, declaration, or source-identity errors refuse startup rather than dropping rows.
pub fn load_source_bundle(dir: &Path) -> Result<SourceBundle, DecodeError> {
    let error = |detail: String| DecodeError::new("source-bundle", "venue/terms", detail);
    let mut paths = Vec::new();
    for entry in fs::read_dir(dir).map_err(|e| error(format!("{}: {e}", dir.display())))? {
        let path = entry.map_err(|e| error(e.to_string()))?.path();
        if path
            .extension()
            .is_some_and(|extension| extension == "json")
        {
            paths.push(path);
        }
    }
    paths.sort();
    let mut bundle = SourceBundle {
        declarations: Vec::new(),
        frames: Vec::new(),
    };
    for path in paths {
        let payload = fs::read(&path).map_err(|e| error(format!("{}: {e}", path.display())))?;
        let events = crate::terms::decode_venue_terms(&payload)?;
        let Some(Event::VenueTermDeclared(first)) = events.first() else {
            return Err(error(format!(
                "{} has no term declarations",
                path.display()
            )));
        };
        let origin = first.origin.clone();
        if events
            .iter()
            .any(|event| !matches!(event, Event::VenueTermDeclared(term) if term.origin == origin))
        {
            return Err(error(format!(
                "{} mixes declaration origins",
                path.display()
            )));
        }
        bundle.frames.push(SourceFrame {
            origin,
            channel: "venue/terms".to_owned(),
            payload,
        });
        bundle.declarations.extend(events);
    }
    for event in crate::accounting::archived_documents(dir, &bundle.declarations) {
        let Event::SourceServed {
            source,
            body: Some(payload),
            ..
        } = event
        else {
            return Err(error(
                "archive loader returned a document without original bytes".to_owned(),
            ));
        };
        if source.id().registry() != DOCUMENT_ORIGIN.as_bytes() {
            return Err(error(
                "archive loader returned another source namespace".to_owned(),
            ));
        }
        let channel = String::from_utf8(source.id().code().to_vec())
            .map_err(|e| error(format!("document identity is not UTF-8: {e}")))?;
        bundle.frames.push(SourceFrame {
            origin: DOCUMENT_ORIGIN.to_owned(),
            channel,
            payload,
        });
    }
    if let Some(rows) = dir.parent() {
        let manifest = rows.join("evidence/sources/manifest.json");
        match fs::read(&manifest) {
            Ok(payload) => {
                // Preserve the archive's URL, issuer and actual retrieval metadata verbatim.
                // A retrieval timestamp is not converted into a publication/effective time.
                let digest = view::source::sha256_digest(&payload);
                let hex = String::from_utf8(digest.lower_hex()).expect("SHA-256 hex");
                bundle.frames.push(SourceFrame {
                    origin: DOCUMENT_ORIGIN.to_owned(),
                    channel: format!("archive-manifest/{hex}"),
                    payload,
                });
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(cause) => return Err(error(format!("{}: {cause}", manifest.display()))),
        }
    }
    Ok(bundle)
}
