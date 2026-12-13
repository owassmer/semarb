//! Recordable local declarations and their original, content-addressed governing artifacts.
//!
//! The collector records this bundle before it starts dependent streams. Readers consume those
//! frames through the ordinary decoder; they never import a later checkout at a fictitious cut.

use std::fs;
use std::path::Path;

use view::Event;

use crate::DecodeError;

pub const DOCUMENT_ORIGIN: &str = "governing-document";

/// Bundle citations name documents in the same namespace as the publisher's frames.
pub(crate) fn document_version(key: &str, digest: exact::schema::Digest) -> exact::schema::SourceVersion {
    use exact::name::{Scoped, Source};
    exact::schema::SourceVersion {
        source: Source::of(Scoped::of(DOCUMENT_ORIGIN.as_bytes(), key.as_bytes())),
        digest,
    }
}

/// The bundle wire format carries the registry once, on the frame. A
/// different source with the same local code has no representation there.
pub(crate) fn document_key(source: &exact::name::Source) -> Result<&str, String> {
    if source.id().registry() != DOCUMENT_ORIGIN.as_bytes() || source.id().code().is_empty() {
        return Err("source is not a named bundle document".into());
    }
    std::str::from_utf8(source.id().code()).map_err(|e| format!("document identity is not UTF-8: {e}"))
}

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
    load_scoped_bundle(dir, |_| true)
}

// Only content-addressed issuer archives belong on the public side. Classify
// a compound declaration as a whole, before opening any referenced bodies:
// its anchors can themselves quote a private ledger.
fn issuer_citation(c: &view::TermCitation) -> bool {
    let mut path = Path::new(&c.file).components();
    let (Some(std::path::Component::Normal(root)), Some(std::path::Component::Normal(file)), None) =
        (path.next(), path.next(), path.next())
    else {
        return false;
    };
    root == "sources"
        && Path::new(file)
            .file_stem()
            .and_then(|f| f.to_str())
            .is_some_and(|s| s.as_bytes() == c.version.digest.lower_hex())
}

/// Select keeper evidence only for the corresponding private account feeds.
pub fn load_scoped_bundle(
    dir: &Path,
    private: impl Fn(&str) -> bool,
) -> Result<SourceBundle, DecodeError> {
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
    let mut declarations = Vec::new();
    for path in paths {
        let payload = fs::read(&path).map_err(|e| error(format!("{}: {e}", path.display())))?;
        declarations.push((path.display().to_string(), payload));
    }
    let manifest = match dir.parent() {
        Some(rows) => {
            let manifest = rows.join("evidence/sources/manifest.json");
            match fs::read(&manifest) {
                Ok(payload) => Some(payload),
                Err(cause) if cause.kind() == std::io::ErrorKind::NotFound => None,
                Err(cause) => return Err(error(format!("{}: {cause}", manifest.display()))),
            }
        }
        None => None,
    };
    scoped_bundle(declarations, dir, manifest, private)
}

/// The bundle that declaration documents state, each document named for its errors, with every
/// document they cite read from the evidence beside `sources_dir` and held to its cited digest,
/// and the archive manifest where there is one.
fn scoped_bundle(
    declarations: Vec<(String, Vec<u8>)>,
    sources_dir: &Path,
    manifest: Option<Vec<u8>>,
    private: impl Fn(&str) -> bool,
) -> Result<SourceBundle, DecodeError> {
    let error = |detail: String| DecodeError::new("source-bundle", "venue/terms", detail);
    let dir = sources_dir;
    let mut bundle = SourceBundle {
        declarations: Vec::new(),
        frames: Vec::new(),
    };
    for (name, mut payload) in declarations {
        let mut events = crate::terms::decode_venue_terms(&payload)?;
        // The document states its origin. A declaration with no terms still binds its origin's
        // codec (`crate::Codecs::declare`).
        let origin = serde_json::from_slice::<serde_json::Value>(&payload)
            .map_err(|e| error(format!("{name}: {e}")))?
            .get("origin")
            .and_then(serde_json::Value::as_str)
            .filter(|o| !o.is_empty())
            .ok_or_else(|| error(format!("{name} names no origin")))?
            .to_owned();
        crate::Codecs::default().declare(&payload)?;
        if events
            .iter()
            .any(|event| !matches!(event, Event::VenueTermDeclared(term) if term.origin == origin))
        {
            return Err(error(format!("{name} mixes declaration origins")));
        }
        if !private(&origin) {
            let permitted = events
                .iter()
                .filter_map(|e| {
                    let Event::VenueTermDeclared(t) = e else {
                        unreachable!("validated declarations")
                    };
                    (!t.provenance.is_empty() && t.provenance.iter().all(issuer_citation))
                        .then_some(t.id.as_str())
                })
                .collect::<std::collections::BTreeSet<_>>();
            if permitted.len() != events.len() {
                let mut doc: serde_json::Value =
                    serde_json::from_slice(&payload).map_err(|e| error(e.to_string()))?;
                let terms = doc["terms"]
                    .as_array_mut()
                    .ok_or_else(|| error("missing terms".into()))?;
                terms.retain(|t| t["id"].as_str().is_some_and(|id| permitted.contains(id)));
                if terms.len() != permitted.len() {
                    return Err(error("ambiguous public declaration".into()));
                }
                // A declaration left with no public term still binds its origin's readers, so
                // it is recorded: how a frame is read never depends on which terms are public.
                // Only a document that then states nothing at all is left off the tape.
                if permitted.is_empty() && doc.get("readers").is_none() {
                    continue;
                }
                payload = serde_json::to_vec(&doc).map_err(|e| error(e.to_string()))?;
                events = crate::terms::decode_venue_terms(&payload)?;
            }
        }
        bundle.frames.push(SourceFrame {
            origin,
            channel: crate::DECLARATIONS.to_owned(),
            payload,
        });
        bundle.declarations.extend(events);
    }
    for event in crate::accounting::archived_documents(dir, &bundle.declarations)? {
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
        let channel = document_key(&source).map_err(error)?.to_owned();
        bundle.frames.push(SourceFrame {
            origin: DOCUMENT_ORIGIN.to_owned(),
            channel,
            payload,
        });
    }
    if let Some(payload) = manifest {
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
    Ok(bundle)
}

/// Whether a frame's bytes are a document of this build's public bundle, as that frame of it:
/// the build's own declarations (compiled in, [`crate::codecs::SOURCES`]) with every document
/// they cite publicly, read from the evidence beside a located `rows/sources` and held to the
/// digest each citation states, and the build's archive manifest. Never inferred from the
/// channel's name, an empty account, or a digest on the tape being read. A cited document that
/// cannot be read is a refusal, never a frame that is not public.
pub fn is_public_source(origin: &str, channel: &str, bytes: &[u8]) -> Result<bool, DecodeError> {
    type Digests =
        std::collections::BTreeMap<(String, String), std::collections::BTreeSet<Vec<u8>>>;
    static APPROVED: std::sync::OnceLock<Result<Digests, DecodeError>> = std::sync::OnceLock::new();
    let approved = APPROVED
        .get_or_init(|| {
            let dir = crate::terms::locate_sources_dir().ok_or_else(|| {
                DecodeError::new(
                    "source-bundle",
                    "venue/terms",
                    "no rows/sources with its evidence beside it to read this build's cited documents from",
                )
            })?;
            let declarations = crate::codecs::SOURCES
                .iter()
                .map(|(name, payload)| ((*name).to_owned(), payload.to_vec()))
                .collect();
            let manifest = Some(crate::codecs::ARCHIVE_MANIFEST.to_vec());
            let bundle = scoped_bundle(declarations, &dir, manifest, |_| false)?;
            let mut digests = Digests::new();
            for f in bundle.frames {
                digests
                    .entry((f.origin, f.channel))
                    .or_default()
                    .insert(view::source::sha256_digest(&f.payload).bytes().to_vec());
            }
            Ok(digests)
        })
        .as_ref()
        .map_err(Clone::clone)?;
    Ok(approved
        .get(&(origin.to_owned(), channel.to_owned()))
        .is_some_and(|hashes| hashes.contains(view::source::sha256_digest(bytes).bytes())))
}

#[cfg(test)]
mod tests {
    use super::*;
    /// A run records a term together with the documents it cites. The operating tape of
    /// 2026-12-13 was started on a declarations directory with no evidence beside it and
    /// recorded every term and none of its documents, so no pool's clearing could bind.
    #[test]
    fn a_bundle_is_every_cited_document_or_a_refusal_naming_the_one_missing() {
        let real = crate::terms::locate_sources_dir().unwrap();
        let root = std::env::temp_dir().join(format!("sa-cited-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let sources = root.join("sources");
        fs::create_dir_all(&sources).unwrap();
        fs::copy(real.join("kalshi.json"), sources.join("kalshi.json")).unwrap();
        let declared = crate::terms::load_venue_terms_dir(&sources).unwrap();
        let terms = || {
            declared.iter().filter_map(|event| {
                if let Event::VenueTermDeclared(term) = event {
                    Some(term)
                } else {
                    None
                }
            })
        };
        let cited: std::collections::BTreeSet<String> = terms()
            .flat_map(|term| term.provenance.iter().map(|citation| citation.file.clone()))
            .collect();
        // The first citation read is the first one a loader can find wanting.
        let (term, one) = terms()
            .find_map(|term| Some((term.id.clone(), term.provenance.first()?.file.clone())))
            .unwrap();
        let path = root.join("evidence").join(&one);
        let refusal = |detail: String| {
            DecodeError::new("kalshi", "venue/terms", format!("term {term} cites {one}: {detail}"))
        };
        let unread = || match fs::read(&path) {
            Ok(_) => panic!("{} is there", path.display()),
            Err(cause) => refusal(format!("{}: {cause}", path.display())),
        };
        let refused = || match load_source_bundle(&sources) {
            Ok(_) => panic!("a bundle was loaded without a document it cites"),
            Err(refused) => refused,
        };

        assert_eq!(refused(), unread());

        let evidence = real.parent().unwrap().join("evidence");
        for file in &cited {
            let to = root.join("evidence").join(file);
            fs::create_dir_all(to.parent().unwrap()).unwrap();
            fs::copy(evidence.join(file), to).unwrap();
        }
        let whole = load_source_bundle(&sources).unwrap();
        for file in &cited {
            let bytes = fs::read(evidence.join(file)).unwrap();
            assert!(whole
                .frames
                .iter()
                .any(|frame| frame.origin == DOCUMENT_ORIGIN && frame.payload == bytes));
        }

        let mut bytes = fs::read(&path).unwrap();
        bytes.push(b'\n');
        fs::write(&path, bytes).unwrap();
        assert_eq!(
            refused(),
            refusal(format!("{} is not the cited version", path.display()))
        );

        fs::remove_file(&path).unwrap();
        assert_eq!(refused(), unread());
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn account_citations_never_enter_public_bundles_or_exports() {
        let dir = crate::terms::locate_sources_dir().unwrap();
        let public = load_scoped_bundle(&dir, |_| false).unwrap();
        let private = load_source_bundle(&dir).unwrap();
        let fixture = include_bytes!(
            "../../../rows/evidence/fixtures/coinbase/account/usd_order_settlement.json"
        );
        let key = "coinbase_usd_order_settlement";
        assert!(private
            .frames
            .iter()
            .any(|f| f.channel == key && f.payload == fixture));
        assert!(!is_public_source(DOCUMENT_ORIGIN, key, fixture).expect("bundle"));
        assert!(!is_public_source(DOCUMENT_ORIGIN, "forecastex_rulebook_pdf", fixture)
            .expect("bundle"));
        assert!(!is_public_source(
            "coinbase",
            "venue/terms",
            include_bytes!("../../../rows/sources/coinbase.json")
        )
        .expect("bundle"));
        assert!(public
            .frames
            .iter()
            .any(|f| f.channel == "forecastex_rulebook_pdf"));
        assert!(public
            .frames
            .iter()
            .any(|f| f.origin == "coinbase" && f.channel == "venue/terms"));
        // The bundle read from the checkout is the one this build compiled in.
        for frame in public.frames {
            assert!(is_public_source(&frame.origin, &frame.channel, &frame.payload)
                .expect("bundle"));
            assert!(!frame
                .payload
                .windows(key.len())
                .any(|w| w == key.as_bytes()));
        }
    }
}
