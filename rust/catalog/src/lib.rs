//! System One semantic catalog wire/root library and shared tape/startup helpers.
//! Intentionally depends only on `exact`, `view`, `tape`, `intake`, and `reading` (zero
//! `proposer`, `latent`, or `desk` dependency) so strategy/proposer edits never alter
//! the `catalog` binary hash or restart `semarb-catalog.service`.

pub mod catalog;
pub mod startup;

use std::path::Path;

/// The blob read of a tape: the bytes its blob store holds under a SHA-256, for reading the
/// governing bodies a view folded from the tape keeps by digest
/// (`view::RetainedSourceDocument::is_stored`). What it reads is checked against the digest and
/// the recorded length by the reader (`view::RetainedSourceDocument::bytes`), so this reads the
/// file and nothing more.
pub fn tape_bodies(blobs: tape::blob::BlobStore) -> reading::corpus::Bodies {
    tapes_bodies(vec![blobs])
}

/// The blob read of several tapes folded into one view, in order: a body is addressed by its
/// SHA-256 alone, so the first of their blob stores that holds it gives it.
pub fn tapes_bodies(stores: Vec<tape::blob::BlobStore>) -> reading::corpus::Bodies {
    std::sync::Arc::new(move |digest: &[u8; 32]| {
        for blobs in &stores {
            let path = blobs.path_for(digest);
            match std::fs::read(&path) {
                Ok(bytes) => return Ok(bytes),
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => continue,
                Err(err) => return Err(format!("{}: {err}", path.display())),
            }
        }
        Err(format!("no blob store of the {} tapes holds it", stores.len()))
    })
}

/// Digest of the first recorded envelope, shared by catalog and strategy.
pub fn source_epoch(tape: &Path) -> Result<[u8; 32], String> {
    let first = tape::store::TapeReader::open(tape)
        .and_then(|mut reader| reader.read_next())
        .map_err(|error| error.to_string())?
        .ok_or("semantic tape has no genesis")?;
    let bytes = tape::record::encode_envelope(&first).map_err(|error| error.to_string())?;
    Ok(tape::blob::sha256_bytes(&bytes))
}
