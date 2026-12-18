//! The recording owns its reader edition. A different index over the same
//! source bytes cannot inherit the catalog cursor or a decision attachment.
use reading::{corpus::Bodies, semantic::live::SystemOne};
use sha2::{Digest, Sha256};
use std::{fs, io, path::{Path, PathBuf}};

pub struct Documents(Option<(PathBuf, [u8; 32])>);

impl Documents {
    pub fn at(tape: &Path) -> Result<Self, String> {
        let root = tape.join("system-one");
        match fs::symlink_metadata(&root) {
            Ok(_) => {}
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(Self(None)),
            Err(error) => return Err(format!("{}: {error}", root.display())),
        }
        // A declared but incomplete edition must never become an abstention.
        let manifest = root.join("manifest.json");
        let (digest, _) = tape::sha256::hash_file(&manifest)
            .map_err(|e| format!("{}: {e}", manifest.display()))?;
        Ok(Self(Some((manifest, digest))))
    }

    pub fn digest(&self) -> Option<[u8; 32]> {
        self.0.as_ref().map(|(_, digest)| *digest)
    }

    pub fn epoch(&self, tape: &Path) -> Result<[u8; 32], String> {
        let genesis = crate::source_epoch(tape)?;
        Ok(match self.digest() {
            None => genesis,
            Some(pin) => Sha256::new()
                .chain_update(b"semarb/system-one/documents/v2")
                .chain_update(genesis)
                .chain_update(pin)
                .finalize().into(),
        })
    }

    pub fn reader(&self, bodies: Bodies) -> Result<SystemOne, String> {
        let manifest = self.0.as_ref().map(|(path, _)| path.as_path());
        let version = match self.digest() {
            Some(id) => format!("decide/system-one/{}", reading::safetensors::hex(&id)),
            None => "decide".to_string(),
        };
        let declarations = intake::terms::declared_terms().map_err(|e| e.to_string())?;
        let codecs = intake::declared_codecs().map_err(|e| e.to_string())?;
        let mut decode = |origin: &str, channel: &str, seq: u64, payload: &[u8]| {
            codecs
                .decode(origin, channel, "", seq, payload)
                .map_err(|e| e.to_string())
        };
        let one = reading::semantic::native::open_with_witness(
            &version,
            bodies,
            manifest,
            declarations,
            &mut decode,
        )?;
        if one.document_pin() != self.digest() {
            return Err("document evidence edition changed during attachment".into());
        }
        Ok(one)
    }
}
