//! Physical receipt order and economic evidence order are distinct. Validate the
//! former against the exact follower, then visit the latter in ascending cut order.
//! No economic view is cloned, advanced past its issue, or populated from labels.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use exact::name::{Scoped, Source};
use tape::record::{encode_envelope, Envelope, Seq};
use view::{scoped_key, Key};

use super::{CheckedAssessment, Journal};
use crate::decide::ShadowAssessment;
use crate::{Desk, DeskError};
use reading::corpus::Corpus;

/// One chained commitment for an exclusive prefix, independent of physical
/// segmentation, compression, path, and whether a segment came from an archive.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Prefix([u8; 32]);

impl Prefix {
    pub(super) fn digest(&self) -> String {
        tape::blob::digest_hex(&self.0)
    }
    pub(crate) fn push(&mut self, envelope: &Envelope) -> Result<(), DeskError> {
        self.commit(&encode_envelope(envelope).map_err(DeskError::Tape)?);
        Ok(())
    }
    pub(crate) fn commit(&mut self, encoded:&[u8]) {
        let mut h = tape::sha256::Sha256::new();
        h.update(&self.0);
        h.update(encoded);
        self.0 = h.finalize();
    }
}

impl Journal {
    pub(super) fn replay_desk(&self) -> Result<Desk, String> {
        if let Some(rows)=self.desk.reader.receipts(){
            return Ok(Desk::from_reader(crate::receipts::Reader::prefix(rows,&self.dir,self.archive.as_deref(),self.desk.blob_store()),None));
        }
        match &self.archive {
            Some(path) => Desk::open_view_only_with_archive(&self.dir, path),
            None => Desk::open_view_only(&self.dir),
        }
        .map_err(|e| e.to_string())
    }

    pub(crate) fn comparison_audit(
        dir: &Path,
        blobs: PathBuf,
        archive: Option<&Path>,
    ) -> Result<Self, String> {
        let mut audit = match archive {
            Some(path) => Self::from_archive(
                dir,
                Desk::open_view_only_with_archive(dir, path).map_err(|e| e.to_string())?,
                Some(blobs),
                archive,
            )?,
            None => Self::audit(dir, Some(blobs))?,
        };
        audit.receipt_prefix = Some(Prefix::default());
        Ok(audit)
    }

    pub(crate) fn advance_comparisons(
        &mut self,
        end: u64,
        prefix: Prefix,
    ) -> Result<Vec<usize>, String> {
        let mut indices: Vec<_> = self.advance_before(end)?.collect();
        if self.receipt_prefix != Some(prefix) {
            return Err("journal and exact follower read different physical prefixes".into());
        }
        indices.sort_by_key(|&i| self.entries[i].issue.manifest.cut);
        Ok(indices)
    }
}

#[derive(Default)]
pub(crate) struct EconomicCursor {
    desk: Option<Desk>,
    prefix: Prefix,
    // A later copy can add a missing body to the same lineage revision.
    // Only a body actually available at the cited receipt qualifies.
    bodies: BTreeSet<(u64, Key, [u8; 32])>,
    records: u64,
}

impl EconomicCursor {
    pub(crate) fn records(&self) -> u64 {
        self.records
    }

    pub(super) fn advance(&mut self, audit: &Journal, index: usize) -> Result<(), String> {
        let cut = audit.binding(index)?.manifest.cut;
        if self.desk.as_ref().is_none_or(|d| d.view().cut_u64() > cut) {
            // A delayed receipt in a later batch can refer to a strictly earlier
            // cut. Reopen the original prefix; never substitute the current tail.
            let mut desk = audit.replay_desk()?;
            desk.set_blob_dir(audit.desk.blob_store().root().to_owned());
            self.desk = Some(desk);
            self.prefix = Prefix::default();
            self.bodies.clear();
        }
        let desk = self.desk.as_mut().ok_or("missing economic cursor")?;
        for expected in desk.view().cut_u64()..cut {
            let out = desk
                .step_observed(|env| self.prefix.push(env))
                .map_err(|e| e.to_string())?
                .ok_or("truncated economic prefix")?;
            if out.cut != expected {
                return Err(format!("missing economic record {expected}"));
            }
            self.records = self
                .records
                .checked_add(1)
                .ok_or("economic replay count overflow")?;
            for event in &out.events {
                if let view::Event::SourceServed { source, digest, .. } = event {
                    if desk.view().source_lineage(source).is_some_and(|line| {
                        line.revisions.iter().any(|r| {
                            r.observed_cut == expected
                                && r.has_body()
                                && r.version.digest == *digest
                        })
                    }) {
                        self.bodies.insert((
                            expected,
                            scoped_key(source.id()),
                            digest.bytes().try_into().map_err(|_| "receipt digest")?,
                        ));
                    }
                }
            }
        }
        if desk.view().cut_u64() != cut
            || desk.counts().decode_errors != 0
            || audit.entries[index].evidence_prefix != Some(self.prefix)
        {
            return Err("economic and model replay prefixes differ or are incomplete".into());
        }
        Ok(())
    }

    pub(super) fn check(
        &mut self,
        journal: &Journal,
        audit: &Journal,
        index: usize,
    ) -> Result<CheckedAssessment, String> {
        let (witness, survivors) = journal.check_history(audit, index)?;
        let current = &witness.current;
        let cut = current.manifest.cut;
        let desk = self.desk.as_ref().ok_or("missing economic cursor")?;
        for law in witness
            .history
            .iter()
            .map(|s| &s.issue)
            .chain(std::iter::once(current))
        {
            for a in law
                .manifest
                .domain
                .factors
                .iter()
                .flat_map(|f| &f.authority)
            {
                if a.seq >= cut {
                    return Err("authority outside economic prefix".into());
                }
                let id = Source::of(Scoped::of(&a.registry, &a.code));
                if !desk.view().has_inline_source_receipt(&id, &a.sha256, a.seq)
                    && !self
                        .bodies
                        .contains(&(a.seq, scoped_key(id.id()), a.sha256))
                {
                    return Err(format!("source not established at cited record {}", a.seq));
                }
            }
        }
        current.manifest.at_receipt(
            desk.view(),
            Seq(cut),
            desk.view().last_stamp().ok_or("no evidence clock")?.wall_ns,
        )?;
        Ok(CheckedAssessment {
            desk: self.desk.take().ok_or("missing economic cursor")?,
            issue: witness.current,
            survivors,
        })
    }

    /// Prefix faults abort the entire cursor. A lawful refusal (e.g. no prior
    /// settled stake) is instead part of the comparison transcript.
    pub(crate) fn with_issue<T>(
        &mut self,
        audit: &Journal,
        index: usize,
        consume: impl FnOnce(Result<(&ShadowAssessment, &Corpus), String>) -> T,
    ) -> Result<T, String> {
        self.advance(audit, index)?;
        let checked = match self.check(audit, audit, index) {
            Ok(checked) => checked,
            Err(reason) => return Ok(consume(Err(reason))),
        };
        let (desk, value) = ShadowAssessment::visit_checked(checked, consume);
        self.desk = Some(desk);
        Ok(value)
    }
}
