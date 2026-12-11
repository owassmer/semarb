//! Cold reconstruction of decision randomness and pre-send native-plan commitments.
//!
//! This is an index over the permanent tape, not a second journal. It knows no financial
//! model, law, capital claim or order authority. Repeated callers share one byte stream.

use std::collections::BTreeMap;
use std::path::Path;

use crate::record::{Record, Seq};
use crate::store::TapeReader;

/// A wire transport chunk, not a cap on a draw's precision, length or rejection attempts.
pub const ENTROPY_CHUNK_BYTES: usize = 8192;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedPolicyCommitment {
    pub sequence: Seq,
    pub cut: Seq,
    pub decision_seq: Seq,
    pub decision_sha256: [u8; 32],
    pub native_bodies_sha256: [u8; 32],
}

#[derive(Default)]
pub struct DecisionCustody {
    entropy: BTreeMap<[u8; 32], (Seq, Vec<u8>)>,
    economic_cuts: BTreeMap<Seq, Seq>,
    commitments: BTreeMap<[u8; 32], RecordedPolicyCommitment>,
}

impl DecisionCustody {
    /// Read every permanent record. Market-data retention is irrelevant to this custody
    /// index; reconstructing the financial decision still requires its entire evidence cut.
    pub fn open(directory: &Path) -> Result<Self, String> {
        let mut reader = TapeReader::open_with_rolling_limit(directory, 0)
            .map_err(|error| format!("open decision custody: {error}"))?;
        let mut index = Self::default();
        while let Some(envelope) = reader.read_next()
            .map_err(|error| format!("read decision custody: {error}"))? {
            index.observe(envelope.seq, &envelope.record)?;
        }
        Ok(index)
    }

    pub fn observe(&mut self, sequence: Seq, record: &Record) -> Result<(), String> {
        match record {
            Record::EconomicDecision { cut, .. } => {
                if cut.0 > sequence.0 || self.economic_cuts.insert(sequence, *cut).is_some() {
                    return Err("economic custody record has a future cut or duplicate sequence".to_owned());
                }
            }
            Record::DecisionEntropy { cut, context_sha256, offset, bytes } => {
                if cut.0 > sequence.0 || bytes.is_empty() {
                    return Err("invalid durable entropy cut or empty block".to_owned());
                }
                let stream = self.entropy.entry(*context_sha256).or_insert((*cut, Vec::new()));
                let length = u64::try_from(stream.1.len()).map_err(|_| "entropy stream exceeds u64")?;
                if stream.0 != *cut || length != *offset {
                    return Err("durable entropy block changes its cut, overlaps or skips original bytes".to_owned());
                }
                stream.1.extend_from_slice(bytes);
            }
            Record::PolicyCommitment { cut, decision_seq, decision_sha256, native_bodies_sha256 } => {
                if decision_seq.0 >= sequence.0 || self.economic_cuts.get(decision_seq) != Some(cut) {
                    return Err("policy commitment does not reference its original economic decision".to_owned());
                }
                if self.commitments.contains_key(decision_sha256) {
                    return Err("the same economic decision has multiple custody commitments".to_owned());
                }
                self.commitments.insert(*decision_sha256, RecordedPolicyCommitment {
                    sequence, cut: *cut, decision_seq: *decision_seq,
                    decision_sha256: *decision_sha256, native_bodies_sha256: *native_bodies_sha256,
                });
            }
            Record::Began { .. } | Record::Stopped { .. } | Record::Frame { .. }
            | Record::OrderIntent { .. } | Record::OrderOutcome { .. }
            | Record::Forecast { .. } | Record::Word { .. } => {}
        }
        Ok(())
    }

    pub fn entropy(&self, cut: Seq, context: &[u8; 32]) -> Result<&[u8], String> {
        match self.entropy.get(context) {
            Some((original, bytes)) if *original == cut => Ok(bytes),
            Some(_) => Err("entropy context was already bound to another source cut".to_owned()),
            None => Ok(&[]),
        }
    }

    pub fn economic_cut(&self, sequence: Seq) -> Option<Seq> {
        self.economic_cuts.get(&sequence).copied()
    }

    pub fn commitment(&self, decision: &[u8; 32]) -> Option<&RecordedPolicyCommitment> {
        self.commitments.get(decision)
    }
}
