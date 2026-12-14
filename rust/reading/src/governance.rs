//! Trainable source encoder. Checkpoint provenance belongs to the training
//! run, not to the parameters after an optimizer update. No host readback,
//! detached hidden states or task vocabulary on this path.
pub mod supervision;

use crate::encoder::{Deberta, Encoder, HIDDEN, MAX_LEN};
use burn::module::Module;
use burn::prelude::*;
use std::collections::BTreeMap;
use std::path::Path;

// classified(measured_machine): power-of-2 padding buckets up to checkpoint MAX_LEN=4096 prevent repeated CubeCL shape compilation on L4
const BUCKETS: [usize; 7] = [64, 128, 256, 512, 1024, 2048, MAX_LEN];
// classified(measured_machine): 4096-token micro-batch budget keeps 12-layer DeBERTa activation VRAM inside 24 GiB L4
const BATCH_TOKEN_BUDGET: usize = 4096;

/// One padded batch of encoded windows: `states` is `[rows, padded length, HIDDEN]`, and row `i`
/// is the window `rows[i].0` of those asked for, whose first `rows[i].1` positions are its tokens.
pub struct Padded {
    pub states: Tensor<3>,
    pub rows: Vec<(usize, usize)>,
}

#[derive(Module, Debug)]
pub struct Reader {
    encoder: Deberta,
}

impl Reader {
    pub fn load(checkpoint: &Path, device: Device) -> Result<Self, String> {
        Self::open(checkpoint, device).map(|(reader, _)| reader)
    }

    /// The reader, and the SHA-256 of the weights file it was loaded from, which the encoder
    /// computes once on load: the identity a run's lineage records for its initial weights.
    pub fn open(checkpoint: &Path, device: Device) -> Result<(Self, [u8; 32]), String> {
        let initialized = Encoder::load(checkpoint, device).map_err(|e| e.to_string())?;
        let digest = *initialized.digest();
        Ok((
            Self {
                encoder: initialized.model,
            },
            digest,
        ))
    }

    /// One output per input token, in the original order, on the module's
    /// device and graph. MAX_LEN is the verified checkpoint's attention
    /// window, not a document limit. Occurrence links can span windows.
    pub fn states(&self, ids: &[u32]) -> Result<Tensor<2>, String> {
        if ids.is_empty() {
            return Err("empty token sequence".into());
        }
        let encode = |window: &[u32]| {
            self.encoder
                .batch_states(&[window], window.len())
                .map(|x| x.reshape([window.len(), HIDDEN]))
                .map_err(|e| e.to_string())
        };
        if ids.len() <= MAX_LEN {
            return encode(ids);
        }
        Ok(Tensor::cat(windows(ids, encode)?, 0))
    }

    /// Windows of 1 to `MAX_LEN` tokens encoded together, in padded batches of fixed shapes: each
    /// batch holds windows of one length bucket, padded to it, with exact key and token padding
    /// masks, so a real token's states and gradients are those of [`Self::states`] on its window
    /// alone. A batch names the windows its rows are and how many tokens each has; the rows past a
    /// window's length are padding.
    pub fn states_padded(&self, windows: &[&[u32]]) -> Result<Vec<Padded>, String> {
        let mut by_bucket: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (window, ids) in windows.iter().enumerate() {
            if ids.is_empty() {
                return Err("empty token sequence".into());
            }
            let bucket = BUCKETS
                .iter()
                .copied()
                .find(|&cap| ids.len() <= cap)
                .ok_or("a window past the checkpoint's MAX_LEN")?;
            by_bucket.entry(bucket).or_default().push(window);
        }
        let mut batches = Vec::new();
        for (bucket_len, items) in by_bucket {
            let max_rows = (BATCH_TOKEN_BUDGET / bucket_len).max(1);
            for sub in items.chunks(max_rows) {
                let slices: Vec<&[u32]> = sub.iter().map(|&window| windows[window]).collect();
                let states = self
                    .encoder
                    .batch_states_padded(&slices, bucket_len)
                    .map_err(|e| e.to_string())?;
                batches.push(Padded {
                    states,
                    rows: sub.iter().map(|&window| (window, windows[window].len())).collect(),
                });
            }
        }
        Ok(batches)
    }

    /// Encode a batch of variable-length token sequences into contextual token states
    /// (`[len_i, HIDDEN]` per sequence in input order) on the module's device and autodiff graph.
    ///
    /// Long sequences (`> MAX_LEN`) are split into non-overlapping `MAX_LEN` windows and
    /// reassembled in order. The windows are encoded as [`Self::states_padded`] encodes them.
    pub fn states_batch(&self, sequences: &[&[u32]]) -> Result<Vec<Tensor<2>>, String> {
        let mut windows = Vec::new();
        let mut of_sequence = Vec::with_capacity(sequences.len());
        for ids in sequences {
            if ids.is_empty() {
                return Err("empty token sequence".into());
            }
            let first = windows.len();
            windows.extend(ids.chunks(MAX_LEN));
            of_sequence.push(first..windows.len());
        }
        let mut encoded: Vec<Option<Tensor<2>>> = vec![None; windows.len()];
        for batch in self.states_padded(&windows)? {
            for (row, (window, len)) in batch.rows.iter().enumerate() {
                encoded[*window] = Some(
                    batch
                        .states
                        .clone()
                        .narrow(0, row, 1)
                        .narrow(1, 0, *len)
                        .reshape([*len, HIDDEN]),
                );
            }
        }
        let mut out = Vec::with_capacity(sequences.len());
        for parts in of_sequence {
            let mut tensors = Vec::with_capacity(parts.len());
            for window in parts {
                tensors.push(encoded[window].take().ok_or("missing encoded window")?);
            }
            if tensors.len() == 1 {
                out.push(tensors.pop().ok_or("missing single window")?);
            } else {
                out.push(Tensor::cat(tensors, 0));
            }
        }
        Ok(out)
    }
}

fn windows<T>(
    ids: &[u32],
    encode: impl FnMut(&[u32]) -> Result<T, String>,
) -> Result<Vec<T>, String> {
    ids.chunks(MAX_LEN).map(encode).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn split_only_at_checkpoint_capacity_and_include_the_tail() {
        for len in [
            MAX_LEN - 1,
            MAX_LEN,
            MAX_LEN + 1,
            MAX_LEN * 2,
            MAX_LEN * 2 + 1,
        ] {
            let ids: Vec<_> = (0..u32::try_from(len).unwrap()).collect();
            let parts = windows(&ids, |x| Ok(x.to_vec())).unwrap();
            assert_eq!(parts.len(), len.div_ceil(MAX_LEN));
            assert_eq!(parts.concat(), ids);
            assert!(windows(&ids, |x| if x.last() == ids.last() {
                Err("tail".into())
            } else {
                Ok(())
            })
            .is_err());
        }
    }
}
