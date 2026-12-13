//! Trainable source encoder. Checkpoint provenance belongs to the training
//! run, not to the parameters after an optimizer update. No host readback,
//! detached hidden states or task vocabulary on this path.
pub mod supervision;

use crate::encoder::{Deberta, Encoder, HIDDEN, MAX_LEN};
use burn::module::Module;
use burn::prelude::*;
use std::path::Path;

#[derive(Module, Debug)]
pub struct Reader {
    encoder: Deberta,
}

impl Reader {
    pub fn load(checkpoint: &Path, device: Device) -> Result<Self, String> {
        let initialized = Encoder::load(checkpoint, device).map_err(|e| e.to_string())?;
        Ok(Self {
            encoder: initialized.model,
        })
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
