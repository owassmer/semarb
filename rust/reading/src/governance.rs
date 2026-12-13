//! Trainable source encoder. Checkpoint provenance belongs to the training
//! run, not to the parameters after an optimizer update. No host readback,
//! detached hidden states or task vocabulary on this path.
use crate::encoder::{Deberta, Encoder, HIDDEN};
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

    /// All contextual token states, on the module's device and graph.
    pub fn states(&self, ids: &[u32]) -> Result<Tensor<2>, String> {
        let states = self
            .encoder
            .batch_states(&[ids], ids.len())
            .map_err(|e| e.to_string())?;
        Ok(states.reshape([ids.len(), HIDDEN]))
    }
}
