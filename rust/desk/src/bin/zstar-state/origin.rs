//! Before writing any segments under a same-tape resumed checkpoint, verify its settlement
//! support directly over the tape (zero `intake::ops` store dependency). The full fold verifies
//! the same chain and first correction before declaring the set complete.

use super::super::stream::{SourceMode, StepSource};
use desk::outcome::forecast::Finals;
use latent::world::Lineage;
use std::path::Path;

pub(super) struct Support {
    pub trained: u64,
    pub through: u64,
    pub prefix: [u8; 32],
    pub revised_at: Option<u64>,
}

impl Support {
    pub fn read(
        tape: &Path,
        blobs: Option<&Path>,
        mode: SourceMode,
        weights: &Lineage,
        end: Option<u64>,
    ) -> Result<Self, String> {
        let trained = weights.through.ok_or("checkpoint without cut")?;
        let mut opened = StepSource::open(tape, blobs, mode)?;
        let mut grades = Finals::default();
        let mut revised_at = None;
        let mut last = None;
        let mut next = 0u64;
        while let Some(mut stepped) = opened.source.next_step()? {
            let cut = stepped.outcome.transition.cut;
            if cut != next {
                return Err("noncontiguous checkpoint evidence".into());
            }
            if cut == trained {
                let chain = opened.source.ensure_chain(&mut stepped)?;
                if chain != weights.prefix {
                    return Err("checkpoint belongs to another evidence prefix".into());
                }
            }
            if revised_at.is_none()
                && grades
                    .advance(&opened.source.folded().view, &stepped.outcome.transition)
                    .into_iter()
                    .any(|(_, first)| first <= trained && trained < cut)
            {
                revised_at = Some(cut);
            }
            let reached_end = end == Some(cut);
            opened.source.commit(stepped)?;
            last = Some(cut);
            if reached_end {
                break;
            }
            next = cut.checked_add(1).ok_or("checkpoint evidence overflow")?;
        }
        let through = last.ok_or("empty checkpoint evidence")?;
        let prefix = opened.source.chain()?;
        if end.is_some_and(|e| e != through) || through <= trained {
            return Err("insufficient evidence after the checkpoint".into());
        }
        Ok(Self {
            trained,
            through,
            prefix,
            revised_at,
        })
    }
}
