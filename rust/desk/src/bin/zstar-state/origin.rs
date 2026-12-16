//! An example records the history features produced by one fixed coder.
//! Before writing any segments under a checkpoint, check its settlement
//! support in the archived ledger. No market ladder, text or model needs
//! to be reconstructed for this check. The full fold verifies the same
//! chain and first correction before it declares the set complete.

use desk::outcome::forecast::Finals;
use intake::ops::LedgerReader;
use latent::world::Lineage;
use std::path::Path;
use view::{Event, Folded, Op};

pub(super) struct Support {
    pub trained: u64,
    pub through: u64,
    pub prefix: [u8; 32],
    pub revised_at: Option<u64>,
}

impl Support {
    pub fn read(store: &Path, weights: &Lineage, end: Option<u64>) -> Result<Self, String> {
        let trained = weights.through.ok_or("checkpoint without cut")?;
        let mut ledger = LedgerReader::open(store).map_err(|e| e.to_string())?;
        let mut grades = Finals::default();
        let mut fold = Folded::default();
        let mut revised_at = None;
        let mut last = None;
        let mut next = 0;
        while let Some((entry, _)) = ledger.next_entry().map_err(|e| e.to_string())? {
            let t = &entry.step.transition;
            let cut = t.cut;
            if cut != next {
                return Err("noncontiguous checkpoint evidence".into());
            }
            if cut == trained && entry.chain != weights.prefix {
                return Err("checkpoint belongs to another evidence prefix".into());
            }
            if revised_at.is_none() {
                let mut touched = false;
                for op in &t.ops {
                    if matches!(
                        op,
                        Op::Apply {
                            event: Event::Determination { .. } | Event::SettlementFinalized { .. },
                            ..
                        }
                    ) {
                        fold.apply_op(cut, t.stamp, op);
                        touched = true;
                    }
                }
                if touched
                    && grades
                        .advance(&fold.view, t)
                        .into_iter()
                        .any(|(_, first)| first <= trained && trained < cut)
                {
                    revised_at = Some(cut);
                }
            }
            last = Some((cut, entry.chain));
            if end == Some(cut) {
                break;
            }
            next = cut.checked_add(1).ok_or("checkpoint evidence overflow")?;
        }
        if let Some(why) = ledger.ended() {
            return Err(format!("cannot establish checkpoint evidence: {why}"));
        }
        let (through, prefix) = last.ok_or("empty checkpoint evidence")?;
        if end.is_some_and(|end| end != through) || through <= trained {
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
