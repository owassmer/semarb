//! Funding bounds are immutable within a published portfolio. A residual
//! changes only rows charged by armed orders. Exact kernels requiring a
//! contiguous slice share one materialization for that residual.
use exact::num::Q;
use std::{
    collections::BTreeMap,
    ops::{Deref, Index},
    sync::{Arc, OnceLock},
};

#[derive(Clone)]
pub struct Bounds {
    base: Arc<Vec<Q>>,
    overlay: Option<Arc<Overlay>>,
}

struct Overlay {
    changes: BTreeMap<usize, Q>,
    dense: OnceLock<Vec<Q>>,
}

impl From<Vec<Q>> for Bounds {
    fn from(values: Vec<Q>) -> Self {
        Self {
            base: Arc::new(values),
            overlay: None,
        }
    }
}

impl Bounds {
    pub fn revised(&self, mut changes: BTreeMap<usize, Q>) -> Result<Self, &'static str> {
        if changes.is_empty() {
            return Ok(self.clone());
        }
        if changes
            .last_key_value()
            .is_some_and(|(&i, _)| i >= self.len())
        {
            return Err("funding revision outside current matrix");
        }
        if let Some(prior) = &self.overlay {
            for (&row, bound) in &prior.changes {
                changes.entry(row).or_insert_with(|| bound.clone());
            }
        }
        Ok(Self {
            base: self.base.clone(),
            overlay: Some(Arc::new(Overlay {
                changes,
                dense: OnceLock::new(),
            })),
        })
    }

    pub fn len(&self) -> usize {
        self.base.len()
    }

    pub fn is_empty(&self) -> bool {
        self.base.is_empty()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &Q> {
        (0..self.len()).map(|i| &self[i])
    }

    pub(super) fn copy_rows(&self) -> Vec<Q> {
        self.iter().cloned().collect()
    }
}

impl Index<usize> for Bounds {
    type Output = Q;
    fn index(&self, i: usize) -> &Q {
        match self
            .overlay
            .as_ref()
            .and_then(|edits| edits.changes.get(&i))
        {
            Some(bound) => bound,
            None => &self.base[i],
        }
    }
}

impl Deref for Bounds {
    type Target = [Q];
    fn deref(&self) -> &[Q] {
        match &self.overlay {
            None => &self.base,
            Some(edits) => edits.dense.get_or_init(|| self.copy_rows()),
        }
    }
}

impl PartialEq for Bounds {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}

impl Eq for Bounds {}
