//! A child changes one bound. Keep one exact box and the path to it,
//! restoring every overwritten coordinate before visiting a sibling.
use super::{Node, Q};

enum Edit {
    Lower(usize, Q),
    Upper(usize, Q),
}

impl Edit {
    fn swap(&mut self, node: &mut Node) {
        match self {
            Self::Lower(i, value) => std::mem::swap(value, &mut node.lower[*i]),
            Self::Upper(i, value) => std::mem::swap(value, &mut node.upper[*i]),
        }
    }
}

pub struct Branches {
    pub(super) node: Node,
    root: bool,
    pending: Vec<(usize, Edit)>,
    trail: Vec<Edit>,
}

impl Branches {
    /// Depth refutations only tighten upper limits.
    pub fn caps(upper: Vec<Q>) -> Self {
        Self::new(Node {
            lower: Vec::new(),
            upper,
        })
    }

    pub(super) fn new(node: Node) -> Self {
        Self {
            node,
            root: true,
            pending: Vec::new(),
            trail: Vec::new(),
        }
    }

    pub fn upper(&self) -> &[Q] {
        &self.node.upper
    }

    pub fn push_upper(&mut self, column: usize, value: Q) {
        self.pending
            .push((self.trail.len(), Edit::Upper(column, value)));
    }

    pub(super) fn push_lower(&mut self, column: usize, value: Q) {
        self.pending
            .push((self.trail.len(), Edit::Lower(column, value)));
    }

    pub(super) fn pending(&self) -> usize {
        self.pending.len()
    }

    /// A LIFO child always shares its parent's prefix with the last visit.
    /// The stack contains only unexplored children, so the empty-stack
    /// test for a complete bound is independent of the undo journal.
    pub fn advance(&mut self) -> bool {
        if std::mem::take(&mut self.root) {
            return true;
        }
        let Some((depth, mut edit)) = self.pending.pop() else {
            return false;
        };
        debug_assert!(depth <= self.trail.len());
        while self.trail.len() > depth {
            self.trail
                .pop()
                .expect("visited branch")
                .swap(&mut self.node);
        }
        edit.swap(&mut self.node);
        self.trail.push(edit);
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_siblings_restore_repeated_coordinates_and_do_not_count_undo_as_work() {
        let mut tree = Branches::new(Node {
            lower: vec![Q::zero(), Q::zero()],
            upper: vec![Q::from_u64(10), Q::from_u64(7)],
        });
        assert!(tree.advance());
        let storage = tree.upper().as_ptr();
        tree.push_lower(0, Q::from_u64(6));
        tree.push_upper(0, Q::from_u64(5));
        assert!(tree.advance());
        tree.push_upper(1, Q::one());
        tree.push_upper(0, Q::one());
        assert!(tree.advance());
        assert!(tree.upper()[0] == Q::one());
        tree.push_lower(1, Q::from_u64(2));
        assert!(tree.advance());
        assert!(tree.node.lower[1] == Q::from_u64(2));
        assert!(tree.advance());
        assert!(tree.upper() == [Q::from_u64(5), Q::one()]);
        assert!(tree.node.lower[1].is_zero());
        assert_eq!(tree.pending(), 1);
        assert!(tree.advance());
        assert!(tree.upper() == [Q::from_u64(10), Q::from_u64(7)]);
        assert!(tree.node.lower[0] == Q::from_u64(6));
        assert_eq!(tree.pending(), 0);
        assert_eq!(storage, tree.upper().as_ptr());
        assert!(!tree.advance());
    }
}
