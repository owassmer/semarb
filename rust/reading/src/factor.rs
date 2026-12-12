//! A scalar coordinate shared by arbitrary claims. The index has one cut per
//! distinct strike and one incidence per occurrence. It never lists outcome
//! tuples. A point update is two searches plus the changed incidences. This
//! measures predicate activation, not amounts, executable support or wealth.
use exact::num::{Cmp, Q};
use std::cmp::Ordering;

fn compare(x: &Q, y: &Q) -> Ordering {
    match x.compare(y) {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    }
}

/// One claim's position in a shared order and its three truth values. The same
/// source may supply claims with different strictness and opposite orientation.
#[derive(Clone, Copy)]
struct Incidence {
    slot: usize,
    profile: usize,
}

pub struct Axis {
    cuts: Vec<Q>,
    // Each profile has an inverted index by strike. The number of profiles is
    // bounded by the truth functions of three cells, not by the number of legs.
    groups: Vec<Group>,
    slots: Vec<Incidence>,
}
struct Group {
    cells: [bool; 3],
    buckets: Vec<(usize, Vec<usize>)>,
}

#[derive(Clone, Copy)]
struct Rank {
    below: usize,
    through: usize,
}
impl Rank {
    fn cell(self, strike: usize) -> usize {
        if strike < self.below {
            2
        } else if strike < self.through {
            1
        } else {
            0
        }
    }
}

impl Axis {
    pub fn new(claims: impl IntoIterator<Item = (Q, [bool; 3])>) -> Result<Self, String> {
        let mut rows: Vec<_> = claims.into_iter().enumerate().collect();
        if rows.is_empty() {
            return Err("empty coordinate".into());
        }
        rows.sort_by(|(_, a), (_, b)| compare(&a.0, &b.0));
        let mut slots = vec![
            Incidence {
                slot: 0,
                profile: 0
            };
            rows.len()
        ];
        let mut cuts = Vec::new();
        let mut groups = Vec::<Group>::new();
        for (i, (k, cells)) in rows {
            if cuts.last() != Some(&k) {
                cuts.push(k);
            }
            let slot = cuts.len() - 1;
            let profile = match groups.iter().position(|g| g.cells == cells) {
                Some(p) => p,
                None => {
                    let p = groups.len();
                    groups.push(Group {
                        cells,
                        buckets: Vec::new(),
                    });
                    p
                }
            };
            let group = &mut groups[profile];
            if group.buckets.last().map(|x| x.0) != Some(slot) {
                group.buckets.push((slot, Vec::new()));
            }
            group
                .buckets
                .last_mut()
                .ok_or("missing incidence")?
                .1
                .push(i);
            slots[i] = Incidence { slot, profile };
        }
        Ok(Self {
            cuts,
            groups,
            slots,
        })
    }
    pub fn cuts(&self) -> &[Q] {
        &self.cuts
    }
    pub fn claims(&self) -> usize {
        self.slots.len()
    }
    fn rank(&self, value: &Q) -> Rank {
        match self.cuts.binary_search_by(|k| compare(k, value)) {
            Ok(i) => Rank {
                below: i,
                through: i + 1,
            },
            Err(i) => Rank {
                below: i,
                through: i,
            },
        }
    }
    pub fn at(&self, value: &Q) -> Position<'_> {
        Position {
            axis: self,
            rank: self.rank(value),
        }
    }
    pub fn changes(&self, from: &Q, to: &Q, emit: impl FnMut(usize, bool)) {
        self.delta(self.rank(from), self.rank(to), emit);
    }
    fn delta(&self, old: Rank, new: Rank, mut emit: impl FnMut(usize, bool)) {
        if old.below == new.below && old.through == new.through {
            return;
        }
        let mut bounds = [old.below, old.through, new.below, new.through];
        bounds.sort_unstable();
        for g in &self.groups {
            // Between adjacent endpoints the pair of truth values is constant.
            // An equality claim skipped over entirely must not fire, even twice.
            for pair in bounds.windows(2) {
                let start = pair[0];
                let end = pair[1];
                if start == end {
                    continue;
                }
                let now = g.cells[new.cell(start)];
                if g.cells[old.cell(start)] == now {
                    continue;
                }
                let first = g.buckets.partition_point(|p| p.0 < start);
                for (_, occurrences) in g.buckets[first..].iter().take_while(|p| p.0 < end) {
                    for &slot in occurrences {
                        emit(slot, now);
                    }
                }
            }
        }
    }
}

/// Rank tied to the immutable incidence index that defines it. Looking up a
/// selected leg is constant time; the whole ladder need not be evaluated.
pub struct Position<'a> {
    axis: &'a Axis,
    rank: Rank,
}
impl Position<'_> {
    pub fn boundaries(&self) -> (usize, usize) {
        (self.rank.below, self.rank.through)
    }
    pub fn active(&self, index: usize) -> Option<bool> {
        let i = self.axis.slots.get(index)?;
        Some(self.axis.groups[i.profile].cells[self.rank.cell(i.slot)])
    }
    pub fn update(&mut self, value: &Q, emit: impl FnMut(usize, bool)) {
        let new = self.axis.rank(value);
        self.axis.delta(self.rank, new, emit);
        self.rank = new;
    }
}
