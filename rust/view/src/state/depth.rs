//! A price-ordered ladder. The page size controls movement of resident
//! values on insertion, not the number of eligible prices or the iterator.
use super::{level_order, BookLevel, LevelOp, LevelUpdate};
use std::{cmp::Ordering, ops::Index};

// Target 4 KiB per page, allowing one vacant insertion slot on a split.
const PAGE: usize = 4096 / std::mem::size_of::<BookLevel>();

#[derive(Clone)]
pub struct DepthSide {
    pages: Vec<Vec<BookLevel>>,
    length: usize,
}

impl DepthSide {
    pub(super) fn from_wire(raw: &[BookLevel], descending: bool) -> Self {
        // Retain the last positive observation at each price. Move references
        // rather than arbitrary-precision amounts through the stable sort.
        let mut order: Vec<_> = raw.iter().rev().filter(|l| l.qty.is_positive()).collect();
        order.sort_by(|a, b| level_order(&a.price, &b.price, descending));
        order.dedup_by(|a, b| a.price == b.price);
        let pages = order
            .chunks(PAGE)
            .map(|chunk| {
                let mut page = Vec::with_capacity(chunk.len() + 1);
                page.extend(chunk.iter().copied().cloned());
                page
            })
            .collect();
        Self {
            pages,
            length: order.len(),
        }
    }

    pub fn len(&self) -> usize {
        self.length
    }
    pub fn is_empty(&self) -> bool {
        self.length == 0
    }
    pub fn first(&self) -> Option<&BookLevel> {
        self.pages.first()?.first()
    }
    pub fn last(&self) -> Option<&BookLevel> {
        self.pages.last()?.last()
    }
    pub fn iter(&self) -> std::iter::Flatten<std::slice::Iter<'_, Vec<BookLevel>>> {
        self.pages.iter().flatten()
    }
    pub fn get(&self, mut i: usize) -> Option<&BookLevel> {
        for page in &self.pages {
            if i < page.len() {
                return page.get(i);
            }
            i -= page.len();
        }
        None
    }

    pub(super) fn update(&mut self, u: &LevelUpdate, descending: bool) -> bool {
        // The last price is the upper bound in side order. No flattening
        // or cloning the outstanding depth to change an existing quantity.
        let n = self.pages.len();
        let mut k = self.pages.partition_point(|page| {
            level_order(&page[page.len() - 1].price, &u.price, descending) == Ordering::Less
        });
        if k == n && n != 0 {
            k -= 1;
        }
        let slot = match self.pages.get(k) {
            Some(page) => page.binary_search_by(|l| level_order(&l.price, &u.price, descending)),
            None => Err(0),
        };
        let qty = match (slot, u.op) {
            (Ok(i), LevelOp::AddDelta) => self.pages[k][i].qty.add(&u.qty),
            (Err(_), LevelOp::AddDelta) | (_, LevelOp::SetLevel) => u.qty.clone(),
        };
        if qty.is_negative() {
            return false;
        }
        match slot {
            Ok(i) if qty.is_zero() => {
                self.length -= 1;
                self.pages[k].remove(i);
                if self.pages[k].is_empty() {
                    self.pages.remove(k);
                } else if self.pages[k].len() <= PAGE / 2 && n > 1 {
                    let left = if k + 1 == n { k - 1 } else { k };
                    if self.pages[left].len() + self.pages[left + 1].len() <= PAGE {
                        let right = self.pages.remove(left + 1);
                        self.pages[left].extend(right);
                    }
                }
            }
            Ok(i) => self.pages[k][i].qty = qty,
            Err(i) if qty.is_positive() => {
                if n == 0 {
                    self.pages.push(Vec::new());
                }
                self.pages[k].insert(
                    i,
                    BookLevel {
                        price: u.price.clone(),
                        qty,
                    },
                );
                self.length += 1;
                if self.pages[k].len() > PAGE {
                    let right = self.pages[k].split_off(PAGE / 2);
                    self.pages.insert(k + 1, right);
                }
            }
            Err(_) => (),
        }
        true
    }
}
impl<'a> IntoIterator for &'a DepthSide {
    type Item = &'a BookLevel;
    type IntoIter = std::iter::Flatten<std::slice::Iter<'a, Vec<BookLevel>>>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
impl Index<usize> for DepthSide {
    type Output = BookLevel;
    fn index(&self, i: usize) -> &BookLevel {
        self.get(i).expect("level outside ladder")
    }
}
impl PartialEq for DepthSide {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().eq(other)
    }
}
impl Eq for DepthSide {}
impl<const N: usize> PartialEq<[BookLevel; N]> for DepthSide {
    fn eq(&self, other: &[BookLevel; N]) -> bool {
        self.len() == N && self.iter().eq(other)
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
crate::encoding::record!(DepthSide { pages, length });
