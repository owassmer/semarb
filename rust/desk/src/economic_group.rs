//! Physical shadow screen. Deliberately no score, account, or mechanism for
//! constructing an activation. Prices and conditional payouts are per leg;
//! conditional publication is never reported as a fill or a release.
use crate::economic::{
    interval::{Binder, Registration, Request},
    valuation::Frontier,
};
use exact::schema::Side;
use intake::forecast::{number, NativeDomain, PublicMenu};
use serde_json::{json, Value};
use view::{scoped_key, View};

pub(super) fn screen(
    view: &View,
    domain: &NativeDomain,
    menu: &PublicMenu,
    registration: Registration,
    clock: (u64, Option<&str>),
) -> Result<Value, String> {
    let claims = menu
        .members(domain)
        .map(|id| scoped_key(id.id()))
        .collect::<Vec<_>>();
    let frontier = Frontier::at(view)?;
    let binder = Binder::new(view, &frontier)?;
    let mut alternatives = Vec::new();
    for (index, legs) in menu.alternatives.iter().enumerate() {
        let candidate = (|| -> Result<Value, String> {
            let mut requests = Vec::new();
            let mut expected = Vec::new();
            for i in legs {
                let o = menu.orders.get(*i).ok_or("unknown public instruction")?;
                let listing = claims.get(o.claim).ok_or("foreign public claim")?.clone();
                requests.push(Request {
                    listing,
                    origin: o.origin.clone(),
                    side: if o.buy { Side::Buy } else { Side::Sell },
                    quantity: number(&o.quantity)?,
                    limit: number(&o.limit)?,
                });
                expected.push(o.book_seq);
            }
            let roster = binder.roster(&requests, registration.mode)?;
            if roster.books != expected {
                return Err("retired public book".into());
            }
            let inverse = match crate::economic::surface::unscored(
                view, &binder, &requests, &roster, registration, clock,
            ) {
                Ok(value) => value,
                Err(reason) => json!({"requires":reason}),
            };
            Ok(
                json!({"native":roster.receipt, "inverse":inverse,
                    "conditional_publication":roster.publication.map(|t|json!({"sources":t.sources,
                        "ordinary":t.ordinary.iter().map(|r|r.iter().map(proposer::q_to_ratio_string).collect::<Vec<_>>()).collect::<Vec<_>>()})),
                    "scope":"physical terms only, execution, partial fill and recovery require separate evidence"}),
            )
        })();
        let mut result = match candidate {
            Ok(v) => v,
            Err(reason) => json!({"refused":reason}),
        };
        result["index"] = json!(index);
        result["legs"] = json!(legs);
        alternatives.push(result);
    }
    Ok(Value::Array(alternatives))
}

use exact::num::Q;
use proposer::q_to_ratio_string as ratio;
use std::collections::{BTreeMap, BTreeSet};
#[path = "economic_coverage.rs"]
mod coverage;
use crate::economic::surface::ladder::{self, Ticket};

pub(in crate::economic) enum Batch {
    Declared,
    Joint(Vec<usize>, Vec<Q>),
}

/// Closed interval of positive lot counts. Arbitrary-precision integers
/// throughout: a displayed size need not fit into a machine word.
#[derive(Clone)]
pub(in crate::economic) struct Span {
    pub lo: Q,
    pub hi: Q,
    pub total: Q,
}
impl Span {
    fn all(lots: &exact::funding::LotRange) -> Self {
        Self {
            lo: lots.first.clone(),
            hi: lots.last.clone(),
            total: lots.last.clone(),
        }
    }
    fn count(&self) -> Q {
        self.hi.sub(&self.lo).add(&Q::one())
    }
    fn split(&self) -> Option<(Self, Self)> {
        if self.lo == self.hi {
            return None;
        }
        let midpoint = exact::amount::Rounding::Down.apply(
            &exact::num::PosQ::one(),
            &self
                .lo
                .add(&self.hi)
                .mul(&proposer::q_ratio_u64(1, 2).expect("positive denominator")),
        );
        Some((
            Self {
                hi: midpoint.clone(),
                ..self.clone()
            },
            Self {
                lo: midpoint.add(&Q::one()),
                ..self.clone()
            },
        ))
    }
}

/// The sealed individual orders generate all physically compatible baskets.
/// A marketable order on either side consumes its book. Two such orders on
/// opposite sides of one uncrossed canonical ladder self-cross; a duplicate
/// side splits the same ticket. Passive bids and asks can coexist. No other cohort can change
/// public incidence. Exact reservation is still repeated for every program.
pub(in crate::economic) struct Family {
    declared: bool,
    seeds: BTreeSet<Vec<usize>>,
    book: Vec<usize>,
    grid: Vec<Ticket>,
    retired: BTreeMap<usize, String>,
    bounded: Q,
    visited: Q,
    transfer: bool,
    used: BTreeSet<usize>,
    selected: Vec<usize>,
    stack: Vec<Node>,
    exclusions: Vec<Value>,
}
enum Node {
    Branch(usize),
    With(usize),
    Undo(usize),
    Refine(Vec<Span>),
}
impl Family {
    fn empty(transfer: bool, declared: bool) -> Self {
        Self {
            declared,
            seeds: BTreeSet::new(),
            book: Vec::new(),
            grid: Vec::new(),
            retired: BTreeMap::new(),
            bounded: Q::zero(),
            visited: Q::zero(),
            transfer,
            used: BTreeSet::new(),
            selected: Vec::new(),
            stack: Vec::new(),
            exclusions: Vec::new(),
        }
    }

    /// Inverse price on the same physical choice set, including the
    /// registered seeds. Every leaf or excluded box is counted once.
    pub(in crate::economic) fn all(tickets: impl Iterator<Item = (usize, Ticket)>) -> Self {
        let mut family = Self::empty(true, false);
        (family.book, family.grid) = tickets.unzip();
        if !family.book.is_empty() {
            family.stack.push(Node::Branch(0));
        }
        family
    }

    pub(super) fn new(
        view: &View,
        domain: &NativeDomain,
        registered: Option<(&PublicMenu, Registration)>,
        transfer: bool,
        row: &mut Value,
    ) -> Result<Self, String> {
        let mut f = Self::empty(transfer, true);
        let Some((menu, registration)) = registered else { return Ok(f) };
        let axes = ladder::Ladders::bind(view, domain, menu, registration)?;
        let mut tickets = Vec::with_capacity(menu.orders.len());
        for (index, order) in menu.orders.iter().enumerate() {
            let column = &axes.columns[axes.slots[index]];
            let ticket = axes.quantities(index, order)?;
            let claim = &axes.members[column.claim];
            let choice = axes.choice(index, order.buy)?;
            tickets.push(json!({"index":index,"listing":scoped_key(claim.id()),"order":order,
                "lot":ratio(&ticket.lot),"first_lot":ratio(&ticket.lots.first),"lots":ratio(&ticket.lots.last),"book_group":choice,"physical_book":column.group}));
            f.book.push(choice);
            f.grid.push(ticket);
        }
        f.seeds.extend(menu.alternatives.iter().cloned());
        for seed in &f.seeds {
            let mut seen = BTreeSet::new();
            if seed.is_empty()
                || seed.windows(2).any(|w| w[0] >= w[1])
                || seed
                    .iter()
                    .any(|i| *i >= f.book.len() || !seen.insert(f.book[*i]))
            {
                return Err("invalid native incumbent".into());
            }
        }
        row["family"] = json!({"orders":tickets,"rule":"all whole lot counts from first_lot through lots inclusive, at most one order per canonical book for a sweep or per canonical side for a passive roster", "sweep":registration.sweep,"incumbents":menu.alternatives});
        if !transfer {
            // Generated offers have no declared execution scenarios. Every
            // subset therefore lacks the same intervention premise. This is
            // not a comparison against cash and no economic bound is claimed.
            row["family"]["requires"] =
                json!("whole-basket execution and release law for every subset");
        } else if !f.book.is_empty() {
            f.stack.push(Node::Branch(0));
        }
        Ok(f)
    }
    pub(in crate::economic) fn next(
        &mut self,
        mut exclude: impl FnMut(&[usize], &[usize], &[Span]) -> Result<Option<Value>, String>,
    ) -> Result<Option<Batch>, String> {
        if std::mem::take(&mut self.declared) {
            return Ok(Some(Batch::Declared));
        }
        while let Some(step) = self.stack.pop() {
            let mut split = None;
            let mut i = match step {
                Node::Refine(boxes) => {
                    split = Some(boxes);
                    self.book.len()
                }
                Node::Undo(i) => {
                    self.selected.pop();
                    self.used.remove(&self.book[i]);
                    continue;
                }
                Node::With(i) => {
                    self.selected.push(i);
                    self.used.insert(self.book[i]);
                    self.stack.push(Node::Undo(i));
                    i + 1
                }
                Node::Branch(i) => i,
            };
            while i < self.book.len()
                && (self.retired.contains_key(&i) || self.used.contains(&self.book[i]))
            {
                i += 1;
            }
            let optional = (i..self.book.len())
                .filter(|j| !self.retired.contains_key(j) && !self.used.contains(&self.book[*j]))
                .collect::<Vec<_>>();
            let mut spans = match split {
                Some(boxes) => boxes,
                None => self
                    .selected
                    .iter()
                    .map(|&j| Span::all(&self.grid[j].lots))
                    .collect(),
            };
            let n = self.unseeded(&self.selected, &optional, &spans)?;
            if n.is_zero() {
                continue;
            }
            if let Some(proof) = exclude(&self.selected, &optional, &spans)? {
                self.bounded = self.bounded.add(&n);
                let ranges = spans
                    .iter()
                    .map(|s| [ratio(&s.lo), ratio(&s.hi)])
                    .collect::<Vec<_>>();
                self.exclusions.push(json!({"selected":self.selected,"lot_ranges":ranges,"optional":optional,"bound":proof,"covered_additional":ratio(&n)}));
                continue;
            }
            if optional.is_empty() {
                let widest = spans
                    .iter()
                    .enumerate()
                    .max_by(|(_, a), (_, b)| proposer::qmath::q_cmp(&a.count(), &b.count()));
                if let Some((j, (low, high))) =
                    widest.and_then(|(j, s)| s.split().map(|pair| (j, pair)))
                {
                    spans[j] = high;
                    self.stack.push(Node::Refine(spans.clone()));
                    spans[j] = low;
                    self.stack.push(Node::Refine(spans));
                    continue;
                }
                if n != Q::one() || spans.is_empty() {
                    return Err("non-singleton native leaf".into());
                }
                let quantities = spans
                    .iter()
                    .zip(&self.selected)
                    .map(|(s, &j)| s.lo.mul(&self.grid[j].lot))
                    .collect();
                self.visited = self.visited.add(&Q::one());
                return Ok(Some(Batch::Joint(self.selected.clone(), quantities)));
            }
            self.stack.push(Node::Branch(i + 1));
            self.stack.push(Node::With(i));
        }
        Ok(None)
    }
}

#[test]
fn native_nonprefix_combinations_respect_aliases_and_bounds() -> Result<(), String> {
    // Same conflict pattern as a two-sided, three-book cohort. The middle
    // side may block a prefix, never a disjoint pair outside that prefix.
    let mut f = Family {
        declared: true,
        seeds: BTreeSet::from([
            vec![0],
            vec![1],
            vec![2],
            vec![3],
            vec![4],
            vec![5],
            vec![0, 2, 4],
        ]),
        retired: BTreeMap::new(),
        bounded: Q::zero(),
        visited: Q::zero(),
        transfer: true,
        book: vec![0, 0, 1, 1, 2, 2],
        grid: vec![
            Ticket {
                lot: Q::one(),
                lots: exact::funding::LotRange { first: Q::one(), last: Q::one() }
            };
            6
        ],
        used: BTreeSet::new(),
        selected: Vec::new(),
        stack: vec![Node::Branch(0)],
        exclusions: vec![],
    };
    let mut found = BTreeSet::new();
    while let Some(batch) = f.next(|s, _, _| Ok((s == [1, 2]).then(|| json!("control"))))? {
        if let Batch::Joint(indices, _) = batch {
            assert!(found.insert(indices));
        }
    }
    assert!(found.contains(&vec![0, 3]) && found.contains(&vec![0, 4]));
    assert_eq!(f.exclusions.len(), 1);
    let mut row = json!({});
    f.finish(&mut row)?;
    assert_eq!(row["family"]["coverage"]["original"], "26");
    for mask in 1..64 {
        let v = (0..6)
            .filter(|&i| mask & (1 << i) != 0)
            .collect::<Vec<usize>>();
        let allowed = v.len() >= 2
            && v != [0, 2, 4]
            && !matches!(v.as_slice(), [1, 2, ..])
            && v.windows(2).all(|p| p[0] / 2 != p[1] / 2);
        assert_eq!(found.contains(&v), allowed, "{v:?}");
    }
    Ok(())
}
