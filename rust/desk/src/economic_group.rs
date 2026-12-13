//! Physical shadow screen. Deliberately no score, account, or mechanism for
//! constructing an activation. Prices and conditional payouts are per leg;
//! conditional publication is never reported as a fill or a release.
use crate::economic::{
    interval::{Binder, Request},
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
) -> Result<Value, String> {
    let claims = domain
        .claims()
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
            let roster = binder.bind(&requests)?;
            if roster.books != expected {
                return Err("retired public book".into());
            }
            Ok(
                json!({"native":roster.receipt,"conditional_publication":roster.publication.map(|t|json!({"sources":t.sources,"ordinary":t.ordinary.iter().map(|r|r.iter().map(proposer::q_to_ratio_string).collect::<Vec<_>>()).collect::<Vec<_>>()})),"scope":"displayed market constraints only; execution, partial fill and recovery are not established"}),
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

pub(super) enum Batch {
    Declared,
    Joint(Vec<usize>, Vec<Q>),
}

/// Closed interval of positive lot counts. Arbitrary-precision integers
/// throughout: a displayed size need not fit into a machine word.
#[derive(Clone)]
pub(super) struct Span {
    pub lo: Q,
    pub hi: Q,
    pub total: Q,
}
impl Span {
    fn all(total: &Q) -> Self {
        Self {
            lo: Q::one(),
            hi: total.clone(),
            total: total.clone(),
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

#[derive(Clone)]
struct Ticket {
    lot: Q,
    lots: Q,
}

/// The sealed individual orders generate all physically compatible baskets.
/// A marketable order on either side consumes its book. Two such orders on
/// opposite sides of one uncrossed canonical ladder self-cross; a duplicate
/// side splits the same ticket. No other cohort or private pool can change
/// public incidence. Exact reservation is still repeated for every program.
pub(super) struct Family {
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
    pub(super) fn new(
        view: &View,
        domain: &NativeDomain,
        menu: Option<&PublicMenu>,
        transfer: bool,
        sweep: bool,
        row: &mut Value,
    ) -> Result<Self, String> {
        let mut f = Self {
            declared: true,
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
        };
        let Some(menu) = menu else { return Ok(f) };
        let claims = domain.claims().collect::<Vec<_>>();
        let at = view.current_utc().ok_or("missing portfolio time")?;
        let mut groups = BTreeMap::new();
        let mut tickets = Vec::new();
        for (index, order) in menu.orders.iter().enumerate() {
            let claim = claims.get(order.claim).ok_or("unknown portfolio column")?;
            let native = view
                .execution_book(&order.origin, claim, &at)
                .ok_or("issued portfolio book missing at original cut")?;
            if native.authority.cut != order.book_seq {
                return Err("issued ticket differs from its own evidence".into());
            }
            let key = (&order.origin, scoped_key(native.authority.listing.id()));
            let fresh = groups.len();
            let id = *groups.entry(key).or_insert(fresh);
            f.book.push(id);
            let maximum = number(&order.quantity)?;
            let (lot, lots) = if sweep {
                let listing = view
                    .listing(claim)
                    .ok_or("missing issued lot declaration")?;
                let unit = crate::decide::venue_terms_at(view, &order.origin, "", &listing, &at)?
                    .least_fill;
                let count = crate::economic::opt(
                    exact::funding::least_fills(&maximum, &unit),
                    "off-grid maximum native size",
                )?;
                (unit.to_q(), count)
            } else {
                (maximum, Q::one())
            };
            if !lot.is_positive() || !lots.is_positive() {
                return Err("empty quantity range".into());
            }
            tickets.push(json!({"index":index,"listing":scoped_key(claim.id()),"book_group":id,"order":order,"lot":ratio(&lot),"lots":ratio(&lots)}));
            f.grid.push(Ticket { lot, lots });
        }
        if (0..menu.orders.len()).any(|i| menu.alternatives.get(i).is_none_or(|v| v != &[i])) {
            return Err("original ticket lacks singleton witness".into());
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
        row["family"] = json!({"orders":tickets,"rule":"all positive lot counts through each issued limit, at most one marketable order per canonical book", "sweep":sweep,"incumbents":menu.alternatives});
        if !transfer {
            // Generated offers have no declared execution scenarios. Every
            // subset therefore lacks the same intervention premise. This is
            // not a comparison against cash and no economic bound is claimed.
            row["family"]["requires"] =
                json!("whole-basket execution and release law for every subset");
        } else if groups.len() > 1 || f.grid.iter().any(|g| g.lots != Q::one()) {
            f.stack.push(Node::Branch(0));
        }
        Ok(f)
    }
    pub(super) fn next(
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
                lots: Q::one()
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
