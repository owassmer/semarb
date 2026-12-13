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

use std::collections::{BTreeMap, BTreeSet};

pub(super) enum Batch {
    Declared,
    Joint(Vec<usize>),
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
    used: BTreeSet<usize>,
    selected: Vec<usize>,
    stack: Vec<Node>,
    exclusions: Vec<Value>,
}
enum Node {
    Branch(usize),
    With(usize),
    Undo(usize),
}
impl Family {
    pub(super) fn new(
        view: &View,
        domain: &NativeDomain,
        menu: Option<&PublicMenu>,
        transfer: bool,
        row: &mut Value,
    ) -> Result<Self, String> {
        let mut f = Self {
            declared: true,
            seeds: BTreeSet::new(),
            book: Vec::new(),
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
                .ok_or("retired portfolio book")?;
            if native.authority.cut != order.book_seq {
                return Err("retired portfolio ticket".into());
            }
            let key = (&order.origin, scoped_key(native.authority.listing.id()));
            let fresh = groups.len();
            let id = *groups.entry(key).or_insert(fresh);
            f.book.push(id);
            tickets.push(json!({"index":index,"listing":scoped_key(claim.id()),"book_group":id,"order":order}));
        }
        f.seeds.extend(menu.alternatives.iter().cloned());
        row["family"] = json!({"orders":tickets,"rule":"all nonempty subsets, at most one marketable order per canonical book", "incumbents":menu.alternatives});
        if !transfer {
            // Generated offers have no declared execution scenarios. Every
            // subset therefore lacks the same intervention premise. This is
            // not a comparison against cash and no economic bound is claimed.
            row["family"]["requires"] =
                json!("whole-basket execution and release law for every subset");
        } else if groups.len() > 1 {
            f.stack.push(Node::Branch(0));
        }
        Ok(f)
    }
    pub(super) fn next(
        &mut self,
        mut exclude: impl FnMut(&[usize], &[usize]) -> Result<Option<Value>, String>,
    ) -> Result<Option<Batch>, String> {
        if std::mem::take(&mut self.declared) {
            return Ok(Some(Batch::Declared));
        }
        while let Some(step) = self.stack.pop() {
            let mut i = match step {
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
            while i < self.book.len() && self.used.contains(&self.book[i]) {
                i += 1;
            }
            let optional = (i..self.book.len())
                .filter(|j| !self.used.contains(&self.book[*j]))
                .collect::<Vec<_>>();
            if self.selected.len() + optional.len() < 2 {
                continue;
            }
            if optional.is_empty() && self.seeds.contains(&self.selected) {
                continue;
            }
            if let Some(proof) = exclude(&self.selected, &optional)? {
                self.exclusions
                    .push(json!({"selected":self.selected,"optional":optional,"bound":proof}));
                continue;
            }
            if optional.is_empty() {
                return Ok(Some(Batch::Joint(self.selected.clone())));
            }
            self.stack.push(Node::Branch(i + 1));
            self.stack.push(Node::With(i));
        }
        Ok(None)
    }
    pub(super) fn finish(self, row: &mut Value) {
        if !self.exclusions.is_empty() {
            row["family"]["exclusions"] = json!(self.exclusions);
        }
    }
}

#[test]
fn native_nonprefix_combinations_respect_aliases_and_bounds() -> Result<(), String> {
    // Same conflict pattern as a two-sided, three-book cohort. The middle
    // side may block a prefix, never a disjoint pair outside that prefix.
    let mut f = Family {
        declared: true,
        seeds: BTreeSet::from([vec![0, 2, 4]]),
        book: vec![0, 0, 1, 1, 2, 2],
        used: BTreeSet::new(),
        selected: Vec::new(),
        stack: vec![Node::Branch(0)],
        exclusions: vec![],
    };
    let mut found = BTreeSet::new();
    while let Some(batch) = f.next(|s, _| Ok((s == [1, 2]).then(|| json!("control"))))? {
        if let Batch::Joint(indices) = batch {
            assert!(found.insert(indices));
        }
    }
    assert!(found.contains(&vec![0, 3]) && found.contains(&vec![0, 4]));
    assert_eq!(f.exclusions.len(), 1);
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
