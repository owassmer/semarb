//! Ex ante incidence of public claims. A shared name is a reason to ask a
//! joint question, never a settlement law, independence claim, or grade.
//! Keep hyperedges factored: a currency used by n instruments costs n entries,
//! not n² pair proposals. Reads never depend on a quote, fill, or account.
use exact::schema::ParamValue;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Key, Listing, View};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Listing,
    Agreement,
    Source,
    Asset,
    Quantity,
    Measurement,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Anchor {
    pub kind: Kind,
    pub key: Key,
}
impl Anchor {
    /// Membership is measured at a cut; the query is stable across cuts.
    /// Neither a model version nor a policy is implicit in this identifier.
    pub fn id(&self) -> [u8; 32] {
        let tag = match self.kind {
            Kind::Listing => 0,
            Kind::Agreement => 1,
            Kind::Source => 2,
            Kind::Asset => 3,
            Kind::Quantity => 4,
            Kind::Measurement => 5,
        };
        let mut hash = Sha256::new();
        hash.update(b"semarb/public-incidence/v1");
        hash.update([tag]);
        for field in [&self.key.0, &self.key.1] {
            hash.update(
                u64::try_from(field.len())
                    .expect("addressable name")
                    .to_le_bytes(),
            );
            hash.update(field);
        }
        hash.finalize().into()
    }
}

#[derive(Default, PartialEq, Eq)]
pub struct Domain {
    pub groups: BTreeMap<Anchor, BTreeSet<Key>>,
}

impl Domain {
    pub fn from_view(view: &View) -> Self {
        let mut domain = Self::default();
        for listing in view.resolved_listings() {
            domain.revise(None, Some(&listing));
        }
        domain
    }

    /// Consume the before/after *resolved* listing, including inherited
    /// changes. No other members of a changed group need to be rewritten.
    pub fn revise(&mut self, before: Option<&Listing>, after: Option<&Listing>) {
        for (add, listing) in [(false, before), (true, after)] {
            let Some(listing) = listing else { continue };
            let claim = scoped_key(listing.agreement.id());
            let mut link = |kind, key| self.change(Anchor { kind, key }, &claim, add);
            link(Kind::Listing, claim.clone());
            link(Kind::Source, scoped_key(listing.constituting_source.id()));
            for leg in &listing.legs {
                link(Kind::Asset, scoped_key(leg.instrument.id()));
            }
            for p in &listing.params {
                match &p.value {
                    ParamValue::Agreement { agreement } => {
                        link(Kind::Agreement, scoped_key(agreement.id()))
                    }
                    ParamValue::Asset { asset } => link(Kind::Asset, scoped_key(asset.id())),
                    ParamValue::Legs { items } => {
                        for leg in items {
                            link(Kind::Asset, scoped_key(leg.instrument.id()));
                        }
                    }
                    ParamValue::Source { source } | ParamValue::Inline { source, .. } => {
                        link(Kind::Source, scoped_key(source.id()))
                    }
                    ParamValue::Quantity { quantity } => {
                        link(Kind::Quantity, scoped_key(quantity.id()))
                    }
                    // Equal numbers, flags and times do not name a subject.
                    ParamValue::Scalar { .. }
                    | ParamValue::Instant { .. }
                    | ParamValue::Flag { .. } => {}
                }
            }
        }
    }

    /// Plumb D's existing compiled port identities without linking the
    /// learning crate to the reader or interpreting its formulas here.
    pub fn measurement(&mut self, claim: &Key, port: &str, present: bool) {
        self.change(
            Anchor {
                kind: Kind::Measurement,
                key: (b"port".to_vec(), port.as_bytes().to_vec()),
            },
            claim,
            present,
        );
    }

    fn change(&mut self, anchor: Anchor, claim: &Key, add: bool) {
        if add {
            self.groups.entry(anchor).or_default().insert(claim.clone());
        } else if let Some(set) = self.groups.get_mut(&anchor) {
            set.remove(claim);
            if set.is_empty() {
                self.groups.remove(&anchor);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn typed_and_framed() {
        let a = Anchor {
            kind: Kind::Source,
            key: (b"ab".to_vec(), b"c".to_vec()),
        };
        let b = Anchor {
            kind: Kind::Agreement,
            key: a.key.clone(),
        };
        let c = Anchor {
            kind: Kind::Source,
            key: (b"a".to_vec(), b"bc".to_vec()),
        };
        assert_ne!(a.id(), b.id());
        assert_ne!(a.id(), c.id());
        let mut d = Domain::default();
        for k in [&a.key, &c.key, &a.key] {
            d.measurement(k, "x", true);
        }
        assert_eq!(d.groups.values().next().expect("measurement").len(), 2);
        d.measurement(&a.key, "x", false);
        d.measurement(&c.key, "x", false);
        assert!(d.groups.is_empty());
    }
}
