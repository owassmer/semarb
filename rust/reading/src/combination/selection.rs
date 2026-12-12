//! Issuance, not execution. A collection is a domain of permitted selections,
//! never the list of legs in a contract. A quote's direction is not a leg side.
use exact::num::Q;
use exact::schema::{Side, SourceVersion};
use std::collections::{BTreeMap, BTreeSet};
use view::{Key, RfqRecord};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Ord, PartialOrd)]
pub enum Outcome {
    Yes,
    No,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Leg {
    pub market: Key,
    pub event: Option<String>,
    pub outcome: Outcome,
    /// A wire observation of YES. It does not settle NO without a payout basis.
    pub stated_yes: Option<Q>,
}

pub struct Declaration {
    pub source: SourceVersion,
    pub row: usize,
    pub parent: Key,
    pub collection: Option<String>,
    pub legs: Vec<Leg>,
    pub misses: Option<usize>,
}

impl Declaration {
    /// Extract the public semantic incidence only. The RFQ's budget, quote,
    /// creator, account, order status and hypothetical fill are not operands.
    pub fn request(record: &RfqRecord, source: SourceVersion, row: usize) -> Result<Self, String> {
        let legs = record
            .details
            .legs
            .iter()
            .map(|leg| {
                let outcome = match leg.side {
                    Some(Side::Buy) => Outcome::Yes,
                    Some(Side::Sell) => Outcome::No,
                    None => return Err("leg side not stated"),
                };
                Ok(Leg {
                    market: view::scoped_key(
                        leg.listing.as_ref().ok_or("leg lacks scoped listing")?.id(),
                    ),
                    event: leg.event_id.clone(),
                    outcome,
                    stated_yes: leg.yes_settlement_value.clone(),
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let d = Self {
            source,
            row,
            parent: view::scoped_key(record.listing.id()),
            collection: record.details.collection_id.clone(),
            legs,
            misses: record.details.allowed_leg_misses.map(usize::from),
        };
        d.validate()?;
        Ok(d)
    }
    pub fn validate(&self) -> Result<(), String> {
        if self.parent.0.is_empty() || self.parent.1.is_empty() || self.legs.is_empty() {
            return Err("empty parent name or population".into());
        }
        if self.collection.as_ref().is_some_and(String::is_empty)
            || self.misses.is_some_and(|m| m >= self.legs.len())
        {
            return Err("empty collection identity or no retained components".into());
        }
        for leg in &self.legs {
            if leg.market.0.is_empty()
                || leg.market.1.is_empty()
                || leg.market == self.parent
                || leg.event.as_ref().is_some_and(String::is_empty)
            {
                return Err("empty or self-referential component".into());
            }
            if leg.stated_yes.as_ref().is_some_and(|v| {
                v.is_negative() || v.compare(&Q::one()) == exact::num::Cmp::Greater
            }) {
                return Err("invalid normalized YES fraction".into());
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    pub minimum: usize,
    /// None means that a maximum does not apply, not an unparsed number.
    pub maximum: Option<usize>,
    pub yes_only: bool,
}
impl Limits {
    fn permits(&self, n: usize) -> bool {
        self.minimum <= n && self.maximum.is_none_or(|m| n <= m)
    }
}

/// All limits are the limits in force **at issuance**. Never use today's list
/// of eligible events to reject a historical listing. Empty optional events
/// impose no lower size constraint on a selection that does not include them.
pub struct Collection {
    pub source: SourceVersion,
    pub name: String,
    pub limits: Limits,
    pub events: BTreeMap<String, Limits>,
    pub distinct_markets: bool,
    pub one_per_event: bool,
    pub ordered: bool,
    pub misses: Option<usize>,
}

impl Collection {
    pub fn bind(&self, d: &Declaration) -> Result<(), String> {
        d.validate()?;
        if d.collection.as_ref() != Some(&self.name) || !self.limits.permits(d.legs.len()) {
            return Err("foreign collection or inadmissible size".into());
        }
        if self.misses != d.misses {
            return Err("missing or conflicting declared allowance".into());
        }
        let mut counts = BTreeMap::<&str, usize>::new();
        let mut ids = BTreeSet::new();
        for l in &d.legs {
            let event = l.event.as_deref().ok_or("event required by collection")?;
            let bounds = self
                .events
                .get(event)
                .ok_or("event outside issuance scope")?;
            if self.distinct_markets && !ids.insert(&l.market) {
                return Err("repeated component market".into());
            }
            if l.outcome == Outcome::No && (self.limits.yes_only || bounds.yes_only) {
                return Err("side excluded by event or collection".into());
            }
            *counts.entry(event).or_default() += 1;
        }
        for (event, n) in counts {
            if (self.one_per_event && n != 1) || !self.events[event].permits(n) {
                return Err("per-event multiplicity".into());
            }
        }
        Ok(())
    }
}
