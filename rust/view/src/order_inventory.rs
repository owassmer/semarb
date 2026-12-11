//! Native current-order inventory, distinct from historical terminal order statements and
//! local submissions whose exchange acknowledgement may still be uncertain.

use exact::schema::SourceVersion;

use crate::{Stamp, VenueTermRule, View};

/// An original order row and the native account coordinate named by that row.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderInventoryMember {
    pub account: String,
    pub order_id: String,
    pub source_cut: u64,
}

/// A completed publisher-scoped traversal. The interval is retained: multiple HTTP pages
/// are not silently promoted to a single atomic account observation.
#[derive(Clone, PartialEq, Eq)]
pub struct NativeOrderInventory {
    pub id: String,
    pub channel: String,
    pub path: String,
    pub first_page_cut: u64,
    pub first_page_stamp: Stamp,
    pub source_cut: u64,
    pub source_stamp: Stamp,
    pub members: Vec<OrderInventoryMember>,
    pub sources: Vec<SourceVersion>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct OrderInventoryRecord {
    pub inventory: NativeOrderInventory,
    pub received_cut: u64,
    pub received_stamp: Stamp,
}

impl View {
    pub fn order_inventories(&self, origin: &str, account: &str) -> &[OrderInventoryRecord] {
        match self
            .account_order_inventories
            .get(&(origin.to_owned(), account.to_owned()))
        {
            Some(records) => records,
            None => &[],
        }
    }

    /// The source's exact single-page observation. Complete multipage inventories remain
    /// available above, but need their own consistent-snapshot or intervening-update law
    /// before a caller can use absence as an atomic initial-state fact.
    pub fn order_inventory_at(
        &self,
        origin: &str,
        account: &str,
        cut: u64,
    ) -> Option<&NativeOrderInventory> {
        let records: Vec<_> = self
            .order_inventories(origin, account)
            .iter()
            .filter(|record| record.inventory.source_cut == cut)
            .collect();
        let first = records.first()?;
        let inventory = &first.inventory;
        if records.iter().any(|record| record.inventory != *inventory)
            || inventory.first_page_cut != cut
            || inventory.first_page_stamp != inventory.source_stamp
            || inventory.id.is_empty()
            || inventory.sources.is_empty()
            || inventory
                .sources
                .iter()
                .any(|source| !self.has_retained_source(source))
            || inventory
                .members
                .iter()
                .any(|member| member.order_id.is_empty() || member.source_cut != cut)
        {
            return None;
        }
        let at = crate::terms::utc_from_wall_ns(inventory.source_stamp.wall_ns);
        let mut declarations = self.venue_terms().values().filter(|term| {
            term.origin == origin
                && crate::terms::is_term_active_at(term, &at)
                && matches!(&term.rule, VenueTermRule::CashHistoryStreams(spec)
                    if spec.order_inventory_stream.as_deref() == Some(inventory.channel.as_str())
                        && spec.order_inventory_path.as_deref() == Some(inventory.path.as_str()))
        });
        let declaration = declarations.next()?;
        if declarations.next().is_some() {
            return None;
        }
        let governing = self.retained_governing_source(declaration)?;
        if !inventory.sources.contains(&governing) {
            return None;
        }
        let mut members = std::collections::BTreeSet::new();
        if inventory
            .members
            .iter()
            .any(|member| !members.insert((&member.account, &member.order_id)))
        {
            return None;
        }
        Some(inventory)
    }
}
