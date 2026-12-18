//! An interrupted solve may keep its predecessor only while all remaining
//! legs are eligible. A spend concurrent with the interruption is final.
use super::{Act, Arc, Authorization, BTreeMap, BTreeSet, Bindings, Deserialize, GrantReady, Grants};

#[derive(Deserialize)]
pub(super) struct Leg {
    client_order_id: String,
    origin: String,
    account: String,
    listing: view::Key,
    sleeve: String,
    is_short_leg: bool,
    is_buy: bool,
}

#[derive(Default)]
pub(super) struct Attribution(BTreeMap<String, Vec<Leg>>);

impl Attribution {
    pub(super) fn bind(
        entries: &BTreeMap<String, (usize, Authorization)>, acts: Vec<Act>, rows: Vec<Leg>,
    ) -> Result<Self, &'static str> {
        let mut out = Self::default();
        let quotes: BTreeSet<_> = acts.iter().filter(|a| a.kind.as_deref() == Some("RfqQuote"))
            .map(|a| a.column).collect();
        for leg in rows {
            let (_, grant) = entries.get(&leg.client_order_id).ok_or("unbound_sleeve_attribution")?;
            let prior = out.0.entry(leg.client_order_id.clone()).or_default();
            if leg.sleeve.is_empty() || leg.account.is_empty()
                || grant.pin.as_ref().is_none_or(|(origin, listing)| origin != &leg.origin || listing != &leg.listing)
                || prior.iter().any(|p| p.is_short_leg == leg.is_short_leg || p.account != leg.account)
            {
                return Err("invalid_sleeve_attribution");
            }
            prior.push(leg);
        }
        for (id, legs) in &out.0 {
            if quotes.contains(&entries[id].1.alternative) != (legs.len() == 2) {
                return Err("incomplete_sleeve_attribution");
            }
        }
        Ok(out)
    }

    /// The original request hash binds the side and the account. Validate
    /// them at preparation and again on the corresponding audited intent.
    pub(super) fn verify(&self, request: &view::OrderRequest) -> Result<(), &'static str> {
        let Some(legs) = self.0.get(&request.client_order_id) else { return Ok(()) };
        let valid = match &request.act {
            view::Act::Enter { intent, .. } => legs.len() == 1
                && legs[0].is_short_leg == intent.is_short_leg() && legs[0].is_buy == intent.is_buy(),
            view::Act::RfqQuote { .. } => legs.len() == 2,
            view::Act::Cancel { .. } => false,
        };
        if !valid || request.account.as_ref().is_some_and(|a| a != &legs[0].account) {
            return Err("decision_attribution_mismatch");
        }
        Ok(())
    }

    fn eligible(&self, id: &str, halted: &BTreeSet<String>) -> bool {
        self.0.get(id).is_some_and(|legs| legs.iter().all(|l| !halted.contains(&l.sleeve)))
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Policy {
    seq: u64,
    clients: Vec<String>,
}

pub(crate) struct Retention {
    halted: BTreeSet<String>,
    policy: Policy,
}

pub(crate) struct Serving {
    active: Arc<Bindings>,
    receipt: Arc<GrantReady>,
    spent: Vec<bool>,
    staged: Vec<Arc<Bindings>>,
}

impl Grants {
    pub(crate) fn retention(&self) -> Result<Serving, &'static str> {
        let receipt = self.receipt.as_ref().ok_or("missing_active_grant")?;
        Ok(Serving {
            active: self.bindings.clone(), receipt: receipt.clone(), spent: self.spent.clone(),
            staged: self.staged.values().map(|g| g.bindings.clone()).collect(),
        })
    }
}

impl Retention {
    pub(super) fn parse(value: &serde_json::Value) -> Result<Option<Self>, &'static str> {
        let halted: Vec<String> = serde_json::from_value(value["halted"].clone())
            .map_err(|_| "invalid_grant_retention")?;
        let policy = value.get("retained_policy");
        if halted.is_empty() && policy.is_none() {
            return Ok(None);
        }
        let unique: BTreeSet<_> = halted.iter().cloned().collect();
        if unique.len() != halted.len() || halted.is_empty() || unique.contains("") {
            return Err("invalid_halted_sleeves");
        }
        let policy: Policy = serde_json::from_value(policy.ok_or("missing_retained_policy")?.clone())
            .map_err(|_| "invalid_retained_policy")?;
        if policy.clients.is_empty() || !policy.clients.is_sorted_by(|a,b| a < b) {
            return Err("invalid_retained_clients");
        }
        Ok(Some(Self { halted: unique, policy }))
    }

    pub(crate) fn verify(&self, serving: Serving) -> Result<(), &'static str> {
        let Serving { active, receipt, spent, staged } = serving;
        if self.policy.seq != receipt.seq || &receipt.binding != active.policy()? {
            return Err("retained_activation_changed");
        }
        // The activation was an exact ready/failed partition. A client that
        // failed preparation can never appear even as an already spent id.
        let mut covered = BTreeSet::new();
        for id in &self.policy.clients {
            if receipt.failed.contains_key(id) || !active.attribution.eligible(id, &self.halted) {
                return Err("ineligible_retained_client");
            }
            covered.insert(id);
        }
        if receipt.ready.iter().any(|id| !spent[active.entries[id].0] && !covered.contains(id)) {
            return Err("incomplete_retained_grant");
        }
        if staged.iter().any(|s| s.entries.keys().any(|id| !s.attribution.eligible(id, &self.halted))) {
            return Err("ineligible_staged_grant");
        }
        Ok(())
    }
}
