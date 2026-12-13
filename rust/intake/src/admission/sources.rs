//! A decision consumes one ordered roster under one whole-action law.
//! Its tickets may also have been offered in other verified observations.
//! Those references describe the same order, not extra demand or trial mass.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Sources {
    pub tape: [u8; 32],
    pub realization: [u8; 32],
    pub program: usize,
    pub arm_tag: String,
    /// Strict physical order. The final observation licenses the whole
    /// roster. All earlier observations were known at its evidence cut.
    pub issues: Vec<Issue>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Issue {
    pub seq: u64,
    pub manifest_sha256: [u8; 32],
    pub evidence_cut: u64,
    pub before_ns: u64,
    pub tickets: Vec<Ticket>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all="snake_case", deny_unknown_fields)]
pub enum Slot {
    Menu(usize),
    Basket { tag: String, position: usize },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Ticket {
    pub slot: Slot,
    pub leg: usize,
    pub book_seq: u64,
    pub quantity: String,
    pub limit: String,
    pub buy: bool,
    pub condition: String,
    pub reduce_only: bool,
    pub listing: view::Key,
    pub canonical_listing: view::Key,
    pub origin: String,
}

impl Sources {
    pub fn law(&self) -> Result<&Issue, String> {
        self.issues.last().ok_or_else(|| "missing joint observation".into())
    }

    /// Client identity is fixed before encoding any wire; deleting, adding
    /// or reordering even a supporting citation changes the client prefix.
    pub fn prefix(&self, run: Option<u64>, word: Option<u64>, cut: u64) -> Result<String, String> {
        let bytes = serde_json::to_vec(&("economic-roster-v2", self, run, word, cut))
            .map_err(|e| e.to_string())?;
        Ok(tape::blob::digest_hex(&sha256_bytes(&bytes)))
    }

    pub(super) fn check(&self, c: &Certificate, m: &Manifest, cut: u64, key: Option<&DecisionKey>) -> Result<(),String> {
        let law = self.law()?;
        if self.tape == [0;32] || key.is_some_and(|k| k.tape != self.tape)
            || self.realization == [0;32] || self.arm_tag.is_empty()
            || law.tickets.len() != m.legs.len() || law.seq >= cut
            || self.prefix(Some(c.run_seq),Some(c.word_seq),cut)? != m.prefix {
            return Err("unbound whole-action citation".into());
        }
        let mut previous = c.run_seq;
        let mut seen = BTreeSet::new();
        for issue in &self.issues {
            if issue.seq <= previous || issue.evidence_cut > issue.seq
                || issue.evidence_cut <= c.run_seq || issue.manifest_sha256 == [0;32]
                || !seen.insert(issue.manifest_sha256) || issue.tickets.is_empty()
                || issue.before_ns < c.valid_before_wall_ns
                || (issue.seq != law.seq && issue.seq >= law.evidence_cut) {
                return Err("duplicate, late or expired forecast citation".into());
            }
            previous = issue.seq;
            let mut slots = BTreeSet::new();
            let mut last = None;
            for t in &issue.tickets {
                let j = t.leg;
                let root = law.tickets.get(j).ok_or("foreign roster leg")?;
                if last.is_some_and(|k|k>=j) || root.leg != j || !slots.insert(&t.slot)
                    || matches!(&t.slot,Slot::Basket{tag,..} if tag.is_empty())
                    || t.origin != m.legs[j].origin
                    || t.book_seq >= issue.evidence_cut
                    || t.book_seq != c.books[j]
                    || t.listing != root.listing
                    || t.buy != root.buy
                    || t.condition.is_empty()
                    || t.condition != root.condition
                    || t.reduce_only != root.reduce_only
                    || t.canonical_listing != root.canonical_listing
                    || t.quantity != root.quantity || t.limit != root.limit {
                    return Err("unbound constituent instruction".into());
                }
                last = Some(j);
            }
        }
        Ok(())
    }
}
