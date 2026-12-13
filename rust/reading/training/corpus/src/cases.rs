//! Outcomes, and amendments.
//!
//! Every public determination is a worked example the world published: the declaration in force
//! when the issuer determined it (its texts, its fields, and its parents, which are the issuer's
//! own construction), and what the issuer determined each contract pays, with the underlying value
//! it states. A case is usable from the determination's receipt. A later determination of the same
//! listing (a correction, or a preliminary made final with new values) is a new case superseding
//! the earlier one, and a finalization that states no new values makes the preliminary case final
//! in a new case. A determination of a listing no public declaration on the tape preceded has no
//! case; it is counted.
//!
//! A declaration that changes is an amendment: each new version of a subject is a revision naming
//! the texts and fields that changed, usable from the new version's receipt.

use std::collections::{BTreeMap, HashMap, HashSet};

use serde::Serialize;

use crate::harvest::{Declared, Determined, Finalized};
use crate::record::{
    Case, DeclaredField, FieldChange, Families, Generator, Name, Outcome, Receipt, Revision, TextChange, Value,
};
use crate::{digest, id, Shard};

/// The first pass: the listings with a public determination, whose declarations in force the
/// second pass holds.
#[derive(Default)]
pub struct Census {
    determined: HashSet<[u8; 32]>,
}

impl Census {
    pub fn add(&mut self, e: &Determined) {
        self.determined.insert(digest(&[&e.listing.registry, &e.listing.code]));
    }
}

struct InForce {
    received: Receipt,
    texts: Vec<String>,
    fields: Vec<DeclaredField>,
    parents: Vec<Name>,
    constituting_source: Option<Name>,
}

struct LastCase {
    id: String,
    outcome: Outcome,
}

struct Version {
    received: Receipt,
    texts: BTreeMap<Name, String>,
    fields: BTreeMap<Name, Value>,
}

#[derive(Debug, Default, Serialize)]
pub struct Stats {
    pub determinations: u64,
    pub cases: u64,
    pub preliminary_cases: u64,
    pub finalized_cases: u64,
    /// Finalizations of listings with no preliminary case to make final.
    pub finalizations_without_a_preliminary_case: u64,
    /// Determinations of listings no public declaration on this tape preceded.
    pub undeclared: u64,
    pub with_stated_underlying: u64,
    /// Cases superseding a case with another label or payout.
    pub corrections: u64,
    pub labels: BTreeMap<String, u64>,
    pub by_source: BTreeMap<String, u64>,
    pub versions: u64,
    pub revisions: u64,
    pub revisions_changing_text: u64,
    pub changed_fields: BTreeMap<String, u64>,
}

/// What changed between two versions of one table, key by key.
fn changes<V: Clone + PartialEq>(before: &BTreeMap<Name, V>, after: &BTreeMap<Name, V>) -> Vec<(Name, Option<V>, Option<V>)> {
    let mut out = Vec::new();
    for (key, old) in before {
        match after.get(key) {
            Some(new) => {
                if new != old {
                    out.push((key.clone(), Some(old.clone()), Some(new.clone())));
                }
            }
            None => out.push((key.clone(), Some(old.clone()), None)),
        }
    }
    for (key, new) in after {
        if !before.contains_key(key) {
            out.push((key.clone(), None, Some(new.clone())));
        }
    }
    out
}

/// The second pass: writes every case and revision.
pub struct Book {
    generator: Generator,
    census: Census,
    in_force: HashMap<[u8; 32], InForce>,
    cases: HashMap<[u8; 32], LastCase>,
    versions: HashMap<[u8; 32], Version>,
    stats: Stats,
}

impl Book {
    pub fn new(generator: Generator, census: Census) -> Self {
        Book {
            generator,
            census,
            in_force: HashMap::new(),
            cases: HashMap::new(),
            versions: HashMap::new(),
            stats: Stats::default(),
        }
    }

    fn families(constituting_source: &Option<Name>, parents: &[Name]) -> Families {
        Families {
            sources: constituting_source.iter().cloned().collect(),
            parents: parents.to_vec(),
            construction: None,
        }
    }

    /// A declaration version, with the ids of its texts in order.
    pub fn declared(&mut self, d: &Declared, text_ids: &[String], shard: &mut Shard) -> Result<(), String> {
        self.stats.versions += 1;
        let key = digest(&[&d.subject.registry, &d.subject.code]);
        let texts: BTreeMap<Name, String> =
            d.texts.iter().zip(text_ids).map(|(t, id)| (t.parameter.clone(), id.clone())).collect();
        let fields: BTreeMap<Name, Value> = d.fields.iter().map(|f| (f.name.clone(), f.value.clone())).collect();
        if let Some(before) = self.versions.get(&key) {
            let text_changes: Vec<TextChange> = changes(&before.texts, &texts)
                .into_iter()
                .map(|(parameter, before, after)| TextChange { parameter, before, after })
                .collect();
            let field_changes: Vec<FieldChange> = changes(&before.fields, &fields)
                .into_iter()
                .map(|(name, before, after)| FieldChange { name, before, after })
                .collect();
            if !text_changes.is_empty() || !field_changes.is_empty() {
                self.stats.revisions += 1;
                if !text_changes.is_empty() {
                    self.stats.revisions_changing_text += 1;
                }
                for change in &field_changes {
                    *self.stats.changed_fields.entry(change.name.code.clone()).or_default() += 1;
                }
                shard.revisions.put(
                    "revision",
                    &Revision {
                        id: id(&[
                            "revision",
                            &d.subject.registry,
                            &d.subject.code,
                            &before.received.tape,
                            &before.received.seq.to_string(),
                            &d.received.tape,
                            &d.received.seq.to_string(),
                        ]),
                        subject: d.subject.clone(),
                        before: before.received.clone(),
                        after: d.received.clone(),
                        texts: text_changes,
                        fields: field_changes,
                        usable_from: d.received.clone(),
                        generator: self.generator.clone(),
                        families: Self::families(&d.constituting_source, &d.parents),
                    },
                )?;
            }
        }
        self.versions.insert(key, Version { received: d.received.clone(), texts, fields });
        if self.census.determined.contains(&key) {
            self.in_force.insert(
                key,
                InForce {
                    received: d.received.clone(),
                    texts: text_ids.to_vec(),
                    fields: d.fields.clone(),
                    parents: d.parents.clone(),
                    constituting_source: d.constituting_source.clone(),
                },
            );
        }
        Ok(())
    }

    fn write_case(&mut self, key: [u8; 32], listing: &Name, case_id: String, outcome: Outcome, shard: &mut Shard) -> Result<(), String> {
        let Some(force) = self.in_force.get(&key) else {
            self.stats.undeclared += 1;
            return Ok(());
        };
        let previous = self.cases.get(&key);
        if previous.is_some_and(|p| p.outcome.label != outcome.label || p.outcome.payout != outcome.payout) {
            self.stats.corrections += 1;
        }
        let source = match &force.constituting_source {
            Some(s) => format!("{} {}", s.registry, s.code),
            None => "terms".to_owned(),
        };
        *self.stats.by_source.entry(source).or_default() += 1;
        *self.stats.labels.entry(outcome.label.clone()).or_default() += 1;
        self.stats.cases += 1;
        if outcome.preliminary {
            self.stats.preliminary_cases += 1;
        }
        if outcome.stated_underlying.is_some() {
            self.stats.with_stated_underlying += 1;
        }
        shard.cases.put(
            "case",
            &Case {
                id: case_id.clone(),
                listing: listing.clone(),
                constituting_source: force.constituting_source.clone(),
                parents: force.parents.clone(),
                declared: force.received.clone(),
                texts: force.texts.clone(),
                fields: force.fields.clone(),
                outcome: outcome.clone(),
                supersedes: previous.map(|p| p.id.clone()),
                usable_from: outcome.received.clone(),
                generator: self.generator.clone(),
                families: Self::families(&force.constituting_source, &force.parents),
            },
        )?;
        self.cases.insert(key, LastCase { id: case_id, outcome });
        Ok(())
    }

    pub fn determined(&mut self, e: &Determined, shard: &mut Shard) -> Result<(), String> {
        self.stats.determinations += 1;
        let key = digest(&[&e.listing.registry, &e.listing.code]);
        let outcome = Outcome {
            label: e.label.clone(),
            payout: e.payout.clone(),
            unit: e.unit.clone(),
            basis: e.basis.clone(),
            preliminary: e.preliminary,
            stated_underlying: e.stated_underlying.clone(),
            received: e.received.clone(),
            frame: e.frame.clone(),
        };
        let case_id = id(&[
            "case",
            &e.listing.registry,
            &e.listing.code,
            &e.received.tape,
            &e.received.seq.to_string(),
            &e.label,
            &e.payout,
            if e.preliminary { "preliminary" } else { "final" },
        ]);
        self.write_case(key, &e.listing, case_id, outcome, shard)
    }

    pub fn finalized(&mut self, f: &Finalized, shard: &mut Shard) -> Result<(), String> {
        let key = digest(&[&f.listing.registry, &f.listing.code]);
        let Some(last) = self.cases.get(&key) else {
            self.stats.finalizations_without_a_preliminary_case += 1;
            return Ok(());
        };
        if !last.outcome.preliminary {
            self.stats.finalizations_without_a_preliminary_case += 1;
            return Ok(());
        }
        let mut outcome = last.outcome.clone();
        outcome.preliminary = false;
        outcome.received = f.received.clone();
        outcome.frame = f.frame.clone();
        let case_id =
            id(&["case", &f.listing.registry, &f.listing.code, &f.received.tape, &f.received.seq.to_string(), "finalized"]);
        self.stats.finalized_cases += 1;
        self.write_case(key, &f.listing, case_id, outcome, shard)
    }

    pub fn finish(self) -> Stats {
        self.stats
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::path::Path;

    use crate::harvest::{Declared, Determined, Finalized, Item, TextParam};
    use crate::record::{DeclaredField, Dimension, Frame, Name, Receipt, Stated, Unit, Value};

    fn name(registry: &str, code: &str) -> Name {
        Name { registry: registry.to_owned(), code: code.to_owned() }
    }

    fn receipt(seq: u64) -> Receipt {
        Receipt { cut_ns: seq, tape: "t".to_owned(), seq, wall_ns: seq }
    }

    fn frame() -> Frame {
        Frame { origin: "kalshi".to_owned(), channel: "rest/markets".to_owned() }
    }

    fn declared(ticker: &str, close_ns: &str, seq: u64) -> Item {
        Item::Declared(Declared {
            subject: name("kalshi market", ticker),
            constituting_source: Some(name("kalshi", "rulebook")),
            received: receipt(seq),
            frame: frame(),
            texts: vec![TextParam {
                parameter: name("term", "rules_primary"),
                source: name("kalshi rules_primary", ticker),
                text: "If the index is above 100 at the close, then the market resolves to Yes.".to_owned(),
            }],
            fields: vec![
                DeclaredField { name: name("term", "floor_strike"), value: Value::Number { exact: "100".to_owned() } },
                DeclaredField { name: name("term", "close_time"), value: Value::Instant { utc_ns: close_ns.to_owned() } },
            ],
            parents: vec![name("kalshi event", "E")],
            legs: Vec::new(),
        })
    }

    fn usd() -> Unit {
        Unit {
            numerator: Dimension::Asset { asset: name("asset", "USD") },
            denominator: None,
            scale: "1".to_owned(),
        }
    }

    fn determined(ticker: &str, label: &str, payout: &str, preliminary: bool, seq: u64) -> Item {
        Item::Determined(Determined {
            listing: name("kalshi market", ticker),
            label: label.to_owned(),
            payout: payout.to_owned(),
            unit: usd(),
            basis: None,
            preliminary,
            stated_underlying: Some(Stated { text: "101.5".to_owned(), exact: Some("203/2".to_owned()) }),
            received: receipt(seq),
            frame: frame(),
        })
    }

    fn lines(path: &Path) -> Vec<serde_json::Value> {
        std::fs::read_to_string(path)
            .expect("read")
            .lines()
            .map(|l| serde_json::from_str(l).expect("json"))
            .collect()
    }

    /// Spool these items, build a shard from the spool, check it whole, and read it back.
    fn built(tag: &str, items: &[Item]) -> (std::path::PathBuf, BTreeMap<&'static str, Vec<serde_json::Value>>, serde_json::Value) {
        let root = std::env::temp_dir().join(format!("corpus-cases-{}-{tag}", std::process::id()));
        if root.exists() {
            std::fs::remove_dir_all(&root).expect("clear");
        }
        let spool = root.join("spool");
        let shard = root.join("shard");
        crate::spool::write_items(items, "t", &spool).expect("spool");
        let blobs = root.join("blobs");
        std::fs::create_dir_all(&blobs).expect("blobs");
        let manifest = crate::build(&[spool.clone()], &blobs, &shard).expect("build");
        crate::check::check(&shard).expect("the shard holds what it claims");
        let records = crate::KINDS.iter().map(|kind| (*kind, lines(&shard.join(format!("{kind}.jsonl"))))).collect();
        (root, records, manifest)
    }

    #[test]
    fn a_determination_is_a_case_of_the_declaration_in_force_and_finalizing_it_supersedes_it() {
        let close = "1797000000000000000";
        let (root, m, manifest) = built(
            "final",
            &[
                declared("A", close, 1),
                determined("A", "yes", "1", true, 2),
                Item::Finalized(Finalized { listing: name("kalshi market", "A"), received: receipt(3), frame: frame() }),
            ],
        );
        let cases = &m["cases"];
        assert_eq!(cases.len(), 2);
        assert_eq!(cases[0]["outcome"]["preliminary"], true);
        assert_eq!(cases[0]["usable_from"]["seq"], 2);
        assert_eq!(cases[0]["declared"]["seq"], 1);
        assert_eq!(cases[0]["outcome"]["stated_underlying"]["exact"], "203/2");
        assert_eq!(cases[1]["outcome"]["preliminary"], false);
        assert_eq!(cases[1]["usable_from"]["seq"], 3);
        assert_eq!(cases[1]["supersedes"], cases[0]["id"]);
        let text = &m["texts"][0];
        assert_eq!(cases[0]["texts"][0], text["id"]);
        assert_eq!(manifest["cases"]["finalized_cases"], 1);
        std::fs::remove_dir_all(root).expect("clean");
    }

    #[test]
    fn an_amendment_is_a_revision_and_a_determination_with_no_declaration_is_no_case() {
        let (root, m, manifest) = built(
            "revision",
            &[
                declared("A", "1797000000000000000", 1),
                declared("A", "1797003600000000000", 2),
                determined("B", "no", "0", false, 3),
            ],
        );
        let revisions = &m["revisions"];
        assert_eq!(revisions.len(), 1);
        assert_eq!(revisions[0]["fields"][0]["name"]["code"], "close_time");
        assert_eq!(revisions[0]["fields"][0]["before"]["utc_ns"], "1797000000000000000");
        assert_eq!(revisions[0]["fields"][0]["after"]["utc_ns"], "1797003600000000000");
        assert_eq!(revisions[0]["texts"].as_array().map(Vec::len), Some(0), "the rule's bytes did not change");
        assert!(m["cases"].is_empty());
        assert_eq!(manifest["cases"]["undeclared"], 1);
        assert_eq!(m["texts"].len(), 1, "one edition of the rule, whatever number of versions carry it");
        std::fs::remove_dir_all(root).expect("clean");
    }

    fn on(tape: &str, seq: u64, cut_ns: u64) -> Receipt {
        Receipt { cut_ns, tape: tape.to_owned(), seq, wall_ns: cut_ns }
    }

    fn moved(mut item: Item, at: Receipt) -> Item {
        *item.received_mut() = at;
        item
    }

    #[test]
    fn a_listing_declared_on_one_tape_and_determined_on_the_next_is_one_case() {
        let root = std::env::temp_dir().join(format!("corpus-cases-{}-tapes", std::process::id()));
        if root.exists() {
            std::fs::remove_dir_all(&root).expect("clear");
        }
        let close = "1797000000000000000";
        let a = vec![moved(declared("A", close, 1), on("a", 1, 10))];
        let b = vec![
            moved(declared("A", close, 1), on("b", 7, 15)),
            moved(determined("A", "yes", "1", false, 2), on("b", 8, 20)),
        ];
        let (spool_a, spool_b) = (root.join("spool-a"), root.join("spool-b"));
        crate::spool::write_items(&a, "a", &spool_a).expect("spool a");
        crate::spool::write_items(&b, "b", &spool_b).expect("spool b");
        let blobs = root.join("blobs");
        std::fs::create_dir_all(&blobs).expect("blobs");
        let shard = root.join("shard");
        let manifest = crate::build(&[spool_b.clone(), spool_a.clone()], &blobs, &shard).expect("build");
        crate::check::check(&shard).expect("the shard holds what it claims");
        let cases = lines(&shard.join("cases.jsonl"));
        assert_eq!(cases.len(), 1, "the declaration on tape a is in force when tape b records the determination");
        assert_eq!(cases[0]["declared"]["tape"], "a");
        assert_eq!(cases[0]["usable_from"]["tape"], "b");
        assert_eq!(cases[0]["usable_from"]["cut_ns"], 20);
        assert_eq!(manifest["repeats_across_tapes"]["declared"], 1);
        assert_eq!(manifest["tapes"].as_array().map(Vec::len), Some(2));
        assert!(lines(&shard.join("revisions.jsonl")).is_empty(), "a repeat on another tape is no amendment");
        assert!(
            crate::build(&[spool_a.clone(), spool_a.clone()], &blobs, &root.join("twice")).is_err(),
            "two spools of one tape"
        );
        std::fs::remove_dir_all(root).expect("clean");
    }

    #[test]
    fn a_spool_refuses_items_off_its_tape_or_its_cut_clock() {
        let root = std::env::temp_dir().join(format!("corpus-cases-{}-order", std::process::id()));
        if root.exists() {
            std::fs::remove_dir_all(&root).expect("clear");
        }
        let close = "1797000000000000000";
        let back = vec![moved(declared("A", close, 1), on("t", 2, 20)), moved(declared("B", close, 1), on("t", 3, 19))];
        assert!(crate::spool::write_items(&back, "t", &root.join("back")).is_err(), "the cut clock went back");
        let early = moved(declared("A", close, 1), Receipt { cut_ns: 5, tape: "t".to_owned(), seq: 1, wall_ns: 6 });
        assert!(crate::spool::write_items(&[early], "t", &root.join("early")).is_err(), "cut before it was stamped");
        let other = vec![moved(declared("A", close, 1), on("u", 1, 10))];
        assert!(crate::spool::write_items(&other, "t", &root.join("other")).is_err(), "an item of another tape");
        std::fs::remove_dir_all(root).expect("clean");
    }
}
