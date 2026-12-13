//! Replay settlement supervision independently of the success of the
//! governing reader. A reported nominal value is a supervised observable,
//! never evidence of delivery, release time or an inactive obligation.
use super::*;
use exact::{
    schema::FixBasis,
    unit::{Denominator, Dimension},
};
use reading::{
    formula::{
        synthesis::{Source, Training, Trial},
        Clock, FlowKey,
    },
    source_text::SourceText,
};
use serde_json::{json, Value};

struct Examples {
    source: Source,
    outputs: std::collections::BTreeSet<FlowKey>,
    trials: Vec<Trial>,
    listings: Vec<Key>,
}

impl Publications<'_> {
    fn example(&self, fix: &view::PayoutFix) -> Result<(Source, FlowKey, Trial), String> {
        if fix.disputed || fix.preliminary || !matches!(fix.basis, Some(FixBasis::Nominal)) {
            return Err("requires final uncontested nominal determination".into());
        }
        let reported = fix
            .stated_underlying
            .as_ref()
            .and_then(|s| s.value.clone())
            .ok_or("no numerical issuer observation")?;
        let Mag::Small { value: seq } = fix.record else {
            return Err("invalid determination record".into());
        };
        let book = Rulebook::listing(self.view, &fix.listing).ok_or("missing declaration")?;
        let asset =
            crate::economic::quote_asset(&book.listing).ok_or("no declared settlement unit")?;
        if !matches!(fix.unit.numerator(), Dimension::Asset { asset: a } if *a == asset)
            || !matches!(
                fix.unit.denominator(),
                Denominator::Of {
                    dimension: Dimension::Count
                }
            )
        {
            return Err("incommensurate determination".into());
        }
        self.load_documents(&book)?;
        let corpus = self.corpus.borrow();
        let scope = book.close(&corpus);
        governing::applicable(&scope)?;
        if seq >= self.view.cut_u64()
            || self.sources(&book, &scope)?.iter().any(|s| s.seq >= seq)
            || book.listing.records.is_empty()
            || book
                .listing
                .records
                .iter()
                .any(|r| !matches!(r, Mag::Small { value } if *value < seq))
        {
            return Err("determination must follow the applicable declaration".into());
        }
        let layers = scope
            .documents
            .iter()
            .map(|doc| SourceText::read(doc).map_err(|e| e.to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        let source = Source::read(&layers.iter().collect::<Vec<_>>())?;
        let output = FlowKey::scheduled(
            "nominal value per contract".into(),
            scoped_key(asset.id()),
            Clock::Event("issuer stated underlying".into()),
            Clock::Event("nominal determination".into()),
        );
        let trial = Trial {
            history: Bindings::from([("issuer stated underlying".into(), reported)]),
            awards: BTreeMap::from([(output.clone(), fix.unit.quantity(&fix.value))]),
        };
        Ok((source, output, trial))
    }

    /// Cold subscriber. Rebuilding from the current cut retracts withdrawn
    /// sources, corrected fixes and disputed labels, including negatives.
    /// Only the numerical question is shared between independent sources.
    pub(crate) fn teaching(&self) -> Value {
        let index = self.lessons.get_or_init(|| self.lessons());
        let mut groups = BTreeMap::new();
        let mut rows = Vec::new();
        for (key, fix) in self.view.payout_fixes() {
            let mut row = json!({"listing":key, "inverse_refusal":index.failures.get(key)});
            match self.example(fix) {
                Err(reason) => row["excluded"] = json!(reason),
                Ok((source, output, trial)) => {
                    row["layers"] = json!(source.layer_digests());
                    let examples = groups
                        .entry(source.layer_digests().to_vec())
                        .or_insert_with(|| Examples {
                            source,
                            outputs: Default::default(),
                            trials: vec![],
                            listings: vec![],
                        });
                    examples.listings.push(key.clone());
                    examples.outputs.insert(output);
                    if !examples.trials.contains(&trial) {
                        examples.trials.push(trial);
                    }
                }
            }
            rows.push(row);
        }
        let mut training = Training::default();
        let mut programs = Vec::new();
        for example in groups.into_values() {
            let mut result =
                json!({"listings":example.listings,"observations":example.trials.len()});
            // A determination of one asset supplies no observation of
            // another. Withdraw the whole inconsistent inventory before
            // fitting either a positive or a negative example.
            if example.outputs.len() != 1 {
                result["refused"] =
                    json!("inconsistent output inventory for identical declaration");
                programs.push(result);
                continue;
            }
            let key = example.outputs.into_iter().next().expect("one output");
            match training.add(example.source, std::slice::from_ref(&key), &example.trials) {
                Err(reason) => result["refused"] = json!(reason),
                Ok(solutions) => {
                    result["exact_programs"] = json!(solutions.graphs.len());
                    let question = solutions.challenge(&[], &Bindings::new(), |a, b| {
                        match (a.get(&key), b.get(&key)) {
                            (Some(x), Some(y)) => x.sub(y).abs(),
                            _ => Q::zero(),
                        }
                    });
                    match question {
                        Ok(Some(q)) => {
                            result["separating_history"] = json!({
                            "inputs":q.history.iter().map(|(k,v)|(k,proposer::q_to_ratio_string(v))).collect::<BTreeMap<_,_>>(),
                            "gap":proposer::q_to_ratio_string(&q.value),"distinct":q.separated})
                        }
                        Ok(None) => {}
                        Err(reason) => result["separation_refusal"] = json!(reason),
                    }
                }
            }
            programs.push(result);
        }
        let student = match training
            .fit(1)
            .and_then(|model| Ok((model.classes(), model.bytes()?)))
        {
            Ok((classes, bytes)) => {
                json!({"classes":classes,"sha256":tape::blob::sha256_bytes(&bytes)})
            }
            Err(reason) => json!({"refused":reason}),
        };
        json!({"cut":self.view.cut_u64(),"determinations":rows,"programs":programs,"student":student})
    }
}
