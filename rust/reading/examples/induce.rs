//! Independent declaration layers and outcome traces. A single invocation
//! fits OR predicts. Only the former is allowed to open the label file.
//! Here the externally supplied economic question is a one-output slice;
//! the library itself takes multiple histories, output ports and clocks.
use exact::num::{Mag, Q};
use reading::{
    corpus::Document,
    formula::{
        synthesis::{Model, Source, Training, Trial},
        Bindings, Clock, FlowKey, Grammar, Graph, Requirement, ValueExpr,
    },
    quantity::quantity,
    safetensors::hex,
    source_text::SourceText,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::{read, read_to_string, OpenOptions},
    io::{BufWriter, Write},
    path::Path,
};
fn field<'a>(x: &'a Value, k: &str) -> Result<&'a str, String> {
    x[k].as_str().ok_or_else(|| format!("missing {k}"))
}
fn number(x: &Value) -> Result<Q, String> {
    quantity(x.as_str().ok_or("numeric string required")?).ok_or("invalid rational".into())
}
fn encode(x: &Q) -> Value {
    let limbs = |v: &Mag| (0..v.limb_len()).map(|i| v.limb_at(i)).collect::<Vec<_>>();
    match x {
        Q::Zero => json!([false, [0], [1]]),
        Q::Of { size, .. } => json!([
            x.is_negative(),
            limbs(size.numer().as_mag()),
            limbs(size.denom().as_mag())
        ]),
    }
}
fn key() -> FlowKey {
    FlowKey::scheduled(
        "illustrated amount".into(),
        (b"asset".to_vec(), b"USD".to_vec()),
        Clock::Event("illustrated history".into()),
        Clock::Event("illustrated payment".into()),
    )
}
fn document(row: &Value) -> Result<Document, String> {
    let name = field(row, "layer")?;
    let bytes = read(name).map_err(|e| e.to_string())?;
    if hex(&Sha256::digest(&bytes).into()) != field(row, "digest")? {
        return Err("changed source".into());
    }
    let d = Document::field(b"declaration", name.as_bytes(), bytes.into())
        .map_err(|e| e.to_string())?;
    Ok(d)
}
fn history(x: &Value) -> Result<Bindings, String> {
    x.as_object()
        .ok_or("missing history")?
        .iter()
        .map(|(k, v)| Ok((k.clone(), number(v)?)))
        .collect()
}
fn sample(t: &Value) -> Result<Trial, String> {
    let awards = if t["amount"].is_null() {
        BTreeMap::new()
    } else {
        BTreeMap::from([(key(), number(&t["amount"])?)])
    };
    Ok(Trial {
        history: history(&t["history"])?,
        awards,
    })
}
fn write_new(name: &str) -> Result<BufWriter<std::fs::File>, String> {
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(Path::new(name))
        .map(BufWriter::new)
        .map_err(|e| e.to_string())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let [mode, corpus, artifact, parameter, report, options @ ..] = args.as_slice() else {
        return Err("fit TRAIN MODEL EPOCHS TRACE or read INPUT MODEL SHA256 TRACE".into());
    };
    let grammar = match (mode.as_str(), options) {
        ("read", [path]) => Some(Grammar::fit(&read_to_string(path)?)?),
        (_, []) => None,
        _ => return Err("only read takes an optional frozen grammar".into()),
    };
    let mut out = write_new(report)?;
    let mut training = Training::default();
    let model = match mode.as_str() {
        "fit" => None,
        "read" => {
            let bytes = read(artifact)?;
            let digest = Sha256::digest(&bytes).into();
            if hex(&digest) != *parameter {
                return Err("changed model".into());
            }
            Some(Model::install(&bytes, digest)?)
        }
        _ => return Err("unknown operation".into()),
    };
    for line in read_to_string(corpus)?.lines() {
        let row: Value = serde_json::from_str(line)?;
        let doc = document(&row)?;
        let text = SourceText::read(&doc)?;
        let src = Source::read(&[&text])?;
        let mut result =
            json!({"layer":row["layer"],"digest":row["digest"],"fields":src.field_count()});
        if let Some(m) = &model {
            if row.get("trials").is_some() {
                return Err("labels in inference".into());
            }
            if let Some(grammar) = &grammar {
                let constrained = || -> Result<_, String> {
                    let terms = grammar.extract(&text)?;
                    let g = if terms.redemption.cases.is_empty() {
                        if !terms.errors.is_empty()
                            || !terms.redemption.exceptions.is_empty()
                            || !terms.redemption.scopes.is_empty()
                        {
                            return Err("unbound payment scope".into());
                        }
                        // The illustrative query itself stipulates one amount
                        // at maturity. This is NOT an inferred contract clock.
                        Graph {
                            requirements: vec![Requirement {
                                obligation: key().obligation,
                                when: ValueExpr::Const { value: Q::one() },
                                evidence: vec![text
                                    .cite(1, 0..text.page(1).ok_or("missing page")?.len())
                                    .map_err(|e| e.to_string())?],
                            }],
                            flows: vec![],
                        }
                    } else {
                        let mut extra = Bindings::new();
                        for (k, v) in terms.lower.iter().chain(&terms.ratios) {
                            if !terms.fixed.contains_key(k)
                                && extra
                                    .insert(k.clone(), v.clone())
                                    .is_some_and(|old| old != *v)
                            {
                                return Err("conflicting illustration assumptions".into());
                            }
                        }
                        if !terms.fixed.contains_key("arrears") {
                            extra.insert("arrears".into(), Q::zero());
                        }
                        let g = terms.maturity(key(), &extra)?;
                        if g.ports().iter().any(|k| *k != "return") {
                            return Err("independent measure needed".into());
                        }
                        g
                    };
                    m.complete(&src, &[key()], &g, &[], &Bindings::new())
                };
                let mut items = vec![];
                match constrained() {
                    Ok(inquiry) => {
                        result["conflicts"] = json!(inquiry.conflicts.len());
                        result["unresolved"] = json!(inquiry.unresolved);
                        for c in inquiry.candidates {
                            let mut values = vec![];
                            for h in row["inputs"].as_array().ok_or("missing inputs")? {
                                values
                                    .push(c.graph.evaluate(&history(h)?)?.get(&key()).map(encode));
                            }
                            let (program, score) = match c.inferred {
                                Some((id, s)) => (Some(id), s),
                                None => (None, 0),
                            };
                            items.push(json!({"program":program,"score":score,"values":values}));
                        }
                    }
                    Err(e) => result["scope_error"] = json!(e),
                }
                result["candidates"] = json!(items);
                writeln!(out, "{result}")?;
                continue;
            }
            let chart = m.chart(&src, &[key()])?;
            result["unresolved"] = json!(chart.unresolved);
            let candidates = chart.predictions;
            let mut items = vec![];
            for p in candidates {
                let mut predictions = vec![];
                for h in row["inputs"].as_array().ok_or("missing inputs")? {
                    let awards = p.graph.evaluate(&history(h)?)?;
                    predictions.push(awards.get(&key()).map(encode));
                }
                items.push(json!({"program":p.program,"score":p.score,"slots":p.bindings,"values":predictions}));
            }
            result["candidates"] = json!(items);
        } else {
            let trials = row["trials"]
                .as_array()
                .ok_or("missing trials")?
                .iter()
                .map(sample)
                .collect::<Result<Vec<_>, _>>()?;
            if row["trials"]
                .as_array()
                .is_some_and(|rows| rows.iter().any(|r| r.get("amount").is_none()))
            {
                return Err("missing label is not inactivity".into());
            }
            result["examples"] = json!(trials.len());
            match training.induce(src, &trials) {
                Ok(fit) => {
                    result["consistent"] = json!(fit.graphs.len());
                    if fit.graphs.len() > 1 {
                        let difference = fit.challenge(&[], &Bindings::new(), |a, b| {
                            match (a.get(&key()), b.get(&key())) {
                                (Some(a), Some(b)) => a.sub(b).abs(),
                                _ => Q::zero(),
                            }
                        });
                        match difference {
                            Ok(Some(d)) => {
                                result["challenge"] = json!({"inputs":d.history.iter().map(|(k,q)|(k,encode(q))).collect::<BTreeMap<_,_>>(),"gap":encode(&d.value),"separates":d.separated})
                            }
                            Ok(None) => result["challenge"] = Value::Null,
                            Err(e) => result["challenge_error"] = json!(e),
                        }
                    }
                }
                Err(e) => result["refused"] = json!(e),
            }
        }
        writeln!(out, "{result}")?;
        out.flush()?;
    }
    if model.is_none() {
        let student = training.fit(parameter.parse()?)?;
        let bytes = student.bytes()?;
        let digest = Sha256::digest(&bytes).into();
        let decoded = Model::install(&bytes, digest)?;
        if decoded.bytes()? != bytes {
            return Err("unstable artifact".into());
        }
        let mut file = write_new(artifact)?;
        file.write_all(&bytes)?;
        file.flush()?;
        println!("{}", hex(&digest));
    }
    Ok(())
}
