//! Blind replay: only declarations, complete publication layers and strike inputs.
//! The grader runs separately. No prices, outcomes, selected amounts or projection
//! labels in the challenge. Every prediction is addressable and reproducible.
use exact::num::{Mag, Q};
use reading::{
    corpus::Document,
    induction::Parser,
    measurement::{
        calendar::Calendar,
        column::Columns,
        link::{exercise, quantity, Aligner, Definition, Reduction},
        projection::{Alternative, Factor},
        separation::{partition, Test},
    },
    program::Program,
    safetensors::hex,
    source_text::{PassageText, SourceText},
};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    fs::{read_to_string, File},
    io::{BufRead, BufReader, BufWriter, Write},
    path::Path,
    sync::Arc,
    time::Instant,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn string<'a>(x: &'a Value, k: &str) -> Result<&'a str> {
    Ok(x[k]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("missing {k}"))?)
}
fn doc(row: &Value) -> Result<Document> {
    let d = Document::field(
        string(row, "registry")?.as_bytes(),
        string(row, "source")?.as_bytes(),
        Arc::from(string(row, "text")?.as_bytes()),
    )?;
    if d.version().digest.lower_hex() != string(row, "sha256")?.as_bytes() {
        return Err("layer digest mismatch".into());
    }
    Ok(d)
}
fn rational(x: &Q) -> Value {
    let limbs = |m: &Mag| (0..m.limb_len()).map(|i| m.limb_at(i)).collect::<Vec<_>>();
    match x {
        Q::Zero => json!([false, [0], [1]]),
        Q::Of { size, .. } => json!([
            x.is_negative(),
            limbs(size.numer().as_mag()),
            limbs(size.denom().as_mag())
        ]),
    }
}
fn locate(source: &SourceText<'_>, span: &PassageText) -> Result<Value> {
    let page = source.page(1).ok_or("no page")?;
    let range = source.relative_range(&source.cite(1, 0..page.len())?, span)?;
    Ok(json!([range.start, range.end, source.text_at(span)?]))
}
struct Read {
    doc: Document,
    programs: Vec<Program>,
    definition: Definition,
    links: Vec<String>,
}
struct Table {
    doc: Document,
    index: Columns,
    url: String,
}
fn compile(parser: &Parser, model: &Aligner, row: &Value) -> Result<Read> {
    let doc = doc(row)?;
    let body = SourceText::read(&doc)?;
    let [a, b] = serde_json::from_value::<[usize; 2]>(row["question"].clone())?;
    let question = body.cite(1, a..b)?;
    let all = body.cite(1, 0..doc.bytes().len())?;
    let programs = parser.compile(&body, &question)?.programs;
    let definition = model.define(&body, &question, [(&body, &all)])?;
    Ok(Read {
        doc,
        programs,
        definition,
        links: serde_json::from_value(row["links"].clone())?,
    })
}

fn run(model: &Aligner, read: &Read, row: &Value, table: &Table) -> Result<Value> {
    let publication = doc(row)?;
    let layer = SourceText::read(&publication)?;
    let passage = layer.cite(1, 0..publication.bytes().len())?;
    let start = Instant::now();
    let chart = model.read(&read.definition, &layer, &passage)?;
    let read_us = start.elapsed().as_micros();
    let terms = SourceText::read(&read.doc)?;
    let mut selected = Vec::new();
    for (site, _) in &chart.sites {
        if site.winners().any(|k| k != 0) {
            selected.push(json!([locate(&layer, &site.cite)?, site.scores]));
        }
    }
    let mut operations = Vec::new();
    for (op, cites) in read.definition.operations() {
        for site in cites {
            operations.push(json!([format!("{op:?}"), locate(&terms, site)?]));
        }
    }
    let mut response = json!({"numeric_sites":chart.sites.len(),"operations":operations,"selected":selected,"read_us":read_us});
    let predicted = match read.definition.predictions(&chart) {
        Ok(p) => p,
        Err(e) => {
            response["error"] = json!(e);
            return Ok(response);
        }
    };
    let mut hypotheses = Vec::new();
    let table_text = SourceText::read(&table.doc)?;
    let all = terms.cite(1, 0..read.doc.bytes().len())?;
    let references = if read.links.contains(&table.url) {
        table.index.references(&terms, &all)?
    } else {
        vec![]
    };
    let candidates = read.definition.candidates(&chart)?;
    let mut alternatives = candidates.iter().map(Alternative::from).collect::<Vec<_>>();
    for reference in &references {
        let [day] = serde_json::from_value::<[u64; 1]>(row["printed"].clone())?;
        alternatives.extend(Alternative::column(
            &read.definition,
            reference,
            day,
            &table_text,
        )?);
    }
    for fix in &predicted {
        let mut linked = Vec::new();
        let mut by_meeting_day = Vec::new();
        for reference in &references {
            let [day] = serde_json::from_value::<[u64; 1]>(row["printed"].clone())?;
            let op = fix.operation.ok_or("unresolved table projection")?;
            let at = |date| -> Result<(Value, Q)> {
                let [entry] = reference.latest_at(date)? else {
                    return Err("competing dated records".into());
                };
                let x = entry.reduce(&table_text, op)?;
                Ok((
                    json!({"date":entry.date,"year":locate(&table_text,&entry.year)?,"header":locate(&table_text,&entry.header)?,"row":locate(&table_text,&entry.row)?,"cell":locate(&table_text,&entry.cell)?,"value":rational(&x)}),
                    x,
                ))
            };
            let (meeting, y) = at(row["date"].as_u64().ok_or("date")?)?;
            by_meeting_day.push(y);
            linked.push(json!({"reference":locate(&terms,&reference.occurrence)?,"effective":at(day)?.0,"meeting":meeting}));
        }
        for program in &read.programs {
            let mut strikes = Vec::new();
            for input in row["strikes"].as_array().ok_or("no strikes")? {
                let k =
                    quantity(input.as_str().ok_or("strike literal")?).ok_or("invalid strike")?;
                let activated = fix.evaluate(program, &k)?;
                let mut record = json!({"strike":input,"activated":activated});
                if let [prior] = by_meeting_day.as_slice() {
                    record["by_meeting_day"] = json!(exercise(program, prior, &k)?);
                }
                if let Some((a, b)) = fix.interval {
                    let points = [Reduction::Least, Reduction::Mean, Reduction::Greatest]
                        .map(|op| op.apply(a, b));
                    let tests = points.each_ref().map(|point| Test {
                        program,
                        point,
                        threshold: &k,
                    });
                    let cells = partition(&tests)?;
                    record["translations"] = json!(cells
                        .iter()
                        .map(|cell| json!([
                            rational(&cell.offset),
                            cell.boundary,
                            cell.activations
                        ]))
                        .collect::<Vec<_>>());
                }
                strikes.push(record);
            }
            let evidence = fix
                .evidence
                .iter()
                .map(|site| {
                    if site.original().version == *read.doc.version() {
                        locate(&terms, site)
                    } else {
                        locate(&layer, site)
                    }
                })
                .collect::<Result<Vec<_>>>()?;
            hypotheses.push(json!({"tables":linked,"score":fix.score,"evidence":evidence,"value":rational(&fix.value),"operation":fix.operation.map(|op|format!("{op:?}")),"strikes":strikes}));
        }
    }
    let declared = row["issuance"]
        .as_array()
        .ok_or("missing issues")?
        .iter()
        .map(|issue| -> Result<Document> {
            let registry = serde_json::to_vec(&(
                "strike",
                read.doc.version().source.id().code(),
                string(issue, "sha256")?,
                issue["row"].as_u64().ok_or("field address")?,
            ))?;
            Ok(Document::field(
                &registry,
                string(issue, "id")?.as_bytes(),
                Arc::from(string(issue, "strike")?.as_bytes()),
            )?)
        })
        .collect::<Result<Vec<_>>>()?;
    let factor = Factor::compile(
        model.digest(),
        &read.programs,
        &declared,
        &alternatives,
        &[read.doc.version(), publication.version()],
    )?;
    let incidence = factor.incidence_bytes()?;
    response["incidence"] = serde_json::from_slice(&incidence)?;
    let mut deltas = Vec::new();
    for axis in factor.axes().values() {
        let mut values = factor.values().values();
        let mut previous = axis.at(values.next().ok_or("no observations")?);
        let mut changed = vec![None; axis.claims()];
        for value in values {
            let before: Vec<_> = (0..axis.claims()).map(|i| previous.active(i)).collect();
            changed.fill(None);
            let t = Instant::now();
            previous.update(value, |slot, new| {
                assert!(changed[slot].replace(new).is_none())
            });
            let nanos = t.elapsed().as_nanos();
            for (i, &old) in before.iter().enumerate() {
                let after = previous.active(i);
                if after != changed[i].or(old) || changed[i] == old {
                    return Err("incorrect delta".into());
                }
            }
            deltas.push((nanos, changed.iter().flatten().count()));
        }
    }
    response["replay_updates"] = json!(deltas);
    // Cold equivalence oracle only. An online consumer can query the index directly.
    let decision = factor.decision()?;
    response["candidates"] = json!(alternatives.len());
    response["assignments"] = json!(decision.assignments().len());
    response["decision"] = serde_json::from_slice(decision.bytes())?;
    response["decision_id"] = json!(hex(&decision.digest()));
    response["hypotheses"] = json!(hypotheses);
    Ok(response)
}
fn main() -> Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let [checkpoint, head, panel, destination] = args.as_slice() else {
        return Err("definitions CHECKPOINT HEAD PANEL OUTPUT".into());
    };
    let base = Path::new(panel);
    let parser = Parser::local(
        Path::new(checkpoint),
        &Path::new(head).join("clause.safetensors"),
    )?;
    let model = Aligner::fit(
        *parser.digest(),
        &read_to_string(base.join("training.jsonl"))?,
        200,
    )?;
    let info: Value = serde_json::from_str(&read_to_string(base.join("table.json"))?)?;
    let input = doc(&info)?;
    let index = Columns::read(&SourceText::read(&input)?, &Calendar::english())?;
    let table = Table {
        doc: input,
        index,
        url: string(&info, "source")?.to_owned(),
    };
    let mut entries = BTreeMap::new();
    let mut errors = 0;
    for line in read_to_string(base.join("terms.jsonl"))?.lines() {
        let row: Value = serde_json::from_str(line)?;
        let key = string(&row, "key")?.to_owned();
        let result = compile(&parser, &model, &row).map_err(|e| e.to_string());
        if let Err(e) = &result {
            eprintln!("{key}: {e}");
            errors += 1;
        }
        if entries.insert(key, result).is_some() {
            return Err("duplicate declaration".into());
        }
    }
    drop(parser);
    let mut out = BufWriter::new(File::create_new(destination)?);
    let mut seen = std::collections::BTreeSet::new();
    for line in BufReader::new(File::open(base.join("requests.jsonl"))?).lines() {
        let row: Value = serde_json::from_str(&line?)?;
        let key = string(&row, "key")?;
        let id = string(&row, "id")?;
        if !seen.insert(id.to_owned()) {
            return Err("repeated request".into());
        }
        let result = match entries.get(key).ok_or("no declaration")? {
            Ok(read) => match run(&model, read, &row, &table) {
                Ok(output) => output,
                Err(e) => json!({"error":e.to_string()}),
            },
            Err(e) => json!({"error":e}),
        };
        if !result["error"].is_null() {
            errors += 1;
        }
        writeln!(
            out,
            "{}",
            json!({"reader":hex(&model.digest()),"id":id,"result":result})
        )?;
    }
    out.flush()?;
    println!(
        "{}",
        json!({"reader":hex(&model.digest()),"declarations":entries.len(),"publications":seen.len(),"errors":errors})
    );
    if errors != 0 || seen.is_empty() {
        return Err("incomplete measurement bindings".into());
    }
    Ok(())
}
