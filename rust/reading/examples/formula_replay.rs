//! Compile disclosures *before* opening any illustration, label or payoff
//! table. The diagnostic profile is conditional on reaching its event. A
//! disclosed minimum used as an illustration is shown as an assumption.
use exact::num::{Mag, Q};
use reading::{
    corpus::Document,
    formula::{cells::Witness, Bindings, Grammar, Statement},
    safetensors::hex,
    source_text::SourceText,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    fs::{read, read_to_string, File},
    io::{BufWriter, Write},
    sync::Arc,
    time::Instant,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn q(value: &Q) -> Value {
    let limbs = |x: &Mag| (0..x.limb_len()).map(|i| x.limb_at(i)).collect::<Vec<_>>();
    match value {
        Q::Zero => json!([false, [0], [1]]),
        Q::Of { size, .. } => json!([
            value.is_negative(),
            limbs(size.numer().as_mag()),
            limbs(size.denom().as_mag())
        ]),
    }
}
fn profile(rows: &[Witness], errors: &mut Vec<Value>) -> Value {
    for w in rows {
        let mut values = w.outcomes.iter().flatten();
        match values.next() {
            None => errors.push(json!(["uncovered payment cell", q(&w.input)])),
            Some(first) if values.any(|v| v != first) => {
                errors.push(json!(["conflicting payments", q(&w.input)]))
            }
            Some(_) => (),
        }
    }
    json!(rows
        .iter()
        .map(|w| json!([
            q(&w.input),
            w.boundary,
            w.outcomes
                .iter()
                .map(|x| x.as_ref().map(q))
                .collect::<Vec<_>>()
        ]))
        .collect::<Vec<_>>())
}
fn read_terms(grammar: &Grammar, name: &str, illustrate: bool) -> Result<Value> {
    let bytes = read(name)?;
    let digest = hex(&Sha256::digest(&bytes).into());
    let doc = Document::field(b"published text", name.as_bytes(), Arc::from(bytes))?;
    let source = SourceText::read(&doc)?;
    let terms = grammar.extract(&source)?;
    let mut errors = terms.errors.iter().map(|e| json!(e)).collect::<Vec<_>>();
    let mut hits = vec![];
    for site in &terms.sites {
        let p = &site.provision;
        let s = site.span.clone();
        let statement = &p.expression;
        let mut detail = json!({"page":site.page,"kind":site.kind,"span":[s.start,s.end],"cited":p.evidence.len(),"text":source.page(site.page).ok_or("layer")?[s].to_owned(),"inputs":statement.inputs()});
        if let Statement::Definition(k, _) = statement {
            detail["name"] = json!(k);
            if statement.inputs().is_empty() {
                detail["value"] = q(&statement.evaluate(&Bindings::new())?.ok_or("no amount")?);
            }
        }
        hits.push(detail);
    }
    let schedule = &terms.redemption;
    let mut illustrations = terms.lower.clone();
    for (k, v) in &terms.ratios {
        if illustrations
            .insert(k.clone(), v.clone())
            .is_some_and(|old| old != *v)
        {
            errors.push(json!(["conflicting assumptions", k]));
        }
    }
    if terms.errors.is_empty() {
        if let Err(why) = terms.check() {
            errors.push(json!(why));
        }
    }
    let mut required = terms.fixed.clone();
    let mut assumptions = vec![];
    let linked = schedule.link().map_err(|e| format!("schedule: {e}"));
    if let Ok(ref rows) = linked {
        let reads = |key: &str| rows.iter().any(|p| p.expression.inputs().contains(key));
        if illustrate {
            if reads("arrears") {
                illustrations.insert("arrears".into(), Q::zero());
            }
            for (k, v) in illustrations {
                if !required.contains_key(&k) && reads(&k) {
                    assumptions.push(json!([k, q(&v)]));
                    required.insert(k, v);
                }
            }
        }
    }
    // The payout can read one basket coordinate even when the document
    // also defines a return for each constituent. Select the sole named
    // measurement actually used by the obligation, never an arbitrary
    // unbound parameter. A genuinely joint chart needs explicit slices.
    let mut axes = std::collections::BTreeSet::new();
    if let Ok(rows) = &linked {
        for input in rows.iter().flat_map(|p| p.expression.inputs()) {
            if input == "return"
                || serde_json::from_str::<(usize, Vec<String>, Vec<String>, Vec<String>)>(input)
                    .is_ok()
            {
                axes.insert(input.to_owned());
            }
        }
    }
    if axes.len() > 1 {
        errors.push(json!(["multiple measurement axes", axes]));
    }
    let free = match axes.first() {
        Some(k) => k.as_str(),
        None => "return",
    };
    let mut scenarios = vec![];
    let partition = match linked {
        Ok(rows)
            if rows
                .iter()
                .any(|p| p.expression.inputs().contains("trigger-event")) =>
        {
            for event in [false, true] {
                required.insert(
                    "trigger-event".into(),
                    if event { Q::one() } else { Q::zero() },
                );
                match schedule.audit(free, &required) {
                    Ok(ws) => scenarios.push(json!([event, profile(&ws, &mut errors)])),
                    Err(e) => errors.push(json!(["conditional", e])),
                }
            }
            json!({"conditioned":"trigger-event"})
        }
        Ok(_) => match schedule.audit(free, &required) {
            Ok(ws) => profile(&ws, &mut errors),
            Err(e) => json!({"error":e}),
        },
        Err(e) => json!({"error":e}),
    };
    Ok(
        json!({"layer":name,"sha256":digest,"grammar":hex(&grammar.version()),"matches":hits,"axes":axes,"assumptions":assumptions,"partition":partition,"reviews":terms.layout.dates.len(),"covered":terms.layout.covered.len(),"names":terms.layout.names,"roles":terms.layout.roles,"scenarios":scenarios,"errors":errors}),
    )
}
fn main() -> Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let [training, destination, mode, inputs @ ..] = args.as_slice() else {
        return Err("supply TRAINING NEW-TRACE MODE LAYERS".into());
    };
    let illustrate = match mode.as_str() {
        "illustration" => true,
        "declared" => false,
        _ => return Err("select declared or illustration".into()),
    };
    if inputs.is_empty() {
        return Err("empty corpus".into());
    }
    let grammar = Grammar::fit(&read_to_string(training)?)?;
    let mut out = BufWriter::new(File::create_new(destination)?);
    let mut refusals = 0;
    for name in inputs {
        let timer = Instant::now();
        let row = read_terms(&grammar, name, illustrate)?;
        let failed = !row["errors"].as_array().ok_or("error trace")?.is_empty()
            || row["partition"].get("error").is_some();
        refusals += usize::from(failed);
        println!(
            "{} {} ns refused={}",
            name,
            timer.elapsed().as_nanos(),
            failed
        );
        writeln!(out, "{row}")?;
    }
    out.flush()?;
    if refusals != 0 {
        return Err(format!("{refusals}/{} incomplete layers", inputs.len()).into());
    }
    Ok(())
}
