//! Apply an induced notation to complete, pinned issuer tables. Columns are schema
//! data. Decode the displayed proposition before revealing either side's amount.
use codec::gzip::decode_gzip;
use exact::decimal::{self, Exponents};
use reading::{
    corpus::Document, induction::Parser, notation::Notation, program::numeral, safetensors::hex,
    source_text::SourceText,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::{BufRead, BufReader, BufWriter, Write},
    path::Path,
    sync::Arc,
};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
fn field<'a>(v: &'a Value, k: &str) -> Result<&'a str> {
    v[k].as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("missing {k}").into())
}

fn fit(parser: &Parser, seeds: &Path) -> Result<(Notation, usize)> {
    let mut grammar = Notation::default();
    let mut n = 0;
    for line in BufReader::new(File::open(seeds)?).lines() {
        let item: Value = serde_json::from_str(&line?)?;
        if item["split"] != "train" {
            return Err("non-training row in notation fit".into());
        }
        let s = field(&item, "text")?;
        let doc = Document::field(
            field(&item, "issuer")?.as_bytes(),
            field(&item, "identity")?.as_bytes(),
            Arc::from(s.as_bytes()),
        )?;
        let text = SourceText::read(&doc)?;
        let clause = text.cite(1, 0..s.len())?;
        let reading = parser.compile(&text, &clause)?;
        for p in &reading.programs {
            if let Some(root) = p.proposition() {
                if root.kind != "question" {
                    grammar.learn(&text, p, reading.version)?;
                    n += 1;
                }
            }
        }
    }
    if n == 0 {
        return Err("no notation learned".into());
    }
    Ok((grammar, n))
}

struct Schema {
    body: usize,
    measurement: usize,
    affirmative: usize,
    negative: usize,
    kind: usize,
    binary: String,
    exponent: usize,
}
impl Schema {
    fn read(names: &[Value], fields: &Value) -> Result<Self> {
        let pos = |key| -> Result<usize> {
            let name = field(fields, key)?;
            let hits: Vec<_> = names
                .iter()
                .enumerate()
                .filter(|(_, v)| *v == name)
                .map(|(i, _)| i)
                .collect();
            let [i] = hits.as_slice() else {
                return Err(format!("missing or repeated column {name}").into());
            };
            Ok(*i)
        };
        Ok(Self {
            body: pos("body")?,
            measurement: pos("measurement")?,
            affirmative: pos("affirmative")?,
            negative: pos("negative")?,
            kind: pos("kind")?,
            binary: field(fields, "binary")?.to_owned(),
            exponent: usize::try_from(
                fields["max_exponent"]
                    .as_u64()
                    .ok_or("missing exponent domain")?,
            )?,
        })
    }
    fn evaluate(&self, grammar: &Notation, row: &[Value]) -> Result<(&'static str, bool)> {
        if row[self.kind] != self.binary {
            return Ok(("other_instrument", false));
        }
        let raw = row[self.body].as_str().ok_or("display text absent")?;
        let instance = match grammar.parse(raw) {
            Ok(Some(parsed)) => parsed,
            Ok(None) => return Ok(("outside_notation", false)),
            Err(_) => return Ok(("ambiguous_syntax", false)),
        };
        let Some(value) = row[self.measurement].as_str().and_then(|s| {
            decimal::read(
                s.as_bytes(),
                Exponents::UpTo {
                    greatest: self.exponent,
                },
            )
        }) else {
            return Ok(("not_numeric", false));
        };
        let tie = value == instance.parameter;
        let mut outcomes = BTreeSet::new();
        for definition in instance.definitions {
            outcomes.insert(definition.holds(&value, &instance.parameter));
        }
        if outcomes.len() != 1 {
            return Ok(("competing_definitions", tie));
        }
        let holds = outcomes.pop_first().ok_or("no interpretation")?;
        let amount = |i: usize| -> Result<_> {
            row[i]
                .as_str()
                .and_then(|x| numeral(x.as_bytes()))
                .ok_or_else(|| "invalid amount".into())
        };
        let yes = amount(self.affirmative)?;
        let no = amount(self.negative)?;
        let verdict = if yes.is_zero() && no.is_zero() {
            "both_zero"
        } else if yes.is_positive() && no.is_positive() {
            "both_positive"
        } else if yes.is_negative() || no.is_negative() {
            "negative_amount"
        } else if yes.is_positive() != holds {
            "contradiction"
        } else if holds {
            "affirmative"
        } else {
            "negative"
        };
        Ok((verdict, tie))
    }
}
// A physical line in the source's older fixed-column layout. Recover only whole
// records with a separate name and display column, a complete timestamp and three
// trailing numbers. No joining unrelated fragments or coercing missing sides to zero.
fn physical_row(line: &str) -> Option<Vec<Value>> {
    fn pop(s: &str) -> Option<(&str, &str)> {
        let (head, tail) = s.trim_end().rsplit_once(char::is_whitespace)?;
        Some((head.trim_end(), tail))
    }
    let (s, short) = pop(line)?;
    let (s, long) = pop(s)?;
    let (s, fix) = pop(s)?;
    let (s, period) = pop(s)?;
    let (s, clock) = pop(s)?;
    let (s, date) = pop(s)?;
    if !matches!(period, "AM" | "PM" | "am" | "pm")
        || date.split('/').count() != 3
        || clock.split(':').count() != 2
    {
        return None;
    }
    if [date, clock].iter().any(|s| {
        !s.split(['/', ':'])
            .all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
    }) {
        return None;
    }
    let fields: Vec<_> = s
        .split("  ")
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    let [business, instrument, tenor, name, display] = fields.as_slice() else {
        return None;
    };
    if numeral(long.as_bytes()).is_none() || numeral(short.as_bytes()).is_none() {
        return None;
    }
    Some(vec![
        json!(business),
        json!(instrument),
        json!(tenor),
        json!(name),
        json!(display),
        json!(format!("{date} {clock} {period}")),
        json!(fix),
        json!(long),
        json!(short),
    ])
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [checkpoint, head, seeds, pages, out] = args.as_slice() else {
        return Err("table_replay CHECKPOINT HEAD_DIR SEEDS PAGES OUTPUT".into());
    };
    let parser = Parser::local(
        Path::new(checkpoint),
        &Path::new(head).join("clause.safetensors"),
    )?;
    let reader = hex(parser.digest());
    let (grammar, examples) = fit(&parser, Path::new(seeds))?;
    drop(parser);
    let mut out = BufWriter::new(File::create_new(out)?);
    let mut seen = BTreeSet::new();
    let mut closed = false;
    let mut totals = BTreeMap::<String, usize>::new();
    let mut rows = 0;
    let mut lines = 0;
    for line in BufReader::new(File::open(pages)?).lines() {
        if closed {
            return Err("trailing page".into());
        }
        let meta: Value = serde_json::from_str(&line?)?;
        if let Some(n) = meta.get("total") {
            if *n != seen.len() || seen.is_empty() {
                return Err("bad page count".into());
            }
            closed = true;
            continue;
        }
        let path = field(&meta, "path")?;
        if !seen.insert(path.to_owned()) {
            return Err("duplicate page".into());
        }
        let packed = fs::read(path)?;
        let sha = hex(&Sha256::digest(&packed).into());
        if sha != meta["sha256"] {
            return Err(format!("digest differs: {path}").into());
        }
        let page: Value = serde_json::from_slice(&decode_gzip(&packed)?)?;
        let names = page["columns"].as_array().ok_or("no column map")?;
        let schema = Schema::read(names, &meta["schema"])?;
        let records = page["rows"].as_array().ok_or("missing rows")?;
        let unparsed = page["unparsed_lines"]
            .as_array()
            .ok_or("missing source lines")?;
        let mut physical = Vec::<(&str, usize, usize)>::new();
        let mut line_ties = Vec::new();
        let layout = json!([
            "business_date",
            "type",
            "period",
            "name",
            "display_name",
            "exp_time",
            "exp_value",
            "buyer",
            "seller"
        ]);
        for (i, line) in unparsed.iter().enumerate() {
            let raw = line.as_str().ok_or("missing line")?;
            let (verdict, tie) = match physical_row(raw) {
                Some(record) if layout == page["columns"] => schema.evaluate(&grammar, &record)?,
                Some(_) => return Err("incompatible column layout".into()),
                None => ("unparsed_lines", false),
            };
            if tie {
                line_ties.push(i);
            }
            match physical.last_mut() {
                Some((previous, _, end)) if *previous == verdict => *end += 1,
                _ => physical.push((verdict, i, i + 1)),
            }
        }
        for &(v, start, stop) in &physical {
            *totals.entry(v.to_owned()).or_default() += stop - start;
        }
        lines += unparsed.len();
        let mut spans = Vec::<(&str, usize, usize)>::new();
        let mut ties = Vec::new();
        for (i, record) in records.iter().enumerate() {
            let fields = record
                .as_array()
                .filter(|r| r.len() == names.len())
                .ok_or("column count mismatch")?;
            let (verdict, tie) = schema.evaluate(&grammar, fields)?;
            if tie {
                ties.push(i);
            }
            match spans.last_mut() {
                Some((previous, _, end)) if *previous == verdict => *end += 1,
                _ => spans.push((verdict, i, i + 1)),
            }
        }
        for &(v, start, stop) in &spans {
            *totals.entry(v.to_owned()).or_default() += stop - start;
        }
        rows += records.len();
        writeln!(
            out,
            "{}",
            json!({"sha256":sha,"source":page["source"],"rows":spans,"source_lines":physical,"line_ties":line_ties,"ties":ties})
        )?;
    }
    if !closed || totals.values().sum::<usize>() != rows + lines {
        return Err("nonterminal or incomplete replay".into());
    }
    let summary = json!({"reader":reader,"pages":seen.len(),"seeds":examples,"rows":rows,"source_lines":lines,"counts":totals});
    writeln!(out, "{summary}")?;
    out.flush()?;
    println!("{summary}");
    if totals
        .iter()
        .any(|(v, n)| *n > 0 && !matches!(v.as_str(), "affirmative" | "negative"))
    {
        return Err("unreproduced records".into());
    }
    Ok(())
}
