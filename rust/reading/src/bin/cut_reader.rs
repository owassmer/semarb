//! Cut a small reader from a reader's checkpoint, for tests that take real steps in seconds.
//!
//! `cut_reader SOURCE OUT LAYERS CORPUS...` writes to OUT a checkpoint directory that is a
//! deterministic cut of SOURCE, never invented weights:
//! - its first LAYERS layers, with `num_hidden_layers` stating that depth (the encoder holds the
//!   stated depth to the layers the weights hold);
//! - its tokenizer restricted to the pieces the CORPUS texts use, the pieces of one character
//!   (so any other text still segments) and the tokens it adds, renumbered in their old order, and
//!   exactly those rows of the word embeddings;
//! - every other tensor as it is.
//!
//! A unigram tokenizer takes the best segmentation among the pieces it has, and removing pieces a
//! text never used leaves that text's best segmentation in place. The cut is held to that: every
//! corpus text must tokenize under the cut tokenizer to the same pieces as under the source's, or
//! nothing is kept. `manifest.json` names the source by the digests of its files.
//!
//! The cut is a different reader with its own digest. It says nothing about the source's outputs.
use reading::processor::Processor;
use reading::safetensors::{file_digest, Tensors};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::{Path, PathBuf};

const USAGE: &str = "usage: cut_reader SOURCE OUT LAYERS CORPUS...";
const EMBEDDINGS: &str = "encoder.embeddings.word_embeddings.weight";

fn main() {
    if let Err(why) = run() {
        eprintln!("cut_reader: {why}");
        std::process::exit(1)
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Every text the corpus states: each line of each UTF-8 file, and each string a JSON file holds.
fn texts(paths: &[PathBuf]) -> Result<Vec<String>, String> {
    fn strings(value: &Value, out: &mut BTreeSet<String>) {
        match value {
            Value::String(s) => {
                out.insert(s.clone());
            }
            Value::Array(items) => items.iter().for_each(|v| strings(v, out)),
            Value::Object(fields) => fields.values().for_each(|v| strings(v, out)),
            Value::Null | Value::Bool(_) | Value::Number(_) => {}
        }
    }
    let mut pending: Vec<PathBuf> = paths.to_vec();
    let mut out = BTreeSet::new();
    while let Some(path) = pending.pop() {
        if path.is_dir() {
            for entry in std::fs::read_dir(&path).map_err(|e| format!("{}: {e}", path.display()))? {
                pending.push(entry.map_err(|e| e.to_string())?.path());
            }
            continue;
        }
        let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let Ok(text) = std::str::from_utf8(&bytes) else {
            continue;
        };
        if let Ok(value) = serde_json::from_str::<Value>(text) {
            strings(&value, &mut out);
        }
        out.extend(text.lines().filter(|l| !l.trim().is_empty()).map(str::to_owned));
    }
    Ok(out.into_iter().collect())
}

fn field<'a>(value: &'a mut Value, name: &str) -> Result<&'a mut Value, String> {
    value.get_mut(name).ok_or_else(|| format!("tokenizer or config without {name}"))
}

fn id_of(value: &Value) -> Result<u32, String> {
    let id = value.as_u64().ok_or("a token id that is not a whole number")?;
    u32::try_from(id).map_err(|_| "a token id past u32".to_owned())
}

fn run() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let source = PathBuf::from(args.next().ok_or(USAGE)?);
    let out = PathBuf::from(args.next().ok_or(USAGE)?);
    let depth: usize = args.next().ok_or(USAGE)?.parse().map_err(|_| USAGE)?;
    let corpus: Vec<PathBuf> = args.map(PathBuf::from).collect();
    if depth == 0 || corpus.is_empty() {
        return Err(USAGE.into());
    }
    std::fs::create_dir(&out).map_err(|e| format!("{}: {e}", out.display()))?;

    // The pieces the corpus uses, under the source's own tokenizer.
    let texts = texts(&corpus)?;
    let processor = Processor::load(&source).map_err(|e| format!("source tokenizer: {e:?}"))?;
    let mut used = BTreeSet::new();
    let mut tokenized = Vec::with_capacity(texts.len());
    for text in &texts {
        let ids = processor.raw_ids(text)?;
        used.extend(ids.iter().copied());
        tokenized.push(ids);
    }

    // The tokenizer, restricted and renumbered.
    let tokenizer_bytes =
        std::fs::read(source.join("tokenizer.json")).map_err(|e| format!("tokenizer: {e}"))?;
    let mut tokenizer: Value = serde_json::from_slice(&tokenizer_bytes).map_err(|e| e.to_string())?;
    let pieces = field(field(&mut tokenizer, "model")?, "vocab")?
        .as_array()
        .ok_or("a vocabulary that is not a list")?
        .clone();
    let size = u32::try_from(pieces.len()).map_err(|_| "a vocabulary past u32")?;
    let added: Vec<u32> = field(&mut tokenizer, "added_tokens")?
        .as_array()
        .ok_or("added tokens that are not a list")?
        .iter()
        .map(|token| id_of(token.get("id").ok_or("an added token without an id")?))
        .collect::<Result<_, _>>()?;
    let mut keep: BTreeSet<u32> = used.iter().copied().filter(|id| *id < size).collect();
    keep.extend(added.iter().copied().filter(|id| *id < size));
    for (id, piece) in (0..size).zip(&pieces) {
        let text = piece
            .get(0)
            .and_then(Value::as_str)
            .ok_or("a piece that is not [text, score]")?;
        // At most one character beside the word-start mark.
        if text.chars().filter(|c| *c != '\u{2581}').count() <= 1 {
            keep.insert(id);
        }
    }
    let beyond: BTreeSet<u32> = added.iter().copied().filter(|id| *id >= size).collect();
    if let Some(stray) = used.iter().find(|id| **id >= size && !beyond.contains(id)) {
        return Err(format!("the corpus uses id {stray}, which the tokenizer does not state"));
    }
    // Old id to new id: the kept pieces in their old order, then the added tokens in theirs.
    let renumbered: BTreeMap<u32, u32> = keep.iter().chain(&beyond).copied().zip(0u32..).collect();
    let renumber = |id: u32| -> Result<u32, String> {
        renumbered.get(&id).copied().ok_or_else(|| format!("id {id} was not kept"))
    };
    let model = field(&mut tokenizer, "model")?;
    *field(model, "vocab")? = Value::Array(
        (0..size).zip(pieces).filter(|(id, _)| keep.contains(id)).map(|(_, piece)| piece).collect(),
    );
    if let Some(unknown) = model.get_mut("unk_id") {
        let new = renumber(id_of(unknown)?)?;
        *unknown = json!(new);
    }
    for token in field(&mut tokenizer, "added_tokens")?
        .as_array_mut()
        .ok_or("added tokens that are not a list")?
    {
        let id = field(token, "id")?;
        let new = renumber(id_of(id)?)?;
        *id = json!(new);
    }
    if let Some(special) = tokenizer
        .get_mut("post_processor")
        .and_then(|p| p.get_mut("special_tokens"))
        .and_then(Value::as_object_mut)
    {
        for token in special.values_mut() {
            for id in field(token, "ids")?.as_array_mut().ok_or("special ids that are not a list")? {
                let new = renumber(id_of(id)?)?;
                *id = json!(new);
            }
        }
    }
    std::fs::write(
        out.join("tokenizer.json"),
        serde_json::to_vec(&tokenizer).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;

    // The configuration, stating the cut's depth and vocabulary.
    let config_bytes = std::fs::read(source.join("config.json")).map_err(|e| format!("config: {e}"))?;
    let mut config: Value = serde_json::from_slice(&config_bytes).map_err(|e| e.to_string())?;
    let encoder = field(&mut config, "encoder_config")?;
    *field(encoder, "num_hidden_layers")? = json!(depth);
    *field(encoder, "vocab_size")? = json!(renumbered.len());
    std::fs::write(
        out.join("config.json"),
        serde_json::to_vec_pretty(&config).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;

    // The weights: the first layers, the kept embedding rows, everything else as it is.
    let weights =
        Tensors::open(&source.join("model.safetensors")).map_err(|e| format!("{e:?}"))?;
    let mut header = Map::new();
    let mut data: Vec<u8> = Vec::new();
    for (name, entry) in weights.entries() {
        let tokens: Vec<&str> = name.split('.').collect();
        if let ["encoder", "encoder", "layer", index, ..] = tokens[..] {
            let index: usize =
                index.parse().map_err(|_| format!("{name}: a layer without an index"))?;
            if index >= depth {
                continue;
            }
        }
        let (values, mut shape) = weights.f32_any(name).map_err(|e| format!("{name}: {e:?}"))?;
        let start = data.len();
        if name == EMBEDDINGS {
            let [rows, width] = shape[..] else {
                return Err("word embeddings that are not a table".into());
            };
            for old in renumbered.keys() {
                let row = usize::try_from(*old).map_err(|_| "a row past this machine")?;
                if row >= rows {
                    return Err(format!("the tokenizer states id {old}, past the embedding table"));
                }
                for value in &values[row * width..(row + 1) * width] {
                    data.extend_from_slice(&value.to_le_bytes());
                }
            }
            shape = vec![renumbered.len(), width];
        } else {
            for value in &values {
                data.extend_from_slice(&value.to_le_bytes());
            }
        }
        header.insert(
            name.clone(),
            json!({"dtype": entry.dtype, "shape": shape, "data_offsets": [start, data.len()]}),
        );
    }
    let mut head = serde_json::to_vec(&Value::Object(header)).map_err(|e| e.to_string())?;
    while head.len() % std::mem::size_of::<u64>() != 0 {
        head.push(b' ');
    }
    let length = u64::try_from(head.len()).map_err(|_| "a header past u64")?;
    let mut file =
        std::fs::File::create(out.join("model.safetensors")).map_err(|e| e.to_string())?;
    file.write_all(&length.to_le_bytes())
        .and_then(|()| file.write_all(&head))
        .and_then(|()| file.write_all(&data))
        .and_then(|()| file.sync_all())
        .map_err(|e| e.to_string())?;

    // Held: every corpus text tokenizes to the same pieces under the cut.
    let cut = Processor::load(&out).map_err(|e| format!("cut tokenizer: {e:?}"))?;
    for (text, ids) in texts.iter().zip(&tokenized) {
        let expected = ids.iter().map(|id| renumber(*id)).collect::<Result<Vec<u32>, String>>()?;
        if cut.raw_ids(text)? != expected {
            return Err(format!("the cut tokenizes a corpus text differently: {text:?}"));
        }
    }

    let digest = |path: &Path| file_digest(path).map(|d| hex(&d)).map_err(|e| format!("{e:?}"));
    let manifest = json!({
        "source": {
            "model.safetensors": digest(&source.join("model.safetensors"))?,
            "tokenizer.json": digest(&source.join("tokenizer.json"))?,
            "config.json": digest(&source.join("config.json"))?,
        },
        "cut": {
            "model.safetensors": digest(&out.join("model.safetensors"))?,
            "tokenizer.json": digest(&out.join("tokenizer.json"))?,
            "config.json": digest(&out.join("config.json"))?,
        },
        "layers": depth,
        "pieces": keep.len(),
        "added_tokens": beyond.len(),
        "corpus": corpus.iter().map(|p| p.display().to_string()).collect::<Vec<_>>(),
        "corpus_texts": texts.len(),
    });
    std::fs::write(
        out.join("manifest.json"),
        serde_json::to_vec_pretty(&manifest).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    println!("{}", serde_json::to_string(&manifest).map_err(|e| e.to_string())?);
    Ok(())
}
