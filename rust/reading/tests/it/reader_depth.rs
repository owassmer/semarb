//! A reader's configuration states its depth, and the encoder holds that depth to the layers the
//! weights file holds: a configuration edited to state more layers, or fewer, over the same
//! weights is refused by name, never run. What names a reader is the digest of its weights.
use burn::prelude::*;
use reading::encoder::{Encoder, EncoderError};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

/// A directory like `reader`, sharing its weights and tokenizer, whose config states `depth`.
fn restated(reader: &Path, depth: u64) -> Result<PathBuf, String> {
    let dir = std::env::temp_dir().join(format!("reader-depth-{}-{depth}", std::process::id()));
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    for file in ["model.safetensors", "tokenizer.json"] {
        std::os::unix::fs::symlink(reader.join(file), dir.join(file)).map_err(|e| e.to_string())?;
    }
    let bytes = std::fs::read(reader.join("config.json")).map_err(|e| e.to_string())?;
    let mut config: Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    config["encoder_config"]["num_hidden_layers"] = json!(depth);
    std::fs::write(dir.join("config.json"), serde_json::to_vec(&config).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    Ok(dir)
}

#[test]
fn a_stated_depth_the_weights_do_not_hold_is_refused() -> Result<(), String> {
    let reader = PathBuf::from(
        std::env::var_os("SEMARB_TEST_READER").ok_or("SEMARB_TEST_READER names a reader's directory")?,
    );
    let bytes = std::fs::read(reader.join("config.json")).map_err(|e| e.to_string())?;
    let config: Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    let holds = config["encoder_config"]["num_hidden_layers"].as_u64().ok_or("a stated depth")?;
    assert!(Encoder::load(&reader, Device::default()).is_ok(), "the reader as it is loads");
    for depth in [holds + 1, holds - 1] {
        if depth == 0 {
            continue;
        }
        let dir = restated(&reader, depth)?;
        let refused = Encoder::load(&dir, Device::default());
        std::fs::remove_dir_all(&dir).map_err(|e| e.to_string())?;
        match refused {
            Err(EncoderError::Architecture { field, stated, computed }) => {
                assert_eq!(field, "num_hidden_layers");
                assert_eq!((stated, computed), (depth.to_string(), holds.to_string()));
            }
            Err(other) => return Err(format!("refused, but not by name: {other:?}")),
            Ok(_) => return Err(format!("a reader stating depth {depth} over {holds} layers loaded")),
        }
    }
    Ok(())
}
