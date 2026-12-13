//! The safetensors format, as its publisher states it (Hugging Face, `safetensors`, "Format"):
//! eight bytes holding a little-endian unsigned length N; N bytes of a JSON object naming each
//! tensor's `dtype`, `shape` and `data_offsets` (its first byte and one past its last, counted
//! from the end of the header), beside an optional `__metadata__` object of strings; then the
//! data, every element little-endian.
//!
//! A tensor is read whole and checked: its dtype is the one asked for, its shape is the one asked
//! for where one is asked, and its byte range holds exactly its elements and lies within the file.

use std::collections::BTreeMap;
use std::fmt;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};

use serde_json::Value;
use sha2::{Digest, Sha256};

/// How many bytes are read from the file at a time.
// classified(measured_machine): 1 MiB sequential I/O buffer for safetensors digest verification
const BLOCK: usize = 1 << 20;

/// Why a file is not read as tensors, or a tensor is not the one asked for.
#[derive(Debug)]
pub enum TensorFileError {
    /// The file could not be opened, read or sought in.
    Io { path: PathBuf, why: String },
    /// The header is not the format's.
    Header { path: PathBuf, why: String },
    /// No tensor of this name is in the file.
    Missing { name: String },
    /// The tensor's dtype is not the one asked for.
    Dtype {
        name: String,
        stated: String,
        asked: &'static str,
    },
    /// The tensor's shape is not the one asked for.
    Shape {
        name: String,
        stated: Vec<usize>,
        asked: Vec<usize>,
    },
    /// The tensor's byte range does not hold exactly its elements, or lies outside the file.
    Range { name: String },
}

impl fmt::Display for TensorFileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TensorFileError::Io { path, why } => write!(f, "{}: {why}", path.display()),
            TensorFileError::Header { path, why } => {
                write!(f, "{}: not a safetensors header: {why}", path.display())
            }
            TensorFileError::Missing { name } => write!(f, "no tensor named {name}"),
            TensorFileError::Dtype {
                name,
                stated,
                asked,
            } => write!(f, "{name} is {stated}, not {asked}"),
            TensorFileError::Shape {
                name,
                stated,
                asked,
            } => write!(f, "{name} has shape {stated:?}, not {asked:?}"),
            TensorFileError::Range { name } => {
                write!(f, "{name}'s bytes do not hold exactly its elements")
            }
        }
    }
}

impl std::error::Error for TensorFileError {}

/// One tensor as the header states it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    /// The dtype's name as the format writes it (`F32`, `I64`, ...).
    pub dtype: String,
    pub shape: Vec<usize>,
    /// Its first byte, counted from the start of the file.
    start: u64,
    /// One past its last byte, counted from the start of the file.
    end: u64,
}

/// A safetensors file: its header read, its data read on demand.
#[derive(Debug)]
pub struct Tensors {
    path: PathBuf,
    entries: BTreeMap<String, Entry>,
    metadata: BTreeMap<String, String>,
    length: u64,
}

fn io(path: &Path, why: std::io::Error) -> TensorFileError {
    TensorFileError::Io {
        path: path.to_path_buf(),
        why: why.to_string(),
    }
}

fn header(path: &Path, why: &str) -> TensorFileError {
    TensorFileError::Header {
        path: path.to_path_buf(),
        why: why.to_owned(),
    }
}

fn count(value: &Value, path: &Path) -> Result<usize, TensorFileError> {
    let Some(n) = value.as_u64() else {
        return Err(header(
            path,
            "a dimension or offset that is not a whole number",
        ));
    };
    usize::try_from(n).map_err(|_| header(path, "a dimension past this machine's words"))
}

fn offset(value: &Value, path: &Path) -> Result<u64, TensorFileError> {
    value
        .as_u64()
        .ok_or_else(|| header(path, "an offset that is not a whole number"))
}

impl Tensors {
    /// The file at `path`, its header read and checked: every tensor's byte range lies within
    /// the data, and the ranges are named once each.
    pub fn open(path: &Path) -> Result<Tensors, TensorFileError> {
        let mut file = File::open(path).map_err(|e| io(path, e))?;
        let length = file.metadata().map_err(|e| io(path, e))?.len();
        let mut prefix = [0u8; 8];
        file.read_exact(&mut prefix).map_err(|e| io(path, e))?;
        let header_length = u64::from_le_bytes(prefix);
        let data_start = header_length
            .checked_add(8)
            .ok_or_else(|| header(path, "a header longer than any file"))?;
        if data_start > length {
            return Err(header(path, "a header longer than the file"));
        }
        let header_bytes = usize::try_from(header_length)
            .map_err(|_| header(path, "a header longer than this machine's words"))?;
        let mut text = vec![0u8; header_bytes];
        file.read_exact(&mut text).map_err(|e| io(path, e))?;
        let parsed: Value =
            serde_json::from_slice(&text).map_err(|e| header(path, &format!("not JSON: {e}")))?;
        let Some(object) = parsed.as_object() else {
            return Err(header(path, "not a JSON object"));
        };
        let mut entries = BTreeMap::new();
        let mut metadata = BTreeMap::new();
        for (name, value) in object {
            if name == "__metadata__" {
                let Some(pairs) = value.as_object() else {
                    return Err(header(path, "metadata that is not an object"));
                };
                for (key, text) in pairs {
                    let Some(text) = text.as_str() else {
                        return Err(header(path, "a metadata value that is not a string"));
                    };
                    metadata.insert(key.clone(), text.to_owned());
                }
                continue;
            }
            let Some(dtype) = value.get("dtype").and_then(Value::as_str) else {
                return Err(header(path, "a tensor with no dtype"));
            };
            let Some(shape) = value.get("shape").and_then(Value::as_array) else {
                return Err(header(path, "a tensor with no shape"));
            };
            let shape = shape
                .iter()
                .map(|d| count(d, path))
                .collect::<Result<Vec<usize>, TensorFileError>>()?;
            let Some(offsets) = value.get("data_offsets").and_then(Value::as_array) else {
                return Err(header(path, "a tensor with no data offsets"));
            };
            let [first, last] = offsets.as_slice() else {
                return Err(header(path, "data offsets that are not two numbers"));
            };
            let (first, last) = (offset(first, path)?, offset(last, path)?);
            let start = data_start
                .checked_add(first)
                .ok_or_else(|| header(path, "an offset past any file"))?;
            let end = data_start
                .checked_add(last)
                .ok_or_else(|| header(path, "an offset past any file"))?;
            if start > end || end > length {
                return Err(header(path, "a byte range outside the data"));
            }
            entries.insert(
                name.clone(),
                Entry {
                    dtype: dtype.to_owned(),
                    shape,
                    start,
                    end,
                },
            );
        }
        Ok(Tensors {
            path: path.to_path_buf(),
            entries,
            metadata,
            length,
        })
    }

    /// Every tensor's name and entry, in name order.
    pub fn entries(&self) -> &BTreeMap<String, Entry> {
        &self.entries
    }

    /// The header's metadata, by key.
    pub fn metadata(&self) -> &BTreeMap<String, String> {
        &self.metadata
    }

    fn entry(&self, name: &str, dtype: &'static str) -> Result<&Entry, TensorFileError> {
        let Some(entry) = self.entries.get(name) else {
            return Err(TensorFileError::Missing {
                name: name.to_owned(),
            });
        };
        if entry.dtype != dtype {
            return Err(TensorFileError::Dtype {
                name: name.to_owned(),
                stated: entry.dtype.clone(),
                asked: dtype,
            });
        }
        Ok(entry)
    }

    /// The bytes of a tensor whose elements are `width` bytes each, checked to be exactly its
    /// elements, handed to `take` a whole number of elements at a time.
    fn read(
        &self,
        name: &str,
        entry: &Entry,
        width: usize,
        mut take: impl FnMut(&[u8]),
    ) -> Result<(), TensorFileError> {
        let elements: usize = entry.shape.iter().product();
        let bytes = elements
            .checked_mul(width)
            .ok_or_else(|| TensorFileError::Range {
                name: name.to_owned(),
            })?;
        let stated =
            usize::try_from(entry.end - entry.start).map_err(|_| TensorFileError::Range {
                name: name.to_owned(),
            })?;
        if stated != bytes || entry.end > self.length {
            return Err(TensorFileError::Range {
                name: name.to_owned(),
            });
        }
        let mut file = File::open(&self.path).map_err(|e| io(&self.path, e))?;
        file.seek(SeekFrom::Start(entry.start))
            .map_err(|e| io(&self.path, e))?;
        // A block a whole number of elements long, so no element is split between two.
        let block = BLOCK - BLOCK % width;
        let mut buffer = vec![0u8; block];
        let mut left = bytes;
        while left > 0 {
            let now = left.min(block);
            file.read_exact(&mut buffer[..now])
                .map_err(|e| io(&self.path, e))?;
            take(&buffer[..now]);
            left -= now;
        }
        Ok(())
    }

    /// A tensor of `F32` elements, of the shape asked for.
    pub fn f32(&self, name: &str, shape: &[usize]) -> Result<Vec<f32>, TensorFileError> {
        let entry = self.entry(name, "F32")?;
        if entry.shape != shape {
            return Err(TensorFileError::Shape {
                name: name.to_owned(),
                stated: entry.shape.clone(),
                asked: shape.to_vec(),
            });
        }
        let mut out = Vec::with_capacity(shape.iter().product());
        self.read(name, entry, 4, |bytes| {
            for word in bytes.as_chunks::<4>().0 {
                out.push(f32::from_le_bytes(*word));
            }
        })?;
        Ok(out)
    }

    /// A tensor of `I64` elements, with the shape the file states.
    pub fn i64(&self, name: &str) -> Result<(Vec<i64>, Vec<usize>), TensorFileError> {
        let entry = self.entry(name, "I64")?;
        let mut out = Vec::with_capacity(entry.shape.iter().product());
        self.read(name, entry, 8, |bytes| {
            for word in bytes.as_chunks::<8>().0 {
                out.push(i64::from_le_bytes(*word));
            }
        })?;
        Ok((out, entry.shape.clone()))
    }

    /// A tensor of `F32` elements, with the shape the file states.
    pub fn f32_any(&self, name: &str) -> Result<(Vec<f32>, Vec<usize>), TensorFileError> {
        let shape = self.entry(name, "F32")?.shape.clone();
        let values = self.f32(name, &shape)?;
        Ok((values, shape))
    }
}

/// The SHA-256 of a file's bytes, whole.
pub fn file_digest(path: &Path) -> Result<[u8; 32], TensorFileError> {
    let mut file = File::open(path).map_err(|e| io(path, e))?;
    let mut hasher = Sha256::new();
    let mut buffer = vec![0u8; BLOCK];
    loop {
        let read = file.read(&mut buffer).map_err(|e| io(path, e))?;
        if read == 0 {
            break;
        }
        hasher.update(&buffer[..read]);
    }
    Ok(hasher.finalize().into())
}

/// A digest as the lowercase hexadecimal it is written in.
pub fn hex(digest: &[u8; 32]) -> String {
    let mut out = String::with_capacity(64);
    for byte in digest {
        out.push_str(&format!("{byte:02x}"));
    }
    out
}

#[cfg(test)]
mod tests {
    //! The reader on files written here byte by byte, as the format states them, and on files
    //! that break each of its checks.

    use std::path::PathBuf;

    use super::{TensorFileError, Tensors};

    fn file_of(name: &str, header: &str, data: &[u8]) -> PathBuf {
        let path = std::env::temp_dir().join(format!(
            "reading-safetensors-{name}-{}.safetensors",
            std::process::id()
        ));
        let mut bytes = Vec::new();
        let length = u64::try_from(header.len()).expect("a header length");
        bytes.extend_from_slice(&length.to_le_bytes());
        bytes.extend_from_slice(header.as_bytes());
        bytes.extend_from_slice(data);
        std::fs::write(&path, bytes).expect("written");
        path
    }

    fn data() -> Vec<u8> {
        let mut out = Vec::new();
        for v in [1.5f32, -2.0, 0.25, 8.0, 3.0, -0.5] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        for v in [7i64, -3] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out
    }

    const HEADER: &str = r#"{"__metadata__":{"note":"two tensors"},"a":{"dtype":"F32","shape":[2,3],"data_offsets":[0,24]},"b":{"dtype":"I64","shape":[2],"data_offsets":[24,40]}}"#;

    /// Each tensor reads back as the values written, in order, with its shape, and the metadata
    /// as written.
    #[test]
    fn each_tensor_reads_back_as_written() {
        let path = file_of("whole", HEADER, &data());
        let file = Tensors::open(&path).expect("opened");
        assert_eq!(
            file.f32("a", &[2, 3]).expect("a"),
            vec![1.5, -2.0, 0.25, 8.0, 3.0, -0.5]
        );
        assert_eq!(file.i64("b").expect("b"), (vec![7, -3], vec![2]));
        assert_eq!(
            file.metadata().get("note").map(String::as_str),
            Some("two tensors")
        );
        std::fs::remove_file(path).expect("removed");
    }

    /// A tensor asked for as another dtype, at another shape, or by a name the file lacks is
    /// refused for that reason; a range one element short is refused when read; and a range past
    /// the file is refused when the header is read.
    #[test]
    fn each_mismatch_is_refused_for_its_own_reason() {
        let path = file_of("whole2", HEADER, &data());
        let file = Tensors::open(&path).expect("opened");
        assert!(matches!(file.i64("a"), Err(TensorFileError::Dtype { .. })));
        assert!(matches!(
            file.f32("a", &[3, 2]),
            Err(TensorFileError::Shape { .. })
        ));
        assert!(matches!(
            file.f32("c", &[1]),
            Err(TensorFileError::Missing { .. })
        ));
        std::fs::remove_file(path).expect("removed");

        let short = HEADER.replace("[0,24]", "[0,20]");
        let path = file_of("short", &short, &data());
        let file = Tensors::open(&path).expect("opened");
        assert!(matches!(
            file.f32("a", &[2, 3]),
            Err(TensorFileError::Range { .. })
        ));
        std::fs::remove_file(path).expect("removed");

        let past = HEADER.replace("[24,40]", "[24,48]");
        let path = file_of("past", &past, &data());
        assert!(matches!(
            Tensors::open(&path),
            Err(TensorFileError::Header { .. })
        ));
        std::fs::remove_file(path).expect("removed");
    }
}
