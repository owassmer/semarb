//! What a process states of itself on a tape: the program it is, the source it was built from,
//! and every input it reads by at run time. A read the desk computes at a cut is a function of
//! the tape's prefix and of these, so a process whose computation the desk relies on states them,
//! and a past read is recomputed under the latest statement of its process before its cut.
//!
//! - **The build** is the commit the binary was built from, whether every file the build takes in
//!   matched that commit, and the SHA-256 of those files (each binary's build script embeds all
//!   three when the build runs), with the SHA-256 of the binary itself. A build of a tree that did
//!   not match its commit is still named exactly by its files' digest.
//! - **An input** is something read at run time, named by what it is: its bytes, by their SHA-256
//!   as they were loaded (a catalog, a model's weights), or an identifier its publisher gives a
//!   version of it, as observed (a deployment's version, which can change while a process runs).
//!
//! A process states its whole source in each statement, and states again whenever an input
//! changes. A writer of the tape states it on the tape's own channel [`SOURCE`], right after its
//! beginning; a process that writes no records (the desk) states it through the writer's
//! submissions, on a channel of its own. A process is named by its program and its process
//! number, which the host's boot keeps unique: a statement through submissions is on the writer's
//! host and boot.
//!
//! A statement is written in the tape's forms (`encoding`): the program and the commit as
//! strings, then the process number as a varint, whether the build matched its commit as one
//! byte (1 if it did, 0 if not), the two digests as 32 bytes each, the count of inputs as a
//! varint, and each input: its name as a string, then a byte (0 for bytes loaded, 1 for a
//! version), then the SHA-256 as 32 bytes or the version as a string.

use std::fmt::Write as _;

use crate::encoding::{put_string, put_varint, Fault, In, Out};
use crate::record::Digest;

/// The channel a writer of the tape states its source on, the tape's own.
pub const SOURCE: &str = "tape/source";

/// What an input was, when it was read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Read {
    /// Bytes loaded, by their SHA-256.
    Bytes(Digest),
    /// A version of the input, by the identifier its publisher gives it, as observed.
    Version(String),
}

/// Something a process reads by at run time, named by what it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Input {
    pub name: String,
    pub read: Read,
}

/// What a process states of itself.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Source {
    /// The program, and the part of it that runs (`capture`, `desk record`).
    pub program: String,
    /// The process, by the number its host gives it.
    pub process: u64,
    /// The commit the binary was built from, as git names it.
    pub commit: String,
    /// Whether every file the build took in matched that commit.
    pub clean: bool,
    /// The SHA-256 of the files the build took in.
    pub sources: Digest,
    /// The SHA-256 of the binary.
    pub binary: Digest,
    /// Every input the process reads by at run time, as read.
    pub inputs: Vec<Input>,
}

const BYTES: u8 = 0;
const VERSION: u8 = 1;

impl Source {
    /// The statement's bytes.
    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_string(&mut out, &self.program);
        put_string(&mut out, &self.commit);
        put_varint(&mut out, self.process);
        out.put_byte(u8::from(self.clean));
        out.put_bytes(&self.sources.0);
        out.put_bytes(&self.binary.0);
        put_varint(
            &mut out,
            u64::try_from(self.inputs.len()).expect("a count in memory fits 64 bits"),
        );
        for input in &self.inputs {
            put_string(&mut out, &input.name);
            match &input.read {
                Read::Bytes(digest) => {
                    out.put_byte(BYTES);
                    out.put_bytes(&digest.0);
                }
                Read::Version(version) => {
                    out.put_byte(VERSION);
                    put_string(&mut out, version);
                }
            }
        }
        out
    }

    /// The statement a source's bytes are, where they are one whole.
    pub fn of(bytes: &[u8]) -> Result<Source, Fault> {
        let mut input = In { bytes };
        let program = input.string()?;
        let commit = input.string()?;
        let process = input.varint()?;
        let clean = match input.byte()? {
            0 => false,
            1 => true,
            other => return Err(Fault::Tag(other)),
        };
        let sources = input.digest()?;
        let binary = input.digest()?;
        let count = input.varint()?;
        let mut inputs = Vec::new();
        for _ in 0..count {
            let name = input.string()?;
            let read = match input.byte()? {
                BYTES => Read::Bytes(input.digest()?),
                VERSION => Read::Version(input.string()?),
                other => return Err(Fault::Tag(other)),
            };
            inputs.push(Input { name, read });
        }
        input.end()?;
        Ok(Source {
            program,
            process,
            commit,
            clean,
            sources,
            binary,
            inputs,
        })
    }
}

/// A SHA-256 written as 64 lowercase hexadecimal digits, as a build script embeds one.
pub fn digest_of_hex(written: &str) -> Option<Digest> {
    let bytes = written.as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let digit = |byte: u8| match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        _ => None,
    };
    let mut digest = [0u8; 32];
    for (at, pair) in bytes.chunks(2).enumerate() {
        digest[at] = digit(pair[0])? * 16 + digit(pair[1])?;
    }
    Some(Digest(digest))
}

/// A SHA-256 as 64 lowercase hexadecimal digits.
pub fn hex_of(digest: &Digest) -> String {
    let mut written = String::with_capacity(64);
    for byte in digest.0 {
        match write!(written, "{byte:02x}") {
            Ok(()) => {}
            Err(_) => unreachable!("writing to a string does not fail"),
        }
    }
    written
}

#[cfg(test)]
mod tests {
    use super::*;

    fn source() -> Source {
        Source {
            program: "desk record".to_owned(),
            process: 4_242,
            commit: "8b711c2a0b8e1f0c9d7a6b5c4d3e2f1a0b9c8d7e".to_owned(),
            clean: false,
            sources: Digest::of(b"the build's files"),
            binary: Digest::of(b"the binary"),
            inputs: vec![
                Input {
                    name: "rows/compiled/full.json".to_owned(),
                    read: Read::Bytes(Digest::of(b"a catalog")),
                },
                Input {
                    name: "groundhog deployment".to_owned(),
                    read: Read::Version("wnkp1mz".to_owned()),
                },
            ],
        }
    }

    /// A source is read back from its own bytes as itself, with inputs of both kinds and with
    /// none.
    #[test]
    fn a_source_is_read_back_from_its_bytes() {
        let stated = source();
        assert_eq!(Source::of(&stated.bytes()), Ok(stated.clone()));
        let bare = Source {
            inputs: Vec::new(),
            clean: true,
            ..stated
        };
        assert_eq!(Source::of(&bare.bytes()), Ok(bare));
    }

    /// Bytes that are not one source whole are refused: one short, one long, a flag that is
    /// neither 0 nor 1, an input of no kind.
    #[test]
    fn bytes_that_are_not_a_source_are_refused() {
        let bytes = source().bytes();
        assert_eq!(Source::of(&bytes[..bytes.len() - 1]), Err(Fault::Short));
        let mut long = bytes.clone();
        long.push(0);
        assert_eq!(Source::of(&long), Err(Fault::Long));
        // The flag follows the two strings and the process number.
        let mut flag = Vec::new();
        put_string(&mut flag, "desk record");
        put_string(&mut flag, "8b711c2a0b8e1f0c9d7a6b5c4d3e2f1a0b9c8d7e");
        put_varint(&mut flag, 4_242);
        let at = flag.len();
        let mut bad_flag = bytes.clone();
        bad_flag[at] = 2;
        assert_eq!(Source::of(&bad_flag), Err(Fault::Tag(2)));
        let mut no_kind = Source {
            inputs: Vec::new(),
            ..source()
        }
        .bytes();
        // One input, named "x", of a kind there is not.
        let count = no_kind.len() - 1;
        no_kind[count] = 1;
        no_kind.extend_from_slice(&[1, b'x', 7]);
        assert_eq!(Source::of(&no_kind), Err(Fault::Tag(7)));
    }

    /// A digest's hexadecimal form is read back as the digest, and anything else is none.
    #[test]
    fn a_digest_is_read_back_from_its_hexadecimal_form() {
        let digest = Digest::of(b"a build");
        assert_eq!(digest_of_hex(&hex_of(&digest)), Some(digest));
        assert_eq!(digest_of_hex("ab"), None);
        assert_eq!(digest_of_hex(&"G".repeat(64)), None);
        assert_eq!(digest_of_hex(&hex_of(&digest).to_uppercase()), None);
    }
}
