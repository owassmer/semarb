//! One zstd frame, decompressed as far as its bytes go, from a source that may yet grow.
//!
//! Both of the tape's file formats hold their content in one zstd frame, and both need to know
//! the same three things of it positively: that its bytes begin as a frame does; whether the
//! frame has ended or its bytes have run out inside it; and that nothing follows its end. The
//! frame has no dictionary, and a window of at most 2^27 bytes, which this reader sets.

use std::io::{self, Read};

use zstd::stream::raw::{DParameter, Decoder, InBuffer, Operation, OutBuffer};

/// The four bytes a zstd frame begins with.
const MAGIC: [u8; 4] = [0x28, 0xb5, 0x2f, 0xfd];

/// The greatest window a frame may ask for, as a power of two.
const WINDOW_LOG: u32 = 27;

/// How much the decoder is given room for at a time.
const ROOM: usize = 1 << 17;

/// What is wrong with a frame's bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Fault {
    /// The bytes could not be read.
    Io {
        kind: io::ErrorKind,
        message: String,
    },
    /// The bytes do not begin as a zstd frame does.
    NotAFrame,
    /// The frame is not one zstd decodes, in zstd's words: damaged, over the window this
    /// reader allows, or with a checksum that does not match.
    Decode { message: String },
    /// Bytes follow the frame's end.
    AfterEnd,
}

/// A frame's content as far as it can be decompressed.
pub(crate) struct Compressed<R: Read> {
    source: R,
    decoder: Decoder<'static>,
    /// Compressed bytes read from the source, and how many of them the decoder has taken.
    input: Vec<u8>,
    taken: usize,
    /// How many of the frame's first four bytes have been seen to be a frame's.
    begun: usize,
    /// Decompressed bytes, and how many of them the caller has taken.
    output: Vec<u8>,
    given: usize,
    /// The decoder filled the room it had, so it may hold more without more input.
    brimming: bool,
    /// The frame has ended.
    ended: bool,
}

impl<R: Read> Compressed<R> {
    pub(crate) fn new(source: R) -> Result<Self, Fault> {
        let fault = |error: io::Error| Fault::Decode {
            message: error.to_string(),
        };
        let mut decoder = Decoder::new().map_err(fault)?;
        decoder
            .set_parameter(DParameter::WindowLogMax(WINDOW_LOG))
            .map_err(fault)?;
        Ok(Compressed {
            source,
            decoder,
            input: Vec::new(),
            taken: 0,
            begun: 0,
            output: Vec::new(),
            given: 0,
            brimming: false,
            ended: false,
        })
    }

    /// The decompressed bytes the caller has not taken.
    pub(crate) fn ahead(&self) -> &[u8] {
        &self.output[self.given..]
    }

    /// The caller takes this many of them.
    pub(crate) fn take(&mut self, count: usize) {
        self.given += count;
    }

    /// The frame has ended, and every byte of it is decompressed.
    pub(crate) fn ended(&self) -> bool {
        self.ended
    }

    /// Decompress more of the frame. False when the source has no more bytes for now: the
    /// frame has then ended, or its bytes have run out inside it, as [`Compressed::ended`]
    /// says.
    pub(crate) fn more(&mut self) -> Result<bool, Fault> {
        loop {
            if self.taken == self.input.len() && !self.brimming {
                self.input.resize(ROOM, 0);
                let read = loop {
                    match self.source.read(&mut self.input) {
                        Ok(read) => break Ok(read),
                        Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                        Err(error) => break Err(error),
                    }
                };
                self.taken = 0;
                match read {
                    Ok(read) => self.input.truncate(read),
                    Err(error) => {
                        self.input.clear();
                        return Err(Fault::Io {
                            kind: error.kind(),
                            message: error.to_string(),
                        });
                    }
                }
                if self.input.is_empty() {
                    return Ok(false);
                }
                // What is there of the frame's first four bytes is checked, however little.
                let fresh = (MAGIC.len() - self.begun).min(self.input.len());
                if self.input[..fresh] != MAGIC[self.begun..self.begun + fresh] {
                    return Err(Fault::NotAFrame);
                }
                self.begun += fresh;
            }
            if self.ended {
                return Err(Fault::AfterEnd);
            }
            if self.given >= ROOM {
                self.output.drain(..self.given);
                self.given = 0;
            }
            let before = self.output.len();
            self.output.resize(before + ROOM, 0);
            let mut source = InBuffer::around(&self.input[self.taken..]);
            let mut room = OutBuffer::around(&mut self.output[before..]);
            let hint = self.decoder.run(&mut source, &mut room);
            let written = room.pos();
            self.taken += source.pos();
            self.output.truncate(before + written);
            let hint = hint.map_err(|error| Fault::Decode {
                message: error.to_string(),
            })?;
            self.ended = hint == 0;
            self.brimming = written == ROOM && !self.ended;
            if written > 0 || self.ended {
                return Ok(true);
            }
        }
    }
}
