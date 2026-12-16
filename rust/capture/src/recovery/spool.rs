//! A restart's delivery order is not tape order. Retain a bounded tail of
//! receipt references, spilling only sequence numbers and control messages.
//! Only the drain thread ever waits for or reads an archived payload.
use super::{Control, Delivery};
use std::collections::VecDeque;
use std::fs::{File, OpenOptions};
use std::io::{self, BufReader, BufWriter, Read, Seek, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::sync::Arc;
use tape::live::Tap;
use tape::record::{Envelope, Record, Seq};
use tape::store::TapeReader;

// classified(estimated_band): transient references held per draining or filling batch.
pub(super) const WINDOW: usize = 16 * 1024 * 1024;
// A sequence must have a representable exclusive successor.
const CONTROL: u64 = u64::MAX;

#[derive(Default)]
pub(super) struct Queue {
    hot: VecDeque<(usize, Delivery)>,
    bytes: usize,
    prefix: Option<BufWriter<File>>,
    spilled: usize,
    last: Option<Seq>,
}

impl Queue {
    pub(super) fn is_empty(&self) -> bool {
        self.hot.is_empty() && self.spilled == 0
    }

    pub(super) fn push(&mut self, item: Delivery, dir: &Path, window: usize) -> io::Result<()> {
        let size = std::mem::size_of::<(usize, Delivery)>() + item.weight();
        self.bytes += size;
        self.hot.push_back((size, item));
        while self.bytes > window {
            let (size, item) = self.hot.pop_front().expect("positive staged bytes");
            self.bytes -= size;
            let file = match &mut self.prefix {
                Some(file) => file,
                None => {
                    // Private to this writer and discarded even on a crash.
                    let name = dir.join(format!(
                        ".delivery-{}-{}",
                        std::process::id(),
                        tape::clock::now().monotonic_ns
                    ));
                    let file = OpenOptions::new()
                        .create_new(true)
                        .read(true)
                        .write(true)
                        .mode(0o600)
                        .open(&name)?;
                    std::fs::remove_file(name)?;
                    self.prefix.insert(BufWriter::new(file))
                }
            };
            match item {
                Delivery::Frame(env) => {
                    if env.seq.0 == CONTROL {
                        return Err(io::Error::other("unrepresentable delivery sequence"));
                    }
                    file.write_all(&env.seq.0.to_le_bytes())?;
                    self.last = Some(match self.last {
                        Some(last) => last.max(env.seq),
                        None => env.seq,
                    });
                }
                Delivery::Control(control) => {
                    file.write_all(&CONTROL.to_le_bytes())?;
                    serde_json::to_writer(&mut *file, &control)?;
                    file.write_all(b"\n")?;
                }
            }
            self.spilled += 1;
        }
        Ok(())
    }

    pub(super) fn drain(
        self,
        dir: &Path,
        tap: &Tap,
        mut apply: impl FnMut(Delivery) -> io::Result<()>,
    ) -> io::Result<()> {
        if let Some(prefix) = self.prefix {
            if let Some(last) = self.last {
                tap.wait_archived(last)?;
            }
            let mut file = prefix.into_inner().map_err(|e| e.into_error())?;
            file.rewind()?;
            let mut input = BufReader::new(file);
            let mut reader = None;
            for _ in 0..self.spilled {
                let mut bytes = [0; std::mem::size_of::<u64>()];
                input.read_exact(&mut bytes)?;
                let seq = u64::from_le_bytes(bytes);
                let item = if seq == CONTROL {
                    let mut line = Vec::new();
                    std::io::BufRead::read_until(&mut input, b'\n', &mut line)?;
                    Delivery::Control(serde_json::from_slice::<Control>(&line)?)
                } else {
                    Delivery::Frame(archived(&mut reader, dir, Seq(seq))?)
                };
                apply(item)?;
            }
            if !std::io::BufRead::fill_buf(&mut input)?.is_empty() {
                return Err(io::Error::other("extra market delivery metadata"));
            }
        }
        for (_, item) in self.hot {
            apply(item)?;
        }
        Ok(())
    }
}

fn archived(reader: &mut Option<TapeReader>, dir: &Path, seq: Seq) -> io::Result<Arc<Envelope>> {
    // A different socket may have delivered its later receipt first.
    let reading = match reader {
        Some(current) if current.next_seq() <= seq => current,
        Some(_) | None => reader.insert(TapeReader::open_at(dir, seq)?),
    };
    loop {
        let at = reading.next_seq();
        let Some(env) = reading.read_next()? else {
            return Err(io::Error::other(format!(
                "missing archived market delivery {seq:?}"
            )));
        };
        if env.seq != at {
            return Err(io::Error::other(format!("market delivery gap at {at:?}")));
        }
        if env.seq == seq {
            return Ok(Arc::new(env));
        }
    }
}

impl Delivery {
    fn weight(&self) -> usize {
        match self {
            Self::Frame(env) => {
                let Record::Frame {
                    origin,
                    channel,
                    account,
                    payload,
                    ..
                } = &env.record
                else {
                    unreachable!("market delivery is a frame");
                };
                std::mem::size_of::<Envelope>()
                    + origin.capacity()
                    + channel.capacity()
                    + account.capacity()
                    + payload.capacity()
            }
            Self::Control(control) => control.weight(),
        }
    }
}
