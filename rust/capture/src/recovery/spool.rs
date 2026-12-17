//! A restart's delivery order is not tape order. Retain a bounded tail of
//! receipt references, spilling only sequence numbers and control messages.
//! Only the drain thread ever waits for or reads an archived payload.
use super::{Control, Delivery};
use std::collections::{BTreeMap, VecDeque};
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
    span: Option<(Seq, Seq)>,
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
                    self.span = Some(match self.span {
                        Some((first, last)) => (first.min(env.seq), last.max(env.seq)),
                        None => (env.seq, env.seq),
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
        stop: &crate::StopSignal,
        mut apply: impl FnMut(Delivery) -> io::Result<()>,
    ) -> io::Result<()> {
        if let Some(prefix) = self.prefix {
            if stop.is_stopped() {
                return Ok(());
            }
            let mut archived = match self.span {
                Some((first, last)) => {
                    tap.wait_archived(last)?;
                    if stop.is_stopped() {
                        return Ok(());
                    }
                    Some(Archive::open(dir, first)?)
                }
                None => None,
            };
            let mut file = prefix.into_inner().map_err(|e| e.into_error())?;
            file.rewind()?;
            let mut input = BufReader::new(file);
            for _ in 0..self.spilled {
                if stop.is_stopped() {
                    return Ok(());
                }
                let mut bytes = [0; std::mem::size_of::<u64>()];
                input.read_exact(&mut bytes)?;
                let seq = u64::from_le_bytes(bytes);
                let item = if seq == CONTROL {
                    let mut line = Vec::new();
                    std::io::BufRead::read_until(&mut input, b'\n', &mut line)?;
                    Delivery::Control(serde_json::from_slice::<Control>(&line)?)
                } else {
                    let archive = archived
                        .as_mut()
                        .ok_or_else(|| io::Error::other("missing delivery span"))?;
                    archive.frame(dir, Seq(seq))?
                };
                apply(item)?;
            }
            if !std::io::BufRead::fill_buf(&mut input)?.is_empty() {
                return Err(io::Error::other("extra market delivery metadata"));
            }
        }
        for (_, item) in self.hot {
            if stop.is_stopped() {
                return Ok(());
            }
            apply(item)?;
        }
        Ok(())
    }
}

// Sequencing and delivery happen on different sockets. Read a spilled
// interval forward once, holding a bounded window of skipped frames so
// nearby inversions never reopen and decompress a whole tape segment.
struct Archive {
    reader: TapeReader,
    skipped: BTreeMap<Seq, (usize, Delivery)>,
    bytes: usize,
}

impl Archive {
    fn open(dir: &Path, first: Seq) -> io::Result<Self> {
        Ok(Self {
            reader: TapeReader::open_at(dir, first)?,
            skipped: BTreeMap::new(),
            bytes: 0,
        })
    }

    fn next(reader: &mut TapeReader) -> io::Result<Envelope> {
        let at = reader.next_seq();
        let env = reader
            .read_next()?
            .ok_or_else(|| io::Error::other(format!("missing archived market delivery {at:?}")))?;
        if env.seq != at {
            return Err(io::Error::other(format!("market delivery gap at {at:?}")));
        }
        Ok(env)
    }

    fn frame(&mut self, dir: &Path, seq: Seq) -> io::Result<Delivery> {
        if seq < self.reader.next_seq() {
            if let Some((size, item)) = self.skipped.remove(&seq) {
                self.bytes -= size;
                return Ok(item);
            }
            // An arbitrarily late delivery still has its exact receipt.
            // The one-off read leaves the advancing cursor intact.
            return Ok(Delivery::Frame(Arc::new(Self::next(
                &mut TapeReader::open_at(dir, seq)?,
            )?)));
        }
        loop {
            let env = Self::next(&mut self.reader)?;
            if env.seq == seq {
                return Ok(Delivery::Frame(Arc::new(env)));
            }
            if matches!(env.record, Record::Frame { .. }) {
                let at = env.seq;
                let item = Delivery::Frame(Arc::new(env));
                let size = item.weight() + std::mem::size_of::<(Seq, usize, Delivery)>();
                self.bytes += size;
                self.skipped.insert(at, (size, item));
                while self.bytes > WINDOW {
                    let (_, (evicted, _)) =
                        self.skipped.pop_first().expect("positive archive bytes");
                    self.bytes -= evicted;
                }
            }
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

#[cfg(test)]
mod tests {
    use super::*;
    use tape::{
        clock,
        record::Direction,
        store::{TapeConfig, TapeWriter},
    };

    #[test]
    fn late_delivery_uses_skipped_receipt_without_rewinding_the_prefix() {
        let dir = std::env::temp_dir().join(format!(
            "capture-spill-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns
        ));
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
        writer
            .append(Record::Began {
                run_id: 1,
                monotonic_clock: clock::MONOTONIC_CLOCK.into(),
                binary_sha256: [0; 32],
            })
            .unwrap();
        let frame = |stream_id| {
            writer
                .append(Record::Frame {
                    origin: "coinbase".into(),
                    channel: "ws/advanced".into(),
                    stream_id,
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload: include_bytes!(
                        "../../../../rows/evidence/fixtures/coinbase/ws_l2_snapshot_spot.json"
                    )
                    .to_vec(),
                })
                .unwrap()
        };
        let [a, b, c, d] = [frame(1), frame(2), frame(3), frame(4)];
        writer.close("complete").unwrap();
        let mut archive = Archive::open(&dir, a.seq).unwrap();
        // This path cannot supply an extra reader.
        let absent = dir.join("no-such-recording");
        let check = |item: Delivery, expected: &Envelope| {
            let Delivery::Frame(env) = item else {
                panic!("expected a frame")
            };
            assert_eq!(env.as_ref(), expected);
        };
        check(archive.frame(&absent, c.seq).unwrap(), &c);
        check(archive.frame(&absent, a.seq).unwrap(), &a);
        assert_eq!(archive.reader.next_seq(), d.seq);
        // Simulate a gap longer than the bounded cache. One direct read
        // repairs this delivery and leaves the advancing cursor intact.
        archive.skipped.clear();
        archive.bytes = 0;
        check(archive.frame(&dir, b.seq).unwrap(), &b);
        assert_eq!(archive.reader.next_seq(), d.seq);
        check(archive.frame(&absent, d.seq).unwrap(), &d);
        std::fs::remove_dir_all(dir).unwrap();
    }
}
