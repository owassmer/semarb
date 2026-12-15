//! Local submission format for an already durable, custody-prepared order.
//! A crossing changes only the deadline and mobile fields of each read.
//! The first ten continuation bytes cannot encode a client ID length.
use crate::{Exercise, MarketRead, Stamp};

// classified(wire_fact): ten ULEB128 continuation bytes exceed the u64 client ID length encoding
const PREFIX: [u8; 10] = [0xff; 10];
// classified(wire_fact): GrantTrigger carries sequence, slot, deadline and count as little-endian u64s
const HEADER: usize = 4 * 8;
// classified(wire_fact): each witness carries sequence, cut, two clocks, validity flag and duration as u64s
const READ: usize = 6 * 8;

pub struct GrantTrigger<'a> {
    pub seq: u64,
    pub slot: usize,
    pub deadline: u64,
    witnesses: &'a [[u8; READ]],
}

fn word(bytes: &[u8], index: usize) -> u64 {
    let start = index * 8;
    u64::from_le_bytes(
        bytes[start..start + 8]
            .try_into()
            .expect("complete frame word"),
    )
}

impl<'a> GrantTrigger<'a> {
    pub fn reset(template: &mut Exercise) {
        template.request.deadline_monotonic_ns = 0;
        for read in &mut template.reads {
            read.cell_sequence = 0;
            read.cut = 0;
            read.stamp = Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            };
            read.valid_ns = None;
        }
    }

    fn size(reads: usize) -> usize {
        PREFIX.len() + HEADER + READ * reads
    }

    /// Reserve the whole frame before a policy enters the reaction loop.
    pub fn prepare(out: &mut Vec<u8>, slot: usize, reads: usize) {
        out.resize(Self::size(reads), 0);
        let (prefix, payload) = out.split_at_mut(PREFIX.len());
        prefix.copy_from_slice(&PREFIX);
        let slot = u64::try_from(slot).expect("local slot fits u64");
        let count = u64::try_from(reads).expect("local count fits u64");
        payload[8..16].copy_from_slice(&slot.to_le_bytes());
        payload[24..32].copy_from_slice(&count.to_le_bytes());
    }

    /// Fill only changing fields, returning the newest input for the wire audit.
    pub fn bind(out: &mut [u8], seq: u64, deadline: u64, reads: &[MarketRead]) -> u64 {
        assert_eq!(out.len(), Self::size(reads.len()));
        let (header, body) = out[PREFIX.len()..].split_at_mut(HEADER);
        header[..8].copy_from_slice(&seq.to_le_bytes());
        header[16..24].copy_from_slice(&deadline.to_le_bytes());
        let mut newest = 0;
        for (witness, read) in body.as_chunks_mut::<READ>().0.iter_mut().zip(reads) {
            newest = newest.max(read.stamp.monotonic_ns);
            let (present, valid) = match read.valid_ns {
                Some(ns) => (1, ns),
                None => (0, 0),
            };
            let fields = [
                read.cell_sequence,
                read.cut,
                read.stamp.wall_ns,
                read.stamp.monotonic_ns,
                present,
                valid,
            ];
            for (dest, field) in witness.as_chunks_mut::<8>().0.iter_mut().zip(fields) {
                dest.copy_from_slice(&field.to_le_bytes());
            }
        }
        newest
    }

    pub fn write(out: &mut Vec<u8>, seq: u64, slot: usize, deadline: u64, reads: &[MarketRead]) {
        Self::prepare(out, slot, reads.len());
        Self::bind(out, seq, deadline, reads);
    }

    /// Priority routing only. Admission always decodes the whole witness.
    pub fn route(bytes: &'a [u8]) -> Result<Option<(u64, usize)>, &'static str> {
        Ok(Self::header(bytes)?.map(|trigger| (trigger.seq, trigger.slot)))
    }

    pub fn decode(bytes: &'a [u8]) -> Result<Option<Self>, &'static str> {
        let Some(trigger) = Self::header(bytes)? else {
            return Ok(None);
        };
        for witness in trigger.witnesses {
            match (word(witness, 4), word(witness, 5)) {
                (0, 0) | (1, _) => (),
                _ => return Err("invalid trigger validity stamp"),
            }
        }
        Ok(Some(trigger))
    }

    fn header(bytes: &'a [u8]) -> Result<Option<Self>, &'static str> {
        if bytes.get(..PREFIX.len()) != Some(PREFIX.as_slice()) {
            return Ok(None);
        }
        let payload = &bytes[PREFIX.len()..];
        let (header, witnesses) = payload
            .split_at_checked(HEADER)
            .ok_or("short grant trigger")?;
        let count = usize::try_from(word(header, 3)).map_err(|_| "invalid grant count")?;
        if count.checked_mul(READ) != Some(witnesses.len()) || word(header, 2) == 0 {
            return Err("invalid trigger length or deadline");
        }
        let (witnesses, _) = witnesses.as_chunks::<READ>();
        Ok(Some(Self {
            seq: word(header, 0),
            slot: usize::try_from(word(header, 1)).map_err(|_| "invalid grant slot")?,
            deadline: word(header, 2),
            witnesses,
        }))
    }

    /// A deferred attempt can return on the same slot, but a later tick
    /// cannot change any witness of the pending attempt.
    pub fn same_witness(&self, filled: &Exercise) -> bool {
        self.deadline == filled.request.deadline_monotonic_ns
            && filled.reads.len() == self.witnesses.len()
            && filled
                .reads
                .iter()
                .zip(self.witnesses)
                .all(|(read, witness)| {
                    read.cell_sequence == word(witness, 0)
                        && read.cut == word(witness, 1)
                        && read.stamp.wall_ns == word(witness, 2)
                        && read.stamp.monotonic_ns == word(witness, 3)
                        && read.valid_ns == (word(witness, 4) == 1).then(|| word(witness, 5))
                })
    }

    /// Caller resolves (seq, slot) against the active, unconsumed custody grant.
    pub fn apply(&self, template: &mut Exercise) -> Result<(), &'static str> {
        if template.request.deadline_monotonic_ns != 0
            || template.reads.len() != self.witnesses.len()
        {
            return Err("spent or mismatched exercise template");
        }
        template.request.deadline_monotonic_ns = self.deadline;
        for (read, witness) in template.reads.iter_mut().zip(self.witnesses) {
            read.cell_sequence = word(witness, 0);
            read.cut = word(witness, 1);
            read.stamp = Stamp {
                wall_ns: word(witness, 2),
                monotonic_ns: word(witness, 3),
            };
            read.valid_ns = (word(witness, 4) == 1).then(|| word(witness, 5));
        }
        Ok(())
    }
}
