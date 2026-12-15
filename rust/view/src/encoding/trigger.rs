//! Local submission format for an already durable, custody-prepared order.
//! A crossing changes only the deadline and mobile fields of each read.
//! The first ten continuation bytes cannot encode a client ID length.
use crate::{Exercise, MarketRead, Stamp};

const PREFIX: [u8; 10] = [0xff; 10];
const HEADER: usize = 4 * 8;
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

    pub fn size(reads: usize) -> usize {
        PREFIX.len() + HEADER + READ * reads
    }

    pub fn write(out: &mut Vec<u8>, seq: u64, slot: usize, deadline: u64, reads: &[MarketRead]) {
        out.clear();
        out.extend_from_slice(&PREFIX);
        let slot = u64::try_from(slot).expect("local slot fits u64");
        let count = u64::try_from(reads.len()).expect("local count fits u64");
        for field in [seq, slot, deadline, count] {
            out.extend_from_slice(&field.to_le_bytes());
        }
        for read in reads {
            let (present, valid) = match read.valid_ns {
                Some(ns) => (1, ns),
                None => (0, 0),
            };
            for field in [
                read.cell_sequence,
                read.cut,
                read.stamp.wall_ns,
                read.stamp.monotonic_ns,
                present,
                valid,
            ] {
                out.extend_from_slice(&field.to_le_bytes());
            }
        }
    }

    pub fn decode(bytes: &'a [u8]) -> Result<Option<Self>, &'static str> {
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
        for witness in witnesses {
            match (word(witness, 4), word(witness, 5)) {
                (0, 0) | (1, _) => (),
                _ => return Err("invalid trigger validity stamp"),
            }
        }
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
            && filled.reads.iter().zip(self.witnesses).all(|(read, witness)| {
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
        for (read, witness) in template
            .reads
            .iter_mut()
            .zip(self.witnesses)
        {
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
