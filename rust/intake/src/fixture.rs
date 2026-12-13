//! Records for tapes of constructed frames. Absent from normal builds.

use serde_json::Value;
use tape::clock::Stamp;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::TapeWriter;

/// The record a tape of constructed frames carries ahead of an origin's frames when it records
/// none of the origin's terms: the declaration of how that origin is read, as the checked-in
/// declarations state it (for the custody loopback issuer, as its own declaration does), and
/// nothing else. A recorder writes the same channel at the head of every run.
pub fn readers(origin: &str) -> Record {
    let loopback: Value =
        serde_json::from_str(codec::LOOPBACK_DECLARATION).expect("loopback declaration");
    let payload = if loopback["origin"] == origin {
        codec::LOOPBACK_DECLARATION.as_bytes().to_vec()
    } else {
        codec::declared()
            .expect("checked-in declarations")
            .declaration(origin)
            .expect("a checked-in declaration binds this origin's readers")
    };
    Record::Frame {
        stream_id: 0,
        origin: origin.to_owned(),
        channel: codec::DECLARATIONS.to_owned(),
        account: String::new(),
        direction: Direction::In,
        kind: 200,
        payload,
    }
}

/// Record [`readers`] for each origin a tape of constructed frames holds, ahead of those frames
/// and inside the run they belong to, stamped at zero as declarations loaded outside a run are.
pub fn declare(writer: &TapeWriter, origins: &[&str]) {
    for origin in origins {
        let stamp = Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        };
        let written = writer
            .append_batch_stamped(vec![(stamp, readers(origin), StorageClass::Permanent)])
            .expect("declaration recorded");
        assert_eq!(written, 1);
    }
}
