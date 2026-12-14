//! An origin's declaration as a tape record: what a recorder writes ahead of an origin's frames
//! so that every frame after it is read by the readers that declaration binds.

use tape::clock::Stamp;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::TapeWriter;

/// The record of `origin`'s checked-in declaration (`rows/sources`, as this build compiled it
/// in) on the declarations channel. Panics where no checked-in declaration binds the origin's
/// readers: a tape built from it would have none of its frames read.
pub fn readers(origin: &str) -> Record {
    let payload = codec::declared()
        .expect("checked-in declarations")
        .declaration(origin)
        .expect("a checked-in declaration binds this origin's readers");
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

/// Record [`readers`] for each origin a tape holds, ahead of those frames and inside the run
/// they belong to, stamped at zero as declarations loaded outside a run are.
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
