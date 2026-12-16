//! The catalog session's finality deliveries, without a catalog ledger.
use crate::Session;
use tape::record::Envelope;
use view::Key;

/// Decode each tape receipt once, in sequence. This reader keeps only
/// the catalog decoder sessions. Consumers decide when to apply the keys.
pub struct ListingEnds {
    session: Session,
}

impl Default for ListingEnds {
    fn default() -> Self {
        Self {
            session: Session::catalog(),
        }
    }
}

impl ListingEnds {
    /// One key for every applied end, in delivery order, including repeated
    /// ends and those for listings that have never had a market slot.
    pub fn take(&mut self, env: &Envelope) -> Vec<Key> {
        self.session
            .catalog_events(env)
            .iter()
            .filter_map(|event| event.ends().map(|listing| view::scoped_key(listing.id())))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Fold;
    use exact::name::{Agreement, Scoped};
    use tape::{
        clock,
        record::{Direction, Record, Seq},
    };
    use view::{Event, LifecycleKind, Op};

    struct Check {
        catalog: Fold,
        ends: ListingEnds,
        next: Seq,
    }

    impl Check {
        fn take(&mut self, record: Record) -> Vec<Key> {
            let seq = self.next;
            self.next = seq.next();
            let env = Envelope {
                seq,
                record,
                stamp: clock::Stamp {
                    wall_ns: seq.0,
                    monotonic_ns: seq.0,
                },
            };
            let mut expected = Vec::new();
            if self.catalog.reads(&env) {
                let step = self.catalog.take(&env);
                for op in &step.transition.ops {
                    if let Op::Apply { event, .. } = op {
                        if let Some(listing) = event.ends() {
                            expected.push(view::scoped_key(listing.id()));
                        }
                    }
                }
            }
            let received = self.ends.take(&env);
            assert_eq!(received, expected, "catalog receipt {seq:?}");
            received
        }

        fn begin(&mut self, run_id: u64) {
            assert!(self
                .take(Record::Began {
                    run_id,
                    monotonic_clock: clock::MONOTONIC_CLOCK.into(),
                    binary_sha256: [0; 32]
                })
                .is_empty());
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
            for frame in codec::provenance::load_source_bundle(&root).unwrap().frames {
                assert!(self
                    .take(Record::Frame {
                        origin: frame.origin,
                        channel: frame.channel,
                        account: String::new(),
                        direction: Direction::In,
                        stream_id: 0,
                        kind: 200,
                        payload: frame.payload,
                    })
                    .is_empty());
            }
        }
    }

    fn recorded(bytes: &[u8]) -> Record {
        let fixture: serde_json::Value = serde_json::from_slice(bytes).unwrap();
        Record::Frame {
            origin: "kalshi".into(),
            channel: "ws/v2".into(),
            account: String::new(),
            direction: Direction::In,
            stream_id: 7,
            kind: 1,
            payload: serde_json::to_vec(&fixture["payload"]).unwrap(),
        }
    }

    #[test]
    fn listing_ends_match_catalog_across_resets_and_restatement_refusals() {
        let mut check = Check {
            catalog: Fold::new().for_plane(codec::Plane::Catalog),
            ends: ListingEnds::default(),
            next: Seq(0),
        };
        check.begin(1);
        let settled = recorded(include_bytes!(
            "../../../../rows/evidence/fixtures/kalshi/lifecycle_settled.json"
        ));
        let key = (
            b"kalshi market".to_vec(),
            b"KXNBAREB-26DEC06WASNYK-WASKGEORGE18-6".to_vec(),
        );
        for bytes in [
            include_bytes!(
                "../../../../rows/evidence/fixtures/kalshi/lifecycle_determined_binary.json"
            )
            .as_slice(),
            include_bytes!("../../../../rows/evidence/fixtures/kalshi/lifecycle_deactivated.json"),
            include_bytes!("../../../../rows/evidence/fixtures/kalshi/lifecycle_activated.json"),
            include_bytes!(
                "../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
            ),
        ] {
            assert!(check.take(recorded(bytes)).is_empty());
        }
        // One settlement states both a final lifecycle and settlement.
        // Preserve both ops even with no open listing or book.
        assert_eq!(check.take(settled.clone()), [key.clone(), key.clone()]);
        assert_eq!(check.take(settled.clone()), [key.clone(), key.clone()]);
        let mut outbound = settled.clone();
        if let Record::Frame { direction, .. } = &mut outbound {
            *direction = Direction::Out;
        }
        assert!(check.take(outbound).is_empty());
        assert!(check
            .take(Record::Frame {
                origin: "capture".into(),
                channel: "stream/closed".into(),
                account: String::new(),
                direction: Direction::In,
                stream_id: 0,
                kind: 1,
                payload: br#"{"schema":1,"origin":"kalshi","stream_id":7}"#.to_vec(),
            })
            .is_empty());
        assert!(check.take(settled.clone()).is_empty());
        assert!(check
            .take(Record::Stopped {
                reason: "new writer".into()
            })
            .is_empty());
        check.begin(2);
        assert_eq!(check.take(settled), [key.clone(), key]);

        let target = Agreement::of(Scoped::of(b"polymarket-us market", b"aec-cs2-x"));
        let expected = view::scoped_key(target.id());
        let event = Event::LifecycleSignal {
            origin: "polymarket-us".into(),
            target,
            kind: LifecycleKind::Finalized,
            detail: "settled".into(),
            effective_at: None,
        };
        let stated = crate::lifecycle::encode_record(9, 1, &event);
        assert_eq!(check.take(stated.clone()), [expected]);
        let future = crate::lifecycle::encode_record(9, check.next.0, &event);
        assert!(check.take(future).is_empty());
        for field in 0..4 {
            let mut refused = stated.clone();
            if let Record::Frame {
                account,
                stream_id,
                kind,
                direction,
                ..
            } = &mut refused
            {
                match field {
                    0 => *kind = 2,
                    1 => *stream_id = 9,
                    2 => account.push('x'),
                    3 => *direction = Direction::Out,
                    _ => unreachable!(),
                }
            }
            assert!(check.take(refused).is_empty());
        }
    }
}
