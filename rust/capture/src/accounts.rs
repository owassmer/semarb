//! Private production-account selection. No extra report, no network
//! request and no trading authority. The regular fold requires the matching
//! issuer statement and managed roster independently on this same run.
use super::{AtomicU64, BTreeMap, Direction, FeedManifestSpec, Ordering, Record, TapeWriter};
use std::collections::BTreeSet;

fn accounts(raw: &str) -> Result<BTreeSet<(String, String)>, &'static str> {
    // Deserialize the map as individual entries so duplicate origins
    // cannot silently replace an earlier credential scope.
    struct Origins;
    impl<'de> serde::de::Visitor<'de> for Origins {
        type Value = BTreeSet<(String, String)>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("production account selection")
        }
        fn visit_map<M: serde::de::MapAccess<'de>>(
            self,
            mut map: M,
        ) -> Result<Self::Value, M::Error> {
            use serde::de::Error;
            let mut origins = BTreeSet::new();
            let mut selected = BTreeSet::new();
            while let Some((origin, ids)) = map.next_entry::<String, Vec<String>>()? {
                if origin.trim().is_empty() || !origins.insert(origin.clone()) || ids.is_empty() {
                    return Err(M::Error::custom("invalid origin"));
                }
                for id in ids {
                    if id.is_empty()
                        || id.trim() != id
                        || id.chars().any(char::is_control)
                        || !selected.insert((origin.clone(), id))
                    {
                        return Err(M::Error::custom("invalid account"));
                    }
                }
            }
            if selected.is_empty() {
                return Err(M::Error::custom("empty production scope"));
            }
            Ok(selected)
        }
    }
    use serde::de::Deserializer;
    let mut parser = serde_json::Deserializer::from_str(raw);
    let selected = parser
        .deserialize_map(Origins)
        .map_err(|_| "invalid production account selection")?;
    parser
        .end()
        .map_err(|_| "trailing production account data")?;
    Ok(selected)
}
pub(super) fn record(
    writer: &TapeWriter,
    stream: &AtomicU64,
    manifests: &BTreeMap<String, FeedManifestSpec>,
) -> Result<(), &'static str> {
    let Some(raw) = std::env::var_os("SEMARB_PRODUCTION_ACCOUNTS") else {
        return Ok(());
    };
    let selected = accounts(raw.to_str().ok_or("invalid production account selection")?)?;
    if selected.iter().any(|(o, _)| {
        manifests
            .get(o)
            .is_none_or(|m| m.brokerage_session.is_none())
    }) {
        return Err("unknown brokerage account origin");
    }
    let stream_id = stream.fetch_add(1, Ordering::Relaxed);
    for (origin, account) in selected {
        writer
            .append_durable(Record::Frame {
                origin: "capture".into(),
                channel: intake::clearing::DESIGNATION.into(),
                account,
                stream_id,
                direction: Direction::In,
                kind: 1,
                payload: origin.into_bytes(),
            })
            .map_err(|_| "cannot retain production account selection")?;
    }
    Ok(())
}
#[test]
fn selections_are_exact_and_unambiguous() {
    assert_eq!(
        accounts(r#"{"broker":["A","B"],"other":["B"]}"#)
            .unwrap()
            .len(),
        3
    );
    for bad in [
        "{}",
        r#"{"broker":["A"],"broker":["B"]}"#,
        r#"{"broker":["A","A"]}"#,
        r#"{"broker":[" A"]}"#,
        r#"{"broker":[]}"#,
    ] {
        assert!(accounts(bad).is_err());
    }
}
