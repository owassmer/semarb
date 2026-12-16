//! Build a reader edition's witness ([`reading::semantic::witness`]) from its recorded inputs.
//!
//! `witness_pack INPUTS EDITION`: INPUTS is `rows/evidence/fixtures/witness`, EDITION
//! `deploy/system-one`. Writes `EDITION/<sha256>` and prints the digest, which the edition's
//! `manifest.json` names under `"witness"`. The venue's replies are decoded as this build's
//! declarations read them, which are folded first, as a tape's are.
use exact::num::Q;
use reading::semantic::{observed::Carried, witness::Witness};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const USAGE: &str = "witness_pack INPUTS EDITION";

/// The venue whose settlements are witnessed.
const WITNESSED_VENUE: &str = "kalshi";

/// Each family whose fixing a CF Benchmarks real-time index settles, by its Kalshi series, with
/// its events at the two instants it settled at: 2026-12-14T06:00Z (1 AM EST) and
/// 2026-12-16T16:00Z (11 AM EST), named as the venue names an hourly event and a quarter-hour one.
const FAMILIES: [(&str, [&str; 2]); 17] = [
    ("KXBTCD", HOURLY), ("KXETHD", HOURLY), ("KXSOLD", HOURLY), ("KXXRPD", HOURLY), ("KXDOGED", HOURLY),
    ("KXHYPED", HOURLY), ("KXBTC", HOURLY), ("KXETH", HOURLY), ("KXSOLE", HOURLY), ("KXXRP", HOURLY),
    ("KXDOGE", HOURLY), ("KXBTC15M", QUARTER), ("KXETH15M", QUARTER), ("KXSOL15M", QUARTER),
    ("KXXRP15M", QUARTER), ("KXDOGE15M", QUARTER), ("KXHYPE15M", QUARTER),
];
const HOURLY: [&str; 2] = ["26DEC1401", "26DEC1611"];
const QUARTER: [&str; 2] = ["26DEC140100", "26DEC161100"];
/// Every whole-second value Kalshi relayed of each index over the minute before each instant.
const RELAYED: [&str; 2] = ["relayed_20261214T0600Z.json", "relayed_20261216T1600Z.json"];
// classified(wire_fact): 2026-12-16T16:30:00Z in nanoseconds, the instant the witness's frames are folded at, after both settlements
const FOLDED_AT_NS: u64 = 1_797_438_600_000_000_000;
// classified(wire_fact): milliseconds in one second
const MS_PER_S: i64 = 1000;

fn read(path: &Path) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let inputs = PathBuf::from(args.next().ok_or(USAGE)?);
    let edition = PathBuf::from(args.next().ok_or(USAGE)?);
    let mut frames = Vec::new();
    let mut push = |origin: &str, channel: &str, payload: &[u8]| -> Result<(), String> {
        let events = codec::declared_frame(origin, channel, "", 1, payload).map_err(|e| e.to_string())?;
        let folded = u64::try_from(frames.len()).map_err(|_| "too many frames")?;
        frames.push((view::Stamp { wall_ns: FOLDED_AT_NS, monotonic_ns: folded }, events));
        Ok(())
    };
    // The witnessed venue's own declarations: what its replies are read under.
    let sources = codec::terms::locate_sources_dir().ok_or("no rows/sources")?;
    for frame in codec::provenance::load_scoped_bundle(&sources, |_| false).map_err(|e| e.to_string())?.frames {
        if frame.origin == WITNESSED_VENUE {
            push(&frame.origin, &frame.channel, &frame.payload)?;
        }
    }
    for (family, _) in FAMILIES {
        push(WITNESSED_VENUE, "rest/series", &read(&inputs.join(format!("series_{family}.json")))?)?;
    }
    for instant in 0..2 {
        for (family, events) in FAMILIES {
            let reply = read(&inputs.join(format!("events_settled_{family}-{}.json", events[instant])))?;
            push(WITNESSED_VENUE, "rest/events_settled", &reply)?;
        }
    }
    let mut carried = Carried::new();
    for name in RELAYED {
        let rows: Vec<(String, i64, String)> =
            serde_json::from_slice(&read(&inputs.join(name))?).map_err(|e| format!("{name}: {e}"))?;
        let mut by: BTreeMap<String, BTreeMap<i64, Q>> = BTreeMap::new();
        for (index, ms, value) in rows {
            if ms.rem_euclid(MS_PER_S) != 0 {
                return Err(format!("{name}: {index} at {ms} ms is no whole second"));
            }
            let value = exact::decimal::read(value.as_bytes(), exact::decimal::Exponents::None)
                .ok_or_else(|| format!("{name}: {index} at {ms}: {value} is no decimal"))?;
            if by.entry(index.clone()).or_default().insert(ms.div_euclid(MS_PER_S), value).is_some() {
                return Err(format!("{name}: {index} states {ms} twice"));
            }
        }
        for (index, seconds) in by {
            let (Some(&first), Some(&last)) = (seconds.keys().next(), seconds.keys().next_back()) else { continue };
            let values = (first..=last).map(|s| seconds.get(&s).cloned()).collect();
            carried.push(("cf benchmarks".to_owned(), index, first, values));
        }
    }
    let witness = Witness {
        sources: vec![
            "kalshi GET /trade-api/v2/series and /events?with_nested_markets=true, 2026-12-16T20:00Z".to_owned(),
            "tape 0536Z cfbenchmarks_value 2026-12-14T05:58:58Z-06:00:01Z".to_owned(),
            "tape-20261216T154546Z cfbenchmarks_value 2026-12-16T15:58:58Z-16:00:01Z".to_owned(),
        ],
        frames,
        carried,
    };
    let bytes = witness.bytes();
    let name: String = Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    let out = edition.join(&name);
    std::fs::write(&out, &bytes).map_err(|e| format!("{}: {e}", out.display()))?;
    let values: usize = witness.carried.iter().map(|(_, _, _, v)| v.iter().filter(|x| x.is_some()).count()).sum();
    println!(
        "{name} {} bytes: {} frames, {} values of {} series",
        bytes.len(),
        witness.frames.len(),
        values,
        witness.carried.len()
    );
    Ok(())
}
