use super::*;
use desk::outcome::forecast::{append, Basis, Issue, Model, Subject, CELLS};
use intake::{forecast::number, order_wire::format_ratio};
use serde_json::{json, Value};
use std::{fs, io::Write};
use tape::{
    record::{Direction, Record},
    store::{TapeConfig, TapeWriter},
};

struct Fixture {
    path: PathBuf,
    model: Model,
    market: Subject,
    chain: Digest,
}

impl Fixture {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "sa-joint-reader-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        let w = TapeWriter::open(&path, TapeConfig::unbounded()).unwrap();
        let data: Vec<Value> =
            serde_json::from_str(include_str!("../../zstar-state/btc_pair.json")).unwrap();
        let raw = data[0]["body"].as_str().unwrap();
        let body: Value = serde_json::from_str(raw).unwrap();
        let market = &body["markets"][0];
        let receipt = w
            .append(Record::Frame {
                stream_id: 1,
                origin: "kalshi".into(),
                channel: "rest/markets".into(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: raw.as_bytes().to_vec(),
            })
            .unwrap();
        let chain = tape::blob::sha256_bytes(&tape::record::encode_envelope(&receipt).unwrap());
        w.close("read fixture").unwrap();
        drop(w);
        let model = Model {
            tape: desk::source_epoch(&path).unwrap(),
            trained_through: 0,
            weights_sha256: tape::blob::sha256_bytes(raw.as_bytes()),
            prior_sha256: None,
        };
        let market = Subject {
            action_id: chain,
            origin: "kalshi".into(),
            listing: (
                b"kalshi market".to_vec(),
                market["ticker"].as_str().unwrap().as_bytes().to_vec(),
            ),
            book: 1,
            buy: true,
            immediate: true,
            post_only: false,
            limit: format_ratio(&number(market["yes_ask_dollars"].as_str().unwrap()).unwrap()),
            quantity: "1".into(),
            arrival_ns: None,
            horizon_ns: 1,
            basis: Basis::Displayed,
            one_in: 1,
        };
        fs::write(path.join("forecast"), []).unwrap();
        Self {
            path,
            model,
            market,
            chain,
        }
    }

    fn open(&self) -> Reader {
        let mut args = BTreeMap::from([(
            "--zstar-reads".into(),
            self.path.join("forecast").to_str().unwrap().to_owned(),
        )]);
        Reader::open(&self.path, &mut args).unwrap().unwrap()
    }
    fn writer(&self) -> File {
        File::options()
            .append(true)
            .open(self.path.join("forecast"))
            .unwrap()
    }
    fn issue(&self, n: u64) -> Publication {
        let mut subject = self.market.clone();
        subject.action_id = action(n);
        Publication::Issue(Issue {
            monotonic_ns: n,
            evidence: n,
            chain: self.chain,
            model: self.model.clone(),
            orders: vec![subject],
            cells: CELLS.map(|b| (vec![b], "1/4".into())).into(),
            lineage: vec![vec![self.chain]],
            missing_sources: vec![0],
        })
    }
}

fn action(n: u64) -> Digest {
    tape::blob::sha256_bytes(&n.to_le_bytes())
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.path).unwrap()
    }
}

fn record(c: Citation) -> Value {
    json!({"zstar":{"history": c}})
}

#[test]
fn future_short_tail_restart_and_verified_cold_replay() -> Result<(), String> {
    let f = Fixture::new();
    let mut w = f.writer();
    let mut input = f.open();
    // More than the former tail capacity, in reverse order. Every one
    // remains a distinct prospective question.
    let count = 1025;
    for at in (1..=count).rev() {
        append(&mut w, &f.issue(at))?;
    }
    let mut scalar = Vec::new();
    append(
        &mut scalar,
        &json!({"kind":"kalshi:ask:1", "body":{
            "mean": 0.0, "deviation": 1.0, "horizon_ns": 1
        }}),
    )?;
    w.write_all(&scalar[..3]).unwrap();
    assert!(input.poll(1)?.citation.is_none());
    let first = input.poll(2)?.citation.unwrap();
    assert_eq!(first.questions, 1);
    w.write_all(&scalar[3..]).unwrap();
    let mut body = Vec::new();
    append(
        &mut body,
        &Publication::Censored {
            action: action(1),
            horizon_ns: 1,
            evidence: 2,
            label: f.chain,
        },
    )?;
    w.write_all(&body[..body.len() - 1]).unwrap();
    let second = input.poll(3)?.citation.unwrap();
    assert_eq!((second.questions, second.censored), (2, 0));
    let mut resumed = f.open();
    resumed.resume(second)?;
    w.write_all(&body[body.len() - 1..]).unwrap();
    let third = resumed.poll(count + 1)?.citation.unwrap();
    assert_eq!((third.questions, third.censored), (count, 1));
    assert!(input.poll(count + 1)?.citation == Some(third));
    assert!(resumed.poll(count).is_err());
    let mut replay = Replay::open(&f.path)?;
    assert!(replay.restore(&record(first), 2)?.unwrap().citation == Some(first));
    assert!(replay.restore(&record(third), count).is_err());
    assert!(replay.restore(&record(third), count + 1)?.unwrap().citation == Some(third));
    assert!(replay.restore(&record(second), count + 1).is_err());
    let mut forged = third;
    forged.censored += 1;
    assert!(Replay::open(&f.path)?
        .restore(&record(forged), count + 1)
        .is_err());
    let mut source = fs::read(f.path.join("forecast")).unwrap();
    let needle = b"\"mean\":0";
    let at = source
        .windows(needle.len())
        .position(|v| v == needle)
        .unwrap()
        + needle.len()
        - 1;
    source[at] = b'1';
    fs::write(f.path.join("forecast"), &source).unwrap();
    assert!(f.open().resume(third).is_err());
    fs::remove_file(f.path.join("forecast")).unwrap();
    assert!(
        Replay::open(&f.path)?
            .restore(&record(third), count + 1)?
            .unwrap()
            .citation
            == Some(third)
    );
    Ok(())
}

fn outcome(n: u64, at: u64, settlement: Digest, whole: bool, paid: bool) -> Publication {
    Publication::Outcome {
        evidence: at,
        action: action(n),
        horizon_ns: 1,
        fill: action(n + 1),
        settlement,
        whole,
        paid,
    }
}

#[test]
fn withdrawal_fixes_only_the_award_of_a_known_trial() -> Result<(), String> {
    let f = Fixture::new();
    let mut writer = f.writer();
    let mut input = f.open();
    let first = action(2);
    append(&mut writer, &f.issue(1))?;
    append(&mut writer, &outcome(1, 2, first, false, true))?;
    append(
        &mut writer,
        &Publication::Retract {
            settlement: first,
            evidence: 3,
        },
    )?;
    let cited = input.poll(4)?.citation.unwrap();
    assert_eq!((cited.outcomes, cited.withdrawals), (1, 1));
    let mut corrected = f.open();
    corrected.resume(cited)?;
    append(&mut writer, &outcome(1, 4, action(4), false, false))?;
    let correction = corrected.poll(5)?.citation.unwrap();
    assert_eq!(correction.outcomes, 2);
    assert!(
        Replay::open(&f.path)?
            .restore(&record(correction), 5)?
            .unwrap()
            .citation
            == Some(correction)
    );
    append(
        &mut writer,
        &Publication::Retract {
            settlement: action(4),
            evidence: 5,
        },
    )?;
    append(&mut writer, &outcome(1, 6, action(6), true, false))?;
    assert!(corrected.poll(7).is_err());
    Ok(())
}
