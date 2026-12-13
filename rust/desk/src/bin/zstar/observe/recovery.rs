//! One rolling producer per tape. Submission intent survives a lost socket
//! acknowledgement. Only the replayed, verified manifest consumes it.
use super::*;
use std::fs::{self, File};
use tape::blob::sha256_bytes;

fn io(e: std::io::Error) -> String { e.to_string() }

#[derive(Deserialize,serde::Serialize,PartialEq,Eq)]
#[serde(deny_unknown_fields)]
struct Intent {
    tape:[u8;32], plan:[u8;32], cut:u64, deadline:u64, manifest:[u8;32],
}

pub(super) struct Guard<'a> {
    dir:&'a Path,
    tape:[u8;32],
    plan:[u8;32],
    _lock:File,
}

fn verify(path:&Path, journal:&Journal, plan:[u8;32])->Result<Option<u64>,String>{
    let raw=match fs::read(path){
        Ok(raw)=>raw,
        Err(e) if e.kind()==std::io::ErrorKind::NotFound=>return Ok(None),
        Err(e)=>return Err(io(e)),
    };
    let p:Intent=serde_json::from_slice(&raw).map_err(|e|e.to_string())?;
    if p.tape!=journal.tape_identity() || p.plan!=plan{return Err("foreign pending issue".into())}
    let mut matches=journal.entries().iter().filter(|x|{
        let issue=&x.issue;
        issue.manifest_sha256==p.manifest && issue.manifest.cut==p.cut && issue.manifest.observation.as_ref().is_some_and(|o|o.plan_sha256==plan && o.before_ns==p.deadline)
    });
    let seq=matches.next().ok_or("unreconciled rolling submission: no matching committed receipt; refusing retry")?.issue.seq;
    if matches.next().is_some(){return Err("duplicate rolling receipt".into())}
    Ok(Some(seq))
}

fn approve(input:&mut impl BufRead,expected:&str)->Result<(),String>{
    let mut line=String::new();
    input.read_line(&mut line).map_err(io)?;
    if line!=expected{return Err("issuer handshake refused".into())}
    Ok(())
}

pub(super) fn status(dir:&Path,journal:&Journal,next:u64,program:&Program)->Result<Value,String>{
        let plan=program.plan_sha256();
        let tape=journal.tape_identity();
        let cut=journal.desk().view().cut_u64();
        let path=dir.join(".rolling-pending");
        let recovered=verify(&path,journal,plan)?;
        let mut history=journal.entries().iter().filter_map(|x|{
            let o=x.issue.manifest.observation.as_ref()?;
            (o.plan_sha256==plan).then_some((x.issue.seq,o.before_ns))
        });
        let issues=history.clone().count();
        let prior=history.next_back();
        let p=digest_hex(&plan);let t=digest_hex(&tape);
        let now=journal.desk().view().last_stamp().ok_or("empty rolling journal")?.wall_ns;
        Ok(json!({
            "plan":p, "tape":t, "cut":cut, "issues":issues,
            "empty_windows":journal.empty_windows(plan).collect::<Vec<_>>(),
            "reconciled":true, "last_issue":prior.map(|x|x.0),
            "last_before_ns":prior.map(|x|x.1), "recovered_issue":recovered,
            "next_before_ns":next, "missed":now.max(tape::clock::now().wall_ns)>=next,
        }))
}
impl<'a> Guard<'a>{
    pub(super) fn start(dir:&'a Path, bytes:&[u8],journal:&Journal,next:u64,program:&Program,output:&mut impl Write)->Result<Self,String>{
        let plan=program.plan_sha256();
        if sha256_bytes(bytes)!=plan {return Err("plan differs from parsed program".into());}
        let startup = status(dir, journal, next, program)?;
        if startup["missed"]!=false {return Err(format!("missed rolling issue ending {next}"));}
        let tape=journal.tape_identity();
        let cut=journal.desk().view().cut_u64();
        let path=dir.join(".rolling-pending");
        let recovered=startup["recovered_issue"].as_u64();
        let p=digest_hex(&plan);let t=digest_hex(&tape);
        writeln!(output,"{startup}").and_then(|()|output.flush()).map_err(io)?;
        if let Some(mode)=std::env::var_os("SEMARB_SUPERVISED_ISSUER") {
            if mode!="1"{return Err("invalid issuer supervision mode".into())}
            approve(&mut std::io::stdin().lock(), &format!("FOLLOW {p} {t} {cut}\n"))?;
        }
        let lock=File::options().create(true).truncate(false).write(true).open(dir.join(".rolling-lock")).map_err(io)?;
        lock.try_lock().map_err(|e|format!("another rolling issuer: {e}"))?;
        if verify(&path,journal,plan)?!=recovered{return Err("pending issue changed during startup".into())}
        let guard=Self{dir,tape,plan,_lock:lock};
        if recovered.is_some(){guard.clear()?;}
        if journal.desk().blob_store().put(bytes).map_err(io)?!=plan{return Err("plan digest mismatch".into())}
        Ok(guard)
    }
    pub(super) fn prepare(&self,cut:u64,deadline:u64,manifest:[u8;32])->Result<(),String>{
        if tape::clock::now().wall_ns>=deadline{return Err("portfolio window closed before submit".into())}
        let intent=Intent{tape:self.tape,plan:self.plan,cut,deadline,manifest};
        let file=File::create_new(self.dir.join(".rolling-pending")).map_err(io)?;
        serde_json::to_writer(&file,&intent).map_err(|e|e.to_string())?;
        file.sync_all().map_err(io)?;
        File::open(self.dir).and_then(|f|f.sync_all()).map_err(io)
    }
    pub(super) fn clear(&self)->Result<(),String>{
        fs::remove_file(self.dir.join(".rolling-pending")).map_err(io)?;
        File::open(self.dir).and_then(|f|f.sync_all()).map_err(io)
    }
}

#[cfg(test)] mod tests{
    use super::*;
    #[test]fn exact_handshake(){
        let expected="FOLLOW a b 17\n";
        assert!(approve(&mut expected.as_bytes(),expected).is_ok());
        for input in ["","FOLLOW a b 17","FOLLOW b a 17\n","FOLLOW a b 18\n"]{assert!(approve(&mut input.as_bytes(),expected).is_err());}
    }

    #[test]
    fn reconciliation_and_startup_bind_completion_to_the_replayed_program() -> Result<(), String> {
        use tape::{
            clock::Stamp,
            record::{Direction, Record},
            retention::StorageClass,
            store::{TapeConfig, TapeWriter},
        };
        let dir = std::env::temp_dir().join(format!(
            "issuer-status-{}-{}", std::process::id(), tape::clock::now().monotonic_ns
        ));
        let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
        intake::fixture::declare(&writer, &["issuer_document"]);
        let first = 1_796_745_600_000_000_000_u64;
        let record = Record::Frame {
            origin: "issuer_document".into(),
            channel: "https://weather.com/kalshi/api/climate/primary?date=2026-12-04".into(),
            stream_id: 1, kind: 200, direction: Direction::In, account: String::new(),
            payload: include_bytes!("../../../../../reading/tests/fixtures/2026-12-04.json").to_vec(),
        };
        let stamp = Stamp { wall_ns: first, monotonic_ns: writer.next_seq().0 };
        writer.append_batch_stamped(vec![(stamp, record, StorageClass::Permanent)]).unwrap();
        let mut journal = Journal::audit(&dir, None)?;
        let mut raw = json!({
            "schema":4,"role":"public","first_ns":first,"period_ns":100,"width_ns":100,
            "cadence_ns":100,"windows_per_period":1,"risk":"1/20","floor":"1/2",
            "learning_rate":0.001,"claims":[],"payouts":[],
            "group":{"unit":["asset","USD"],"buy":true,"lots":1,"condition":"limit_ioc","native":true,"sweep":true},
            "portfolio":{"estimator_sha256":vec![3u8;32],"horizon_ns":600,"orders":[],"groups":[],"scenarios":[],
                "transport":{"write_ns":1,"arrival_ns":2,"max_age_ns":2,"issuer_clock_error_ns":0,
                    "opportunity_cost":"0",
                    "receipt_clock":{"origins":["ibkr"],"max_lag_ns":1}}}
        });
        let bytes = serde_json::to_vec(&raw).unwrap();
        let program = Program::parse(&bytes)?;
        let next = program.reconcile_rolling(&mut journal)?;
        let row = status(&dir, &journal, next, &program)?;
        assert_eq!(row["plan"], digest_hex(&sha256_bytes(&bytes)));
        // The status states no ceiling: no plan field can cap the mass
        // that observed trials earn.
        assert!(row.get("completion_protocol").is_none());

        raw["portfolio"]["transport"]["arrival_ns"] = json!(3);
        raw["portfolio"]["transport"]["max_age_ns"] = json!(3);
        let other = Program::parse(&serde_json::to_vec(&raw).unwrap())?;
        let mut output = Vec::new();
        let start = Guard::start(&dir, &bytes, &journal, next, &other, &mut output);
        assert!(matches!(start, Err(e) if e == "plan differs from parsed program"));
        assert!(output.is_empty());
        assert!(!dir.join(".rolling-lock").exists());
        // A plan that states a violation bound, a contamination share or
        // a drift is refused at parse: those fields do not exist.
        for (at, field) in [("transport", "drift"), ("transport", "late_or_rejected"),
            ("transport", "displacement"), ("transport", "unpaid_at_horizon"),
            ("transport", "paid_drift"), ("", "recovery_drift")] {
            let mut stated = raw.clone();
            if at.is_empty() { stated["portfolio"][field] = json!("0"); }
            else { stated["portfolio"][at][field] = json!("0"); }
            assert!(Program::parse(&serde_json::to_vec(&stated).unwrap()).is_err(), "{field}");
        }
        for field in ["contamination", "rank_drift"] {
            let mut stated = raw.clone();
            stated[field] = json!("1/2");
            assert!(Program::parse(&serde_json::to_vec(&stated).unwrap()).is_err(), "{field}");
        }
        let mut stated = raw.clone();
        stated["portfolio"]["transport"]["receipt_clock"]["violation"] = json!("0");
        assert!(Program::parse(&serde_json::to_vec(&stated).unwrap()).is_err());
        fs::remove_dir_all(&dir).unwrap();
        Ok(())
    }
}
