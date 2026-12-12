//! Bounded read-only transport control. Build against the workspace capture and tape
//! libraries. Only the derived-output listener is bound; no order or exchange client.
use std::{io::{self,BufRead},sync::Arc,path::PathBuf};
use tape::{record::{Record,Direction},store::{TapeConfig,TapeWriter},submission::Submissions};
fn main()->Result<(),Box<dyn std::error::Error>>{
    let dir=PathBuf::from(std::env::args_os().nth(1).ok_or("new tape directory")?);
    std::fs::create_dir(&dir)?;
    let writer=Arc::new(TapeWriter::open(&dir,TapeConfig::unbounded())?);
    let server=Submissions::bind_decisions(&dir)?;
    let clock=tape::clock::now();
    writer.append_durable(Record::Began{run_id:clock.wall_ns,monotonic_clock:tape::clock::MONOTONIC_CLOCK.into(),binary_sha256:tape::blob::sha256_bytes(&std::fs::read(std::env::current_exe()?)?)})?;
    let stop=capture::StopSignal::new();
    let (signal,output)=(stop.clone(),writer.clone());
    let worker=std::thread::spawn(move||capture::decisions::serve(server,output,signal));
    println!("ready");
    for line in io::stdin().lock().lines(){
        let line=line?;
        let mut parts=line.splitn(3,'\t');
        let origin=parts.next().ok_or("origin")?.to_owned();
        let channel=parts.next().ok_or("channel")?.to_owned();
        let payload=std::fs::read(parts.next().ok_or("response")?)?;
        let receipt=writer.append_durable(Record::Frame{stream_id:writer.next_seq().0,origin,channel,account:String::new(),direction:Direction::In,kind:200,payload})?;
        println!("{} {}",receipt.seq.0,receipt.stamp.wall_ns);
    }
    stop.trigger("end of read-only control");
    worker.join().map_err(|_|"listener failed")?;
    writer.close("end of control")?;
    Ok(())
}
