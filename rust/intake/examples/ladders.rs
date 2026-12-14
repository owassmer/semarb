//! `ladders TAPE BLOBS UNTIL` folds the first UNTIL receipts of TAPE through one publisher, as
//! capture's fold publishes them, and prints the chain and then every book and every top of
//! book whole: one line each, its socket, sequence, epoch, cut and both ladders as exact
//! fractions. Two builds of the fold that print the same lines (sorted) on a real tape hold
//! the same market at that receipt.
use std::env;
use std::path::Path;
use std::process::ExitCode;

use exact::num::{Mag, PosMag, Sign, Q};
use intake::bus::Publisher;
use intake::Fold;
use tape::blob::BlobStore;
use tape::store::TapeReader;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn mag(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    let ten = PosMag::from_u64(10).expect("10 != 0");
    let mut digits = Vec::new();
    let mut cur = m.clone();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        let d = match dr.rem {
            Mag::Small { value } => u8::try_from(value).expect("digit < 10"),
            Mag::Wide { .. } => unreachable!("mod 10 fits u64"),
        };
        digits.push(b'0' + d);
        cur = dr.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("ascii")
}

fn q(val: &Q) -> String {
    match val {
        Q::Zero => "0".to_owned(),
        Q::Of { sign, size } => {
            let prefix = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            format!("{prefix}{}/{}", mag(size.numer().as_mag()), mag(size.denom().as_mag()))
        }
    }
}

fn side(levels: impl Iterator<Item = (Q, Q)>) -> String {
    let parts: Vec<String> = levels.map(|(p, s)| format!("{}@{}", q(&s), q(&p))).collect();
    format!("{}[{}]", parts.len(), parts.join(","))
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let usage = "ladders TAPE BLOBS UNTIL";
    let tape = args.first().ok_or(usage)?;
    let blobs = args.get(1).ok_or(usage)?;
    let until: u64 = args.get(2).ok_or(usage)?.parse().map_err(|_| "UNTIL is a count of receipts")?;
    let store = BlobStore::new(Path::new(blobs).to_path_buf());
    let mut publisher = Publisher::new(Fold::with_blob_store(store));
    let mut reader = TapeReader::open(Path::new(tape)).map_err(|err| format!("open the tape: {err}"))?;
    let mut taken = 0u64;
    while taken < until {
        let Some(env) = reader.read_next().map_err(|err| format!("read the tape at {:?}: {err}", reader.next_seq()))? else {
            break;
        };
        publisher.take(&env).map_err(|err| format!("fold {:?}: {err}", env.seq))?;
        taken += 1;
    }
    println!("end {taken} {}", hex(&publisher.chain()));
    let market = &publisher.folded().market;
    let of = |l: exact::schema::BookLevel| (l.price, l.qty);
    for cell in market.cells() {
        let name = format!(
            "{} {}/{}",
            cell.origin,
            hex(cell.listing.id().registry()),
            String::from_utf8_lossy(cell.listing.id().code())
        );
        let line = |kind: &str, b: &view::market::SocketBook| {
            println!(
                "{kind} {name} stream={} seq={:?} epoch={} cut={} bids={} asks={}",
                b.stream_id,
                b.last_sequence,
                b.epoch,
                b.cut,
                side(b.bids.iter().map(of)),
                side(b.asks.iter().map(of)),
            );
        };
        if let Some(b) = &cell.book {
            line("book", b);
        }
        for b in cell.alternates() {
            line("alt", b);
        }
        if let Some(t) = &cell.top {
            println!(
                "top {name} stream={} seq={:?} epoch={} cut={} bids={} asks={}",
                t.stream_id,
                t.sequence,
                t.epoch,
                t.cut,
                side(t.bids.iter().map(of)),
                side(t.asks.iter().map(of)),
            );
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(reason) => {
            eprintln!("ladders: {reason}");
            ExitCode::FAILURE
        }
    }
}
