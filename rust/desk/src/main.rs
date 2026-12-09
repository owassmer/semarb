//! Desk CLI: read-only inspection, live tape following, account tie-out, and rulebook compilation.
//!
//! ```text
//! desk count TAPE
//! desk follow TAPE
//! desk books TAPE
//! desk reconcile TAPE
//! desk rulebooks TAPE
//! desk streams TAPE
//! ```

use std::env;
use std::path::Path;
use std::process::ExitCode;
use std::thread;
use std::time::Duration;

use desk::Desk;
use exact::fees::CashCheck;
use exact::num::{Mag, PosMag, Sign, Q};
use latent::Latent;
use reading::corpus::Corpus;
use reading::rules::Compiled;

const USAGE: &str = "usage: desk <count|follow|books|reconcile|rulebooks|streams> TAPE";

fn format_mag(m: &Mag) -> String {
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

fn format_q(val: &Q) -> String {
    match val {
        Q::Zero => "0".to_owned(),
        Q::Of { sign, size } => {
            let prefix = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            format!(
                "{prefix}{}/{}",
                format_mag(size.numer().as_mag()),
                format_mag(size.denom().as_mag())
            )
        }
    }
}

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let cmd = args.next().ok_or_else(|| USAGE.to_owned())?;
    let tape_arg = args.next().ok_or_else(|| USAGE.to_owned())?;
    let tape_dir = Path::new(&tape_arg);

    let mut desk =
        Desk::open(tape_dir, Latent::new(1)).map_err(|err| format!("open desk: {err}"))?;

    match cmd.as_str() {
        "count" => {
            desk.catch_up().map_err(|err| err.to_string())?;
            let c = desk.counts();
            println!(
                "records={} events={} stepped={} decode_errors={} listings={} books={} accounts={} subjects={}",
                c.records,
                c.events,
                c.stepped,
                c.decode_errors,
                desk.view().listings().len(),
                desk.view().books().len(),
                desk.view().accounts().len(),
                desk.state().len()
            );
            for (origin, count) in &c.by_origin {
                println!("  origin={origin} frames={count}");
            }
        }
        "streams" => {
            desk.catch_up().map_err(|err| err.to_string())?;
            for ((origin, channel), count) in &desk.counts().by_channel {
                println!("{origin}\t{channel}\t{count}");
            }
        }
        "books" => {
            desk.catch_up().map_err(|err| err.to_string())?;
            println!("books={}", desk.view().books().len());
            for book in desk.view().books().values().take(50) {
                let code = String::from_utf8_lossy(book.listing.id().code());
                println!(
                    "  {} {} bids={} asks={} seq={:?}",
                    book.origin,
                    code,
                    book.bids.len(),
                    book.asks.len(),
                    book.last_sequence
                );
            }
        }
        "reconcile" => {
            desk.catch_up().map_err(|err| err.to_string())?;
            for ledger in desk.view().accounts().values() {
                let asset = String::from_utf8_lossy(ledger.asset.id().code());
                let status = match ledger.reconcile() {
                    None => "no_attested_balance".to_owned(),
                    Some(CashCheck::Reconciled { balance, postings }) => {
                        format!("RECONCILED balance={} postings={postings}", format_q(&balance))
                    }
                    Some(CashCheck::Residual {
                        computed,
                        attested,
                        residual,
                        postings,
                    }) => format!(
                        "RESIDUAL computed={} attested={} residual={} postings={postings}",
                        format_q(&computed),
                        format_q(&attested),
                        format_q(&residual)
                    ),
                };
                println!(
                    "origin={} account={} asset={} fills={} orders={} {status}",
                    ledger.origin,
                    ledger.account,
                    asset,
                    ledger.fills.len(),
                    ledger.orders.len()
                );
            }
        }
        "rulebooks" => {
            desk.catch_up().map_err(|err| err.to_string())?;
            let corpus = Corpus::default();
            let compiled = Compiled::at(desk.view(), &corpus);
            println!(
                "declarations={} shared_values={} supplied_documents={}",
                compiled.declarations,
                compiled.shared_values.len(),
                compiled.supplied_documents.len()
            );
        }
        "follow" => {
            loop {
                let n = desk.catch_up().map_err(|err| err.to_string())?;
                if n > 0 {
                    let c = desk.counts();
                    println!(
                        "records={} events={} listings={} books={} subjects={}",
                        c.records,
                        c.events,
                        desk.view().listings().len(),
                        desk.view().books().len(),
                        desk.state().len()
                    );
                }
                thread::sleep(Duration::from_millis(250));
            }
        }
        other => return Err(format!("unknown command {other:?}; {USAGE}")),
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("desk: {err}");
            ExitCode::FAILURE
        }
    }
}
