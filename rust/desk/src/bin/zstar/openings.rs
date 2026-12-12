//! First *observations*, not an inferred venue history. The same listing can trade before its
//! declaration arrives. A ticker is not a depth snapshot. Keep every listing in the union,
//! including those with a print but no book, and never join across a recorder restart.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

use exact::name::Agreement;
use exact::schema::{BookExtent, ParamValue};
use intake::Fold;
use tape::record::Record;
use tape::store::TapeReader;
use view::{Event, Stamp};

use super::{field, int_text, resident_mib, text, ReceiptWindow};

#[derive(Clone, Copy)]
struct Receipt {
    cut: u64,
    stamp: Stamp,
}

#[derive(Default)]
struct Observations {
    declaration: Option<Receipt>,
    schedule: Option<(Receipt, String)>,
    revised_open: bool,
    top: Option<Receipt>,
    snapshot: Option<Receipt>,
    print: Option<Receipt>,
}

#[derive(Default)]
struct Inventory(HashMap<Vec<u8>, HashMap<Vec<u8>, Observations>>);

impl Inventory {
    fn listing(&mut self, name: &Agreement) -> &mut Observations {
        let id = name.id();
        if !self.0.contains_key(id.registry()) {
            self.0.insert(id.registry().to_vec(), HashMap::new());
        }
        let codes = self
            .0
            .get_mut(id.registry())
            .expect("registry just inserted");
        if !codes.contains_key(id.code()) {
            codes.insert(id.code().to_vec(), Observations::default());
        }
        codes.get_mut(id.code()).expect("listing just inserted")
    }

    fn observe(&mut self, at: Receipt, event: &Event) {
        if let Event::ListingDeclared {
            listing, params, ..
        } = event
        {
            let row = self.listing(listing);
            row.declaration.get_or_insert(at);
            for p in params {
                if p.quantity.id().registry() == b"term" && p.quantity.id().code() == b"open_time" {
                    if let ParamValue::Instant { value } = &p.value {
                        let open = int_text(value.ticks_ns());
                        if let Some((_, original)) = &row.schedule {
                            row.revised_open |= open != *original;
                        } else {
                            row.schedule = Some((at, open));
                        }
                    }
                }
            }
        } else if let Event::TradePrint { listing, .. } = event {
            self.listing(listing).print.get_or_insert(at);
        } else if let Event::BookSnapshot {
            listing, extent, ..
        } = event
        {
            let row = self.listing(listing);
            match extent {
                BookExtent::Top => row.top.get_or_insert(at),
                BookExtent::Full => row.snapshot.get_or_insert(at),
            };
        }
    }

    fn write(self, out: &mut impl Write, tape_id: &str, run_id: u64) -> std::io::Result<()> {
        write!(
            out,
            "tape_id,run_id,registry,code,first_open_ns,revised_open"
        )?;
        for name in ["declaration", "schedule", "top", "snapshot", "print"] {
            write!(out, ",{name}_cut,{name}_wall_ns,{name}_mono_ns")?;
        }
        writeln!(out)?;
        let mut counts = [0_u64; 5];
        let mut listings = 0;
        let mut late = 0;
        let mut absent = 0;
        let ordered: BTreeMap<_, _> = self.0.into_iter().collect();
        for (registry, codes) in ordered {
            let mut sorted: Vec<_> = codes.into_iter().collect();
            sorted.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            for (code, row) in sorted {
                listings += 1;
                if let Some(print) = row.print {
                    match row.snapshot {
                        Some(book) => late += u64::from(book.cut > print.cut),
                        None => absent += 1,
                    }
                }
                let (schedule, open) = match row.schedule {
                    Some((at, value)) => (Some(at), value),
                    None => (None, String::new()),
                };
                write!(
                    out,
                    "{},{run_id},{},{},{open},{}",
                    field(tape_id),
                    field(&text(&registry)),
                    field(&text(&code)),
                    row.revised_open
                )?;
                for (i, at) in [row.declaration, schedule, row.top, row.snapshot, row.print]
                    .into_iter()
                    .enumerate()
                {
                    if let Some(at) = at {
                        counts[i] += 1;
                        write!(
                            out,
                            ",{},{},{}",
                            at.cut, at.stamp.wall_ns, at.stamp.monotonic_ns
                        )?;
                    } else {
                        write!(out, ",,,")?;
                    }
                }
                writeln!(out)?;
            }
        }
        eprintln!("openings: {listings} listings; declaration/schedule/top/snapshot/print counts {counts:?}; first snapshot after first print {late}; printed without observed snapshot {absent}");
        Ok(())
    }
}

pub(super) fn export(
    tape: &Path,
    out: &Path,
    duration: u64,
    start_cut: u64,
    channels: &BTreeSet<(String, String)>,
) -> Result<(), String> {
    let io = |e: std::io::Error| e.to_string();
    let tape_id = std::fs::read_to_string(tape.join(".tape_id")).map_err(io)?;
    let mut reader = TapeReader::open_at_run(tape, tape::record::Seq(start_cut)).map_err(io)?;
    let mut fold = Fold::with_blob_store(reader.blob_store());
    let mut inventory = Inventory::default();
    let mut window = ReceiptWindow {
        next_cut: start_cut,
        ..ReceiptWindow::new(Some(duration))
    };
    let mut excluded = 0_u64;
    let mut seen = BTreeSet::new();
    while let Some(env) = reader.read_next().map_err(io)? {
        if env.seq.0 == start_cut && !matches!(env.record, Record::Began { .. }) {
            return Err(format!(
                "cut {start_cut} is not the beginning of a capture run"
            ));
        }
        if !window.contains(&env)? {
            break;
        }
        if env.seq.0 % 1_000_000 == 0 {
            let rss = resident_mib();
            eprintln!("openings: cut {}, RSS {rss:?} MiB", env.seq.0);
            if rss.is_some_and(|mb| mb > 2200) {
                return Err("opening audit exceeded 2,200 MiB resident".to_owned());
            }
        }
        let Record::Frame {
            origin, channel, ..
        } = &env.record
        else {
            continue;
        };
        let key = (origin.clone(), channel.clone());
        if !channels.is_empty() && !channels.contains(&key) {
            excluded += 1;
            continue;
        }
        seen.insert(key);
        let result = fold.take_projected(&env, |_| false);
        if let Some(err) = result.decode_error {
            return Err(format!("cut {}: {err:?}", env.seq.0));
        }
        let at = Receipt {
            cut: result.cut,
            stamp: result.stamp,
        };
        for event in &result.events {
            inventory.observe(at, event);
        }
    }
    window.finish()?;
    eprintln!("openings: channels {seen:?}; {excluded} excluded frames");
    if !channels.is_subset(&seen) {
        return Err(format!(
            "requested channels not observed: {:?}",
            channels.difference(&seen)
        ));
    }
    let run = window.run.ok_or("no Began record on tape")?;
    let mut partial = out.as_os_str().to_os_string();
    partial.push(".partial");
    let mut writer = BufWriter::new(File::create(&partial).map_err(io)?);
    inventory
        .write(&mut writer, tape_id.trim(), run)
        .map_err(io)?;
    writer.flush().map_err(io)?;
    drop(writer);
    std::fs::rename(partial, out).map_err(io)
}
