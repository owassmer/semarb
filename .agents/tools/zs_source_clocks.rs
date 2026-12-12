//! Independent raw timing control on a public SBE projection. Read the source
//! and RFQ clocks directly and compare against the same physical sequence.
//! Outputs public clock coordinates and reference levels only, never participant IDs.
use std::{
    io::{self, Write},
    path::Path,
};
use tape::record::{Direction, Record};
use tape::store::TapeReader;
fn main() -> io::Result<()> {
    let path = std::env::args().nth(1).expect("public projection");
    let mut tape = TapeReader::open(Path::new(&path))?;
    let mut seq = 0;
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut clocks = io::BufWriter::new(std::fs::File::create_new(
        std::env::args().nth(2).expect("new prefix clock file"),
    )?);
    let (mut wall, mut mono) = (0, 0);
    let mut delayed = [0_u64; 4];
    while let Some(env) = tape.read_next()? {
        let at = env.seq.0;
        assert_eq!(at, seq);
        seq += 1;
        wall = wall.max(env.stamp.wall_ns);
        mono = mono.max(env.stamp.monotonic_ns);
        for (n, threshold) in delayed
            .iter_mut()
            .zip([1, 10_000_000, 1_000_000_000, 10_000_000_000])
        {
            *n += u64::from(mono - env.stamp.monotonic_ns >= threshold);
        }
        for value in [env.stamp.wall_ns, env.stamp.monotonic_ns, wall, mono] {
            clocks.write_all(&value.to_le_bytes())?;
        }
        let Record::Frame {
            origin,
            channel,
            payload: b,
            direction: Direction::In,
            ..
        } = env.record
        else {
            continue;
        };
        if origin != "kalshi" || channel != "ws/v2" || b.len() < 8 || b[4..8] != [1, 0, 1, 0] {
            continue;
        }
        let short = |i: usize| u16::from_le_bytes(b[i..i + 2].try_into().unwrap());
        let int = |i: usize| u32::from_le_bytes(b[i..i + 4].try_into().unwrap());
        let word = |i: usize| i64::from_le_bytes(b[i..i + 8].try_into().unwrap());
        let tag = short(2);
        let native = match tag {
            4 => word(48) * 1_000_000,
            16 | 21 => word(72) * 1_000_000_000 + i64::from(int(80)),
            32 => word(78) * 1_000_000,
            33 => word(40) * 1_000_000,
            _ => continue,
        };
        write!(
            out,
            "{at} {tag} {} {} {} {native}",
            env.stamp.wall_ns,
            env.stamp.monotonic_ns,
            word(24) * 1_000_000
        )?;
        if matches!(tag, 32 | 33) {
            let mut i = 8 + usize::from(short(0));
            if tag == 32 {
                i += 6 + usize::from(short(i)) * usize::try_from(int(i + 2)).unwrap();
            }
            let n = usize::try_from(int(i)).unwrap();
            let id = std::str::from_utf8(&b[i + 4..i + 4 + n]).unwrap();
            let (time, k) = if tag == 32 { (40, 48) } else { (48, 56) };
            write!(
                out,
                " {} {id} {} {}",
                word(time) * 1_000_000,
                b[k],
                word(k + 1)
            )?;
        }
        writeln!(out)?;
    }
    out.flush()?;
    clocks.flush()?;
    eprintln!("records={seq} prefix reversal >=1ns/10ms/1s/10s: {delayed:?}");
    Ok(())
}
