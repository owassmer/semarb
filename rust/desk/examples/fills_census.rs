//! What the counted fill laws hold over a recorded tape.
//!
//! `fills_census TAPE EVERY` folds the tape, steps markout's fold and `desk::outcome::fills`
//! beside the view as `decide` does, and every `EVERY` records prints the record, the tape's
//! clock, how many orders were issued on a route with no measured delay, how many kinds of order
//! have been counted, and the labels and whole fills counted in all.
use desk::markout::{latency::Routes, Fold as Markout};
use desk::outcome::fills::Fills;
use intake::Fold as Intake;
use tape::store::TapeReader;

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let (Some(tape), Some(every)) = (args.next(), args.next()) else {
        return Err("usage: fills_census TAPE EVERY".into());
    };
    let every: u64 = every.parse().map_err(|_| "EVERY is a count of records")?;
    if every == 0 {
        return Err("EVERY is a count of records".into());
    }
    let mut reader = TapeReader::open(std::path::Path::new(&tape)).map_err(|e| e.to_string())?;
    let mut fold = Intake::with_blob_store(reader.blob_store());
    let mut panel = Markout::new(vec![1], Routes::default())?
        .fills_alone()
        .one_at_a_time()
        .at_arrival_only();
    let mut fills = Fills::default();
    let mut spent = [std::time::Duration::ZERO; 4];
    let mut issued = 0u64;
    while let Some(env) = reader.read_next().map_err(|e| e.to_string())? {
        let t0 = std::time::Instant::now();
        let step = fold.take(&env);
        let t1 = std::time::Instant::now();
        panel
            .routes_mut()
            .observe(&intake::bus::Receipt::of(&env.record), &step)?;
        let t2 = std::time::Instant::now();
        let items = panel.step(fold.folded(), &step.transition)?;
        let t3 = std::time::Instant::now();
        issued += u64::try_from(items.len()).map_err(|_| "a count")?;
        for item in &items {
            fills.observe(item, panel.routes_mut());
        }
        fills.observe_settlement(fold.view(), &step);
        let t4 = std::time::Instant::now();
        spent[0] += t1 - t0;
        spent[1] += t2 - t1;
        spent[2] += t3 - t2;
        spent[3] += t4 - t3;
        if env.seq.0 % every == 0 {
            let (mut labels, mut whole, mut paid_l, mut paid_w, mut unp_l, mut unp_w) =
                (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
            for count in fills.kinds().values() {
                labels += count.labels;
                whole += count.whole;
                paid_l += count.paid_labels;
                paid_w += count.paid_whole;
                unp_l += count.unpaid_labels;
                unp_w += count.unpaid_whole;
            }
            println!(
                "record {} wall_ns {} unmeasured {} kinds {} labels {} whole {} settled_paid {}/{} unpaid {}/{} | items {} seconds: fold {:.1} routes {:.1} markout {:.1} fills {:.1}",
                env.seq.0,
                env.stamp.wall_ns,
                fills.unmeasured,
                fills.kinds().len(),
                labels,
                whole,
                paid_w,
                paid_l,
                unp_w,
                unp_l,
                issued,
                spent[0].as_secs_f64(),
                spent[1].as_secs_f64(),
                spent[2].as_secs_f64(),
                spent[3].as_secs_f64(),
            );
            let routes = panel.routes_mut().report();
            println!("arrival evidence through {} {}",env.seq.0,routes["round_trips"]);
            let _ = std::io::Write::flush(&mut std::io::stdout());
        }
    }
    // The kinds with the most orders counted, and the least a whole fill of each can be at a
    // thousandth of risk.
    let mut top: Vec<(&desk::outcome::fills::Kind, &desk::outcome::fills::Count)> =
        fills.kinds().iter().collect();
    top.sort_by_key(|(_, c)| std::cmp::Reverse(c.labels));
    let alpha = exact::num::Q::from_u64_ratio(
        exact::num::Sign::Pos,
        1,
        exact::num::PosMag::from_u64(1000).ok_or("a thousand")?,
    );
    for (kind, count) in top.iter().take(40) {
        let lower = desk::markout::bound::bound(count.labels, count.whole, &alpha)?;
        println!(
            "{kind:?} labels {} whole {} lower {:.4}",
            count.labels,
            count.whole,
            desk::outcome::observation::q_f64(&lower)
        );
    }
    Ok(())
}
