//! How quiet each live book's evidence clock is, by origin and by what carries the clock.
//!
//! Reads every cell of the live market once (read-only), then for each book or top states:
//! - carrier: `connection` (a streamed book: its clock is the newest selected book stamp on its
//!   capture connection and epoch) or `own stamp` (a streamless top: its own update time);
//! - the age of that clock at the read, and the age of the book's own last change;
//! - whether the clock would refuse an order now: immediate past the IOC window, resting past
//!   the guarded window (the same windows `desk::outcome::menu::validity_ns` states).
//!
//! Usage: `book_clocks <ring>`. Prints one JSON object.
use std::collections::BTreeMap;
use std::path::PathBuf;

fn bucket(ns: u64) -> String {
    let secs = std::time::Duration::from_nanos(ns).as_secs();
    match 1u64.checked_shl(u64::BITS - secs.leading_zeros()) {
        Some(bound) => format!("under {bound} s"),
        None => format!("{secs} s"),
    }
}

fn main() -> Result<(), String> {
    let ring: PathBuf = std::env::args().nth(1).ok_or("usage: book_clocks <ring>")?.into();
    let mut markets = intake::markets::Markets::open(&ring).map_err(|e| e.to_string())?;
    let mut market = view::Market::default();
    markets.overlay(&mut market, |_| {}).map_err(|e| e.to_string())?;
    let now = tape::clock::now().monotonic_ns;
    let clocks = view::market::MarketClocks::at(&market, 0);
    // classified(measured_machine): IOC window, desk::outcome::menu::validity_ns(true)
    let immediate_ns = 2_000_000_000u64;
    // classified(measured_machine): resting window, desk::outcome::menu::validity_ns(false)
    let resting_ns = 5_000_000_000u64;
    let mut out: BTreeMap<String, BTreeMap<String, BTreeMap<String, u64>>> = BTreeMap::new();
    for cell in market.cells() {
        let (own, sides) = match (&cell.book, &cell.top) {
            (Some(book), _) => (book.updated_at.monotonic_ns, (!book.bids.is_empty(), !book.asks.is_empty())),
            (None, Some(top)) => (top.updated_at.monotonic_ns, (!top.bids.is_empty(), !top.asks.is_empty())),
            (None, None) => continue,
        };
        let displayed = match sides {
            (true, true) => "both sides",
            (true, false) | (false, true) => "one side",
            (false, false) => "empty",
        };
        *out.entry(cell.origin.clone()).or_default().entry("levels".to_owned()).or_default()
            .entry(displayed.to_owned()).or_default() += 1;
        let key = (cell.origin.clone(), view::scoped_key(cell.listing.id()));
        let carrier = match clocks.shared_clock(&key) {
            Some(_) => "connection",
            None => "own stamp",
        };
        let row = out.entry(cell.origin.clone()).or_default();
        *row.entry(format!("{carrier} books")).or_default().entry("count".to_owned()).or_default() += 1;
        let clock_age = match clocks.observed(&key) {
            Some(ns) => now.checked_sub(ns),
            None => None,
        };
        let section = |name: &str| format!("{carrier} {name}");
        let mut tally = |name: &str, label: String| {
            *row.entry(section(name)).or_default().entry(label).or_default() += 1;
        };
        match clock_age {
            Some(age) => {
                tally("clock age", bucket(age));
                tally("immediate refused", (age >= immediate_ns).to_string());
                tally("resting refused", (age >= resting_ns).to_string());
            }
            None => tally("clock age", "none".to_owned()),
        }
        match now.checked_sub(own) {
            Some(age) => tally("own change age", bucket(age)),
            None => tally("own change age", "future".to_owned()),
        }
    }
    let json = serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?;
    println!("{json}");
    Ok(())
}
