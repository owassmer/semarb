//! `order_send TAPE enter ORIGIN REGISTRY CODE INTENT QUANTITY LIMIT ID MILLIS [immediate] [post-only] [account=A]`
//! `order_send TAPE cancel ORIGIN ENTERED_ID ID MILLIS [account=A]`
//!
//! Put one order request on the submission socket of the capture that writes TAPE, and print
//! its reply. The request is the one a decider sends ([`view::OrderRequest`]): it names an
//! order, and capture writes and prices the venue's wire. REGISTRY and CODE name the listing as
//! its venue declares it (`"kalshi market" KXBTC-...`); INTENT is `buy-long`, `sell-long`,
//! `buy-short` or `sell-short`; QUANTITY and LIMIT are decimals; ID is the client order id;
//! MILLIS is how long from now the order may still be sent. It cites no decision, which is
//! what an order sent by hand is.

use std::env;
use std::path::Path;
use std::process::ExitCode;
use std::time::Duration;

use exact::decimal::{read as read_decimal, Exponents};
use exact::name::{Agreement, Scoped};
use tape::submission::Submitter;
use view::encoding::Encoded;
use view::{Act, OrderIntent, OrderRequest};

const USAGE: &str = "order_send TAPE enter ORIGIN REGISTRY CODE INTENT QUANTITY LIMIT ID MILLIS \
                     [immediate] [post-only] [account=A]\n\
                     order_send TAPE cancel ORIGIN ENTERED_ID ID MILLIS [account=A]";

fn run() -> Result<String, String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let word = |at: usize| args.get(at).map(String::as_str).ok_or_else(|| USAGE.to_owned());
    let (tape, kind, origin) = (word(0)?, word(1)?, word(2)?);
    let decimal = |text: &str| {
        read_decimal(text.as_bytes(), Exponents::None)
            .ok_or_else(|| format!("{text:?} is not a decimal"))
    };
    let (act, id, millis, options) = match kind {
        "enter" => {
            let intent = match word(5)? {
                "buy-long" => OrderIntent::BuyLong,
                "sell-long" => OrderIntent::SellLong,
                "buy-short" => OrderIntent::BuyShort,
                "sell-short" => OrderIntent::SellShort,
                other => return Err(format!("{other:?} is not an order intent\n{USAGE}")),
            };
            let options = args.get(10..).ok_or_else(|| USAGE.to_owned())?;
            let act = Act::Enter {
                listing: Agreement::of(Scoped::of(word(3)?.as_bytes(), word(4)?.as_bytes())),
                intent,
                quantity: decimal(word(6)?)?,
                limit: decimal(word(7)?)?,
                immediate: options.iter().any(|o| o == "immediate"),
                post_only: options.iter().any(|o| o == "post-only"),
            };
            (act, word(8)?, word(9)?, options)
        }
        "cancel" => {
            let options = args.get(6..).ok_or_else(|| USAGE.to_owned())?;
            let act = Act::Cancel {
                client_order_id: word(3)?.to_owned(),
            };
            (act, word(4)?, word(5)?, options)
        }
        other => return Err(format!("{other:?} is neither enter nor cancel\n{USAGE}")),
    };
    let millis = millis
        .parse::<u64>()
        .map_err(|_| format!("{millis:?} is not a count of milliseconds"))?;
    let within = millis
        .checked_mul(1_000_000)
        .and_then(|ns| tape::clock::now().monotonic_ns.checked_add(ns))
        .ok_or("the deadline does not fit the clock")?;
    let account = options
        .iter()
        .find_map(|o| o.split_once('=').filter(|(name, _)| *name == "account"))
        .map(|(_, account)| account.to_owned());
    let request = OrderRequest {
        client_order_id: id.to_owned(),
        origin: origin.to_owned(),
        account,
        act,
        deadline_monotonic_ns: within,
        decision: None,
        guards: Vec::new(),
        contingent: None,
        semantic: None,
    };
    let mut bytes = Vec::new();
    request.encode(&mut bytes);
    Submitter::new(Path::new(tape))
        .send_within(&bytes, Duration::from_millis(millis))
        .map_err(|err| err.to_string())
}

fn main() -> ExitCode {
    match run() {
        Ok(reply) => {
            println!("{reply}");
            ExitCode::SUCCESS
        }
        Err(reason) => {
            eprintln!("order_send: {reason}");
            ExitCode::FAILURE
        }
    }
}
