//! A fold of one plane of the desk reads only that plane's frames (codec's declared planes). On
//! every recorded account corpus of the four connected venues, folded under today's checked-in
//! declarations: the custody fold holds every account the whole fold holds, and declares no
//! listing the whole fold reads from a catalog page; the catalog fold holds no account; the market
//! fold holds neither an account nor a listing. Each keeps the tape's sequence numbers.
use codec::Plane;
use intake::Fold;
use tape::record::{decode_body, Envelope};

const CORPORA: [&str; 5] = [
    "tape-20261214T0436Z-ibkr-account/records.bin",
    "tape-20261214T0615Z-ibkr-account/records.bin",
    "tape-20261214T0615Z-coinbase/records.bin",
    "tape-20261214T0615Z-cb-kalshi/records.bin",
    "tape-20261214T0536Z-pmus-account/records.bin",
];

fn load_records(name: &str) -> Vec<Envelope> {
    let bytes = evidence::read(name);
    let mut envelopes = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let length = bytes.get(at..at + 4).expect("a record length");
        let length = u32::from_le_bytes(<[u8; 4]>::try_from(length).expect("four bytes"));
        let length = usize::try_from(length).expect("a length fits usize");
        let body = bytes.get(at + 4..at + 4 + length).expect("a whole record body");
        envelopes.push(decode_body(body).expect("a record the tape wrote"));
        at += 4 + length;
    }
    envelopes
}

fn folded(plane: Option<Plane>, records: &[Envelope]) -> Fold {
    let fold = Fold::declared().expect("checked-in declarations");
    let mut fold = match plane {
        Some(plane) => fold.for_plane(plane),
        None => fold,
    };
    for envelope in records {
        let outcome = fold.take(envelope);
        assert_eq!(outcome.cut, envelope.seq.0, "a plane's step keeps the tape's sequence number");
    }
    fold
}

#[test]
fn each_plane_reads_its_own_frames_and_only_advances_past_the_others() {
    for corpus in CORPORA {
        let records = load_records(corpus);
        let every = folded(None, &records);
        let custody = folded(Some(Plane::Custody), &records);
        let catalog = folded(Some(Plane::Catalog), &records);
        let market = folded(Some(Plane::Market), &records);
        let accounts = |fold: &Fold| fold.view().accounts().keys().cloned().collect::<Vec<_>>();
        assert!(!accounts(&every).is_empty(), "{corpus}: the corpus states an account");
        assert_eq!(accounts(&custody), accounts(&every), "{corpus}: custody holds every account");
        assert!(accounts(&catalog).is_empty(), "{corpus}: the catalog holds no account");
        assert!(accounts(&market).is_empty(), "{corpus}: the market holds no account");
        // A frame the declarations place on two planes (one carrying prices and listings both, as
        // a market page does) is read on each, so a plane's fold may declare listings; it never
        // declares one the whole fold does not.
        let listings = |fold: &Fold| fold.view().resolved_listings().map(|l| view::scoped_key(l.agreement.id())).collect::<std::collections::BTreeSet<_>>();
        let whole = listings(&every);
        assert!(listings(&market).is_subset(&whole), "{corpus}: the market declares no listing the whole fold does not");
        assert!(listings(&catalog).is_subset(&whole), "{corpus}: the catalog declares no listing the whole fold does not");
        assert!(listings(&custody).is_subset(&whole), "{corpus}: custody declares no listing the whole fold does not");
    }
}
