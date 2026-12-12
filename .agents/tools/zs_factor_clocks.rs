//! Independent receipt-clock control for a Kalshi factor replay. This does not
//! decode features for training. Print only timing coordinates of the selected
//! public RFQ/book/market print templates and public trade identifiers/prices.
use std::io::{self, BufRead};
use std::path::Path;
use tape::record::{Record,Direction};
use tape::store::TapeReader;
fn main() {
    let mut tape=TapeReader::open(Path::new(&std::env::args().nth(1).unwrap())).unwrap();
    let mut next=0;
    let mut subscriptions=std::collections::BTreeSet::new();
    let mut levels=std::collections::BTreeSet::new();
    let mut snapshots=0;
    let mut outbound=0;
    let mut explicit_off=0;
    for line in io::stdin().lock().lines() {
        let wanted:u64=line.unwrap().parse().unwrap();
        assert!(wanted>=next);
        loop {
            let env=tape.read_next().unwrap().unwrap();
            assert_eq!(env.seq.0,next);next+=1;
            if let Record::Frame{origin,channel,stream_id,payload,direction,..}=&env.record {
                if origin=="kalshi" && channel=="ws/v2" {
                    if *direction==Direction::Out {
                        outbound+=1;
                        let obj: serde_json::Value=serde_json::from_slice(payload).unwrap();
                        if let Some(v)=obj["params"].get("use_yes_price"){assert_eq!(v,false);explicit_off+=1;}
                        if obj["cmd"]=="subscribe" && obj["params"]["channels"].as_array().unwrap().iter().any(|c|c=="orderbook_delta"){subscriptions.insert(*stream_id);}
                    } else if payload.len()>=8 && payload[4..8]==[1,0,1,0] && matches!(u16::from_le_bytes([payload[2],payload[3]]),1..=3) {
                        levels.insert(*stream_id);
                        if payload[2]==1 {snapshots+=1;}
                    }
                }
            }
            if env.seq.0!=wanted {continue;}
            let Record::Frame{origin,channel,payload:b,direction:Direction::In,..}=env.record else {panic!("not frame")};
            assert!(origin=="kalshi" && channel=="ws/v2" && b[4..8]==[1,0,1,0]);
            let word=|i:usize| i64::from_le_bytes(b[i..i+8].try_into().unwrap());
            let short=|i:usize| u16::from_le_bytes(b[i..i+2].try_into().unwrap());
            let tag=short(2);
            let exchanged=match tag {
                16|21=>word(72)*1_000_000_000+i64::from(u32::from_le_bytes(b[80..84].try_into().unwrap())),
                4=>word(48)*1_000_000,
                1..=3=>0,
                _=>panic!("unexpected template {tag}"),
            };
            print!("{} {} {} {} {} {}",wanted,tag,env.stamp.wall_ns,env.stamp.monotonic_ns,word(24)*1_000_000,exchanged);
            if tag==4 {
                assert_eq!(short(0),68);
                print!(" {} {} {:032x} {}",short(56),word(40),u128::from_be_bytes(b[60..76].try_into().unwrap()),std::str::from_utf8(&b[80..]).unwrap());
            }
            println!();break;
        }
    }
    eprintln!("records={next} kalshi outbound={outbound} explicit_false={explicit_off} subscribers={} book_streams={} snapshots={snapshots}",subscriptions.len(),levels.len());
    assert!(levels.is_subset(&subscriptions));
}
