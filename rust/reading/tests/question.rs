//! Original questions and strike-label controls, FORECASTX product 853047310
//! and 854925908. The numeric occurrence for a strike can repeat in a date.
use reading::{governing::question::derive, quantity::quantity};
#[test]
fn ordered_sides_and_date_attachment() {
    let high = "Will the highest temperature in Atlanta exceed 54 F on December 13, 2026?";
    let low = "Will the lowest temperature in Atlanta be below 38 F on December 13, 2026?";
    for (s, v, y) in [
        (high, "54", [false, false, true]),
        (low, "38", [true, false, false]),
    ] {
        let guard = derive(s, &quantity(v).unwrap()).unwrap();
        assert_eq!(guard.cells, y);
        assert_eq!(&s[guard.operand], v);
        assert_eq!(guard.context.1, " F on December 13, 2026?");
        assert!(derive(s, &quantity("13").unwrap()).is_err());
        assert!(derive(&s.replace(v, "54-55"), &quantity("54").unwrap()).is_err());
    }
}
#[test]
fn every_addressed_question() {
    let Some(path) = std::env::var_os("SEM_ARB_QUESTION_PANEL") else {
        return;
    };
    let groups: Vec<serde_json::Value> =
        serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let mut count = 0;
    for g in groups {
        let truth = match g["stat"].as_str() {
            Some("high") => [false, false, true],
            Some("low") => [true, false, false],
            _ => panic!("bad contrast"),
        };
        for x in g["fx"].as_array().unwrap() {
            let text = x["question"].as_str().unwrap();
            let strike = quantity(&x["t"].to_string()).unwrap();
            let r = derive(text, &strike).expect("native question contrast");
            assert_eq!(r.cells, truth, "{text}");
            assert!(derive(text, &strike.add(&exact::num::Q::one())).is_err());
            count += 1;
        }
    }
    println!("native ordinal controls: {count} declarations");
    assert!(count > 0);
}
