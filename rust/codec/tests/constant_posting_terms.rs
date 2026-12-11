use serde_json::Value;

fn original_terms() -> Value {
    serde_json::from_slice(include_bytes!("../../../rows/sources/polymarket-us.json"))
        .expect("retained native terms")
}

fn constant_rule(terms: &mut Value) -> &mut Value {
    terms["terms"]
        .as_array_mut()
        .expect("term declarations")
        .iter_mut()
        .find(|term| term["id"] == "pmus.terminated_position_quantity")
        .expect("native terminated-position rule")
}

#[test]
fn native_constant_rule_has_no_dummy_input_and_undeclared_inputs_are_rejected() {
    let mut terms = original_terms();
    assert_eq!(
        constant_rule(&mut terms)["rule"]["inputs"],
        serde_json::json!([])
    );
    codec::terms::decode_venue_terms(&serde_json::to_vec(&terms).expect("source terms"))
        .expect("a source constant needs no input coordinate");

    constant_rule(&mut terms)["rule"]["expression"] = serde_json::json!({"input":"not_declared"});
    assert!(
        codec::terms::decode_venue_terms(
            &serde_json::to_vec(&terms).expect("adversarial undeclared input")
        )
        .is_err()
    );

    let mut terms = original_terms();
    constant_rule(&mut terms)["rule"]["inputs"] = serde_json::json!(["same", "same"]);
    assert!(
        codec::terms::decode_venue_terms(
            &serde_json::to_vec(&terms).expect("adversarial duplicated input")
        )
        .is_err()
    );
}
