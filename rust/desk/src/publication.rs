//! Information boundary for the public tape and the keeper-only inspection: which received
//! frames are public, as this build's source declarations state it
//! (`rows/sources/<origin>.json`, `"public"`). The rule and its envelopes live with the
//! declarations' reader bindings, in `codec::Codecs::broadcast`.

pub(super) fn broadcast(origin: &str, channel: &str, kind: u16, payload: &[u8]) -> bool {
    intake::declared_codecs()
        .and_then(|codecs| codecs.broadcast(origin, channel, kind, payload))
        .expect("this build's source declarations")
}
