// The source the desk's program is built from, which a desk process states of itself on the tape
// it serves (`tape::source`). The desk takes the compiled catalog in by `include_bytes!`, so it is
// one of the build's files.

include!("../build_source.rs");

fn main() {
    source(&["rows/compiled/full.json"]);
}
