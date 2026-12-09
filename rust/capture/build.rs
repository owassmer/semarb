// The source the custodian's program is built from, which it states of itself on its tape
// (`tape::source`). The custodian takes nothing in from outside `rust/`: its catalog is read at run
// time, and stated among its inputs with the digest of the bytes it read.

include!("../build_source.rs");

fn main() {
    source(&[]);
}
