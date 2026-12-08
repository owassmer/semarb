//! The catalog compiled from the publishers' schemas alone, read by `codec::rows_description`
//! and held by `exact::evidence::in_force`.
//!
//! `rows/compiled/pure.json` is what `rows/compile_schemas.py --mode pure` writes: every
//! channel's telling and every row's shape, from each publisher's own schema, with no departure
//! and no meaning. Loading it is the claim that the reader resolves every label to a place, that
//! every description is a row, and that the set is one a frame has one reading under.

use std::fs;
use std::path::Path;

use codec::rows_description::LoadedCatalog;

#[test]
fn the_catalog_compiled_from_schemas_alone_is_in_force() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/compiled/pure.json");
    let bytes = fs::read(&path).expect("rows/compiled/pure.json is in the tree");
    let catalog = match LoadedCatalog::from_json_bytes(&bytes) {
        Ok(loaded) => loaded,
        Err(err) => panic!("{} is not in force: {err}", path.display()),
    };
    // The counts are of the tree as committed, so that a catalog that lost a channel or a row
    // is seen.
    assert_eq!(catalog.channels.len(), 42);
    assert_eq!(catalog.rows.len(), 101);
}
