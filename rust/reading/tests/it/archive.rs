use std::path::Path;

use reading::archive::Archive;

#[test]
fn retained_primary_sources_are_read_by_their_version() {
    let source_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/sources");
    let archive = Archive::open(&source_dir).expect("the desk's source archive");
    let mut documents = 0;
    for version in archive.digests() {
        let body = archive
            .bytes(&version)
            .expect("the archived version's own bytes");
        assert!(!body.is_empty());
        documents += 1;
    }
    assert!(documents > 0, "the manifest names retained primary sources");
}
