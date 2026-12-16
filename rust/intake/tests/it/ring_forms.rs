//! A follower attaches to a ring only where its build reads the forms of the ring's steps. The
//! publisher states them before the first step; a ring whose steps are in another build's forms
//! is refused at attach, naming the type whose form differs, and never read as this build's.
use std::path::{Path, PathBuf};

use intake::bus::{forms, Follower, Publisher, Replica};
use intake::Fold;
use tape::shm::RingWriter;
use view::encoding::{Encoded, Forms, Stated};

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("semarb-ring-forms-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("scratch");
    dir.join("bus.ring")
}

/// A ring at `path` whose writer states `stated` as its steps' forms.
fn ring_stating(path: &Path, stated: &Forms) -> RingWriter {
    let mut preamble = Vec::new();
    // The forms, whether the steps carry every plane's observations, and the one plane they are
    // of: none, for a publisher of every receipt.
    (stated.clone(), true, None::<String>).encode(&mut preamble);
    RingWriter::create(path, 1 << 16, 1, 0, &preamble).expect("create the ring")
}

/// Why attaching to the ring at `path` was refused.
fn refused(path: &Path) -> String {
    match Follower::attach(path, Replica::new(None)) {
        Ok(_) => panic!("a follower attached to a ring in forms its build does not read"),
        Err(err) => err.to_string(),
    }
}

/// The refusal of a ring at `path` whose steps' forms this build does not read, for `why`.
fn not_read(path: &Path, why: &str) -> String {
    format!("the ring {} carries steps in forms this build does not read: {why}", path.display())
}

#[test]
fn a_follower_attaches_to_a_ring_its_publisher_made() {
    let path = scratch("own");
    let mut publisher = Publisher::new(Fold::new());
    publisher.ring(&path, 1 << 16, 1, 0).expect("create the ring");
    Follower::attach(&path, Replica::new(None)).expect("a follower of the same build attaches");
}

#[test]
fn a_follower_refuses_a_ring_whose_steps_it_would_read_as_something_else() {
    let ours = forms();

    // Two fields of one form that swapped places: every step's bytes would still decode, each
    // field read as the other. The silent case the check exists for.
    let mut swapped = ours.clone();
    let name = swapped
        .named
        .iter_mut()
        .find_map(|(name, stated)| match stated {
            Stated::Record { fields } if fields.len() >= 2 && fields[0].1 == fields[1].1 => {
                fields.swap(0, 1);
                Some(name.clone())
            }
            Stated::Record { .. } | Stated::Choice { .. } | Stated::Words { .. } => None,
        })
        .expect("a step type holds a record whose first two fields have one form");
    let path = scratch("swapped");
    let _writer = ring_stating(&path, &swapped);
    let why = ours.reads(&swapped).expect_err("the swapped forms are not read");
    assert_eq!(why.split_once(" is ").map(|(named, _)| named), Some(name.as_str()), "the reason names {name}: {why}");
    assert_eq!(refused(&path), not_read(&path, &why));

    // A variant the writer has and this build does not: a step carrying it cannot be read here.
    let mut more = ours.clone();
    let name = more
        .named
        .iter_mut()
        .find_map(|(name, stated)| match stated {
            Stated::Choice { variants } if !variants.contains_key(&u8::MAX) => {
                variants.insert(u8::MAX, ("Later".to_owned(), Vec::new()));
                Some(name.clone())
            }
            Stated::Record { .. } | Stated::Choice { .. } | Stated::Words { .. } => None,
        })
        .expect("a step type holds a choice");
    let path = scratch("more");
    let _writer = ring_stating(&path, &more);
    let why = ours.reads(&more).expect_err("a variant this build lacks is not read");
    let (named, rest) = why.split_once(" has no variant ").expect("the reason's grammar");
    assert_eq!((named, rest.split_once(' ').map(|(tag, _)| tag)), (name.as_str(), Some("255")), "{why}");
    assert_eq!(refused(&path), not_read(&path, &why));

    // A ring that states nothing.
    let path = scratch("bare");
    let _writer = RingWriter::create(&path, 1 << 16, 1, 0, &[]).expect("create the ring");
    let why = refused(&path);
    assert_eq!(
        why.split_once(" (").map(|(said, _)| said),
        Some(format!("the ring {} states no forms of its steps", path.display()).as_str()),
        "{why}"
    );
}

#[test]
fn a_follower_reads_a_ring_whose_writer_has_fewer_variants() {
    // A writer whose choice lacks a variant this build has writes only values this build reads.
    let mut fewer = forms();
    let found = fewer.named.values_mut().any(|stated| match stated {
        Stated::Choice { variants } if variants.len() >= 2 => variants.pop_last().is_some(),
        Stated::Record { .. } | Stated::Choice { .. } | Stated::Words { .. } => false,
    });
    assert!(found, "a step type holds a choice of two variants or more");
    let path = scratch("fewer");
    let _writer = ring_stating(&path, &fewer);
    Follower::attach(&path, Replica::new(None)).expect("a follower reads a writer with fewer variants");
}
