//! Startup barriers for services following capture. The ring argument is a stem.
//! Each writer initializes its complete header and renames the staged file over its
//! final path. Subscribe before inspecting the paths so a concurrent rename is seen.

use intake::{bus::Follower, ops, Plane};
use std::{collections::BTreeMap, io, path::Path};
use tape::shm::{cells::CellsReader, changes::ChangesReader};

fn published(stem: &Path, planes: &[Plane]) -> io::Result<bool> {
    let mut writer = None;
    for &plane in planes {
        let run = match plane {
            Plane::Market => {
                let cells = CellsReader::open(&stem.with_extension("cells"))?;
                let changes = ChangesReader::open(&stem.with_extension("changes"))?;
                if cells.run() != changes.run() {
                    return Ok(false);
                }
                cells.run()
            }
            Plane::Catalog | Plane::Custody => {
                let path = ops::plane_ring(stem, plane);
                let Some(writer) = Follower::live_writer(&path, plane)? else {
                    return Ok(false);
                };
                writer
            }
        };
        if writer.replace(run).is_some_and(|previous| previous != run) {
            return Ok(false);
        }
    }
    Ok(writer.is_some())
}

fn ready(stem: &Path, planes: &[Plane]) -> io::Result<bool> {
    match published(stem, planes) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
        result => result,
    }
}

#[cfg(target_os = "linux")]
fn wait_for(stem: &Path, planes: &[Plane]) -> io::Result<()> {
    watch_publication(stem, || ready(stem, planes))
}

#[cfg(target_os = "linux")]
fn watch_publication(
    stem: &Path,
    mut complete: impl FnMut() -> io::Result<bool>,
) -> io::Result<()> {
    use rustix::fs::inotify::{self, CreateFlags, ReadFlags, WatchFlags};
    let directory = match stem.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        Some(_) | None => Path::new("."),
    };
    let watch = inotify::init(CreateFlags::CLOEXEC)?;
    inotify::add_watch(
        &watch,
        directory,
        WatchFlags::MOVED_TO | WatchFlags::MOVE_SELF | WatchFlags::DELETE_SELF,
    )?;
    // classified(wire_fact): enough for a complete inotify event including its path component.
    let mut space = [std::mem::MaybeUninit::<u8>::uninit(); 4096];
    let mut events = inotify::Reader::new(&watch, &mut space);
    while !complete()? {
        let event = match events.next() {
            Ok(event) => event,
            Err(rustix::io::Errno::INTR) => continue,
            Err(error) => return Err(error.into()),
        };
        if event.events().intersects(
            ReadFlags::MOVE_SELF | ReadFlags::DELETE_SELF | ReadFlags::IGNORED | ReadFlags::UNMOUNT,
        ) {
            return Err(io::Error::other("publication directory was replaced"));
        }
    }
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn wait_for(stem: &Path, planes: &[Plane]) -> io::Result<()> {
    if ready(stem, planes)? {
        Ok(())
    } else {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "service startup waits require Linux inotify",
        ))
    }
}

/// Service startup only. A direct live attachment still reports missing or incompatible
/// publications immediately, and rechecks the run on the mappings it actually consumes.
pub fn wait(mut flags: BTreeMap<String, String>, planes: &[Plane]) -> Result<(), String> {
    let ring = flags.remove("--ring").ok_or("missing --ring")?;
    if ring.is_empty() || planes.is_empty() || !flags.is_empty() {
        return Err("expected wait --ring FILE".into());
    }
    wait_for(Path::new(&ring), planes).map_err(|e| format!("wait for {ring}: {e}"))
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use intake::bus::join::Publishers;
    use std::fs;
    use tape::{blob::BlobStore, shm::cells::Cells};

    #[test]
    fn replacements_between_inspection_and_sleep_release_only_the_matching_readers(
    ) -> io::Result<()> {
        let dir = std::env::temp_dir().join(format!("desk-startup-{}", std::process::id()));
        fs::create_dir(&dir)?;
        let stem = dir.join("desk.custom.ring");
        let catalog = ops::plane_ring(&stem, Plane::Catalog);
        let custody = ops::plane_ring(&stem, Plane::Custody);
        let catalog_only = &[Plane::Catalog];
        let live = &[Plane::Catalog, Plane::Custody, Plane::Market];
        let mut publishers = Publishers::new(BlobStore::for_tape_dir(&dir));
        fs::write(&stem, b"obsolete")?;
        assert!(!ready(&stem, catalog_only)?);
        assert!(!ready(&stem, live)?);
        publishers.custody.ring(&custody, 65536, 1, 0)?;
        assert!(!ready(&stem, catalog_only)?);
        assert!(!ready(&stem, live)?);
        fs::remove_file(&custody)?;
        publishers.catalog.ring(&catalog, 65536, 2, 0)?;
        assert!(ready(&stem, catalog_only)?);
        wait_for(&stem, catalog_only)?;
        assert!(!ready(&stem, live)?);
        publishers.custody.ring(&custody, 65536, 1, 0)?;
        let _books = Cells::create(&stem.with_extension("cells"), 2)?;
        assert!(!ready(&stem, live)?);
        // The writer publishes just after a negative check. The pending rename
        // must wake the wait even if no other file in this directory ever moves.
        let mut replaced = false;
        watch_publication(&stem, || {
            let complete = ready(&stem, live)?;
            if !replaced {
                assert!(!complete);
                publishers.custody.ring(&custody, 65536, 2, 0)?;
                replaced = true;
            }
            Ok(complete)
        })?;
        assert!(replaced && ready(&stem, live)?);
        let _old = Cells::create(&dir.join("old.cells"), 1)?;
        fs::rename(dir.join("old.changes"), stem.with_extension("changes"))?;
        assert!(!ready(&stem, live)?);
        let _new = Cells::create(&stem.with_extension("cells"), 3)?;
        assert!(!ready(&stem, live)?);
        assert!(ready(&stem, catalog_only)?);
        let mut wrong = Publishers::new(BlobStore::for_tape_dir(&dir));
        wrong.catalog.ring(&custody, 65536, 2, 0)?;
        assert!(ready(&stem, live).is_err());
        drop(wrong);
        assert!(!ready(&stem, live)?);
        drop(publishers);
        assert!(!ready(&stem, catalog_only)?);
        let moved = dir.with_extension("moved");
        let outcome = watch_publication(&stem, || {
            fs::rename(&dir, &moved)?;
            Ok(false)
        });
        assert_eq!(
            outcome.unwrap_err().to_string(),
            "publication directory was replaced"
        );
        fs::remove_dir_all(moved)
    }
}
