//! Reserve an entire physical core from the scheduler's actual allowed set.
//! Both SMT siblings name the same group, even under a sparse cgroup mask.
use rustix::thread::{sched_getaffinity, sched_setaffinity, CpuSet};

fn allowed() -> Result<CpuSet, String> {
    sched_getaffinity(None).map_err(|e| format!("desk CPU affinity: {e}"))
}

pub(super) fn pin(set: &CpuSet) -> Result<(), String> {
    sched_setaffinity(None, set).map_err(|e| format!("place desk thread: {e}"))?;
    if allowed()? != *set {
        return Err("desk CPU mask changed during placement".into());
    }
    Ok(())
}

pub(super) fn reserve_reader() -> Result<CpuSet, String> {
    let available = allowed()?;
    let mut reader = CpuSet::new();
    let mut strategy = CpuSet::new();
    let mut first = None;
    for cpu in (0..CpuSet::MAX_CPU).filter(|&cpu| available.is_set(cpu)) {
        let path = format!("/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list");
        let siblings = std::fs::read_to_string(&path).map_err(|e| format!("{path}: {e}"))?;
        if first.get_or_insert_with(|| siblings.clone()) == &siblings {
            reader.set(cpu);
        } else {
            strategy.set(cpu);
        }
    }
    if strategy.count() == 0 {
        eprintln!("decide reaction shares the only available physical core");
    } else {
        pin(&strategy)?;
    }
    Ok(reader)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reader_and_children_cover_the_inherited_mask() {
        let original = allowed().unwrap();
        let reader = reserve_reader().unwrap();
        let strategy = std::thread::spawn(allowed).join().unwrap().unwrap();
        let actual = std::thread::spawn(move || {
            pin(&reader).unwrap();
            allowed().unwrap()
        })
        .join()
        .unwrap();
        pin(&original).unwrap();
        for cpu in 0..CpuSet::MAX_CPU {
            assert_eq!(
                original.is_set(cpu),
                strategy.is_set(cpu) || actual.is_set(cpu)
            );
            if strategy != original {
                assert!(!(actual.is_set(cpu) && strategy.is_set(cpu)));
            }
        }
        eprintln!("desk affinity strategy={strategy:?} reader={actual:?}");
    }
}
