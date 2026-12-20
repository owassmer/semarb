//! Persistent work-stealing thread pool for `proposer` data-parallel stages.
//!
//! Spawning ephemeral OS threads via `std::thread::scope` across component solves, credal
//! screening/feasibility, funding block pricing, and exact dual verification causes `mimalloc`
//! under Linux transparent huge pages to abandon thread-local arenas whenever long-lived outputs
//! (`Support`, `FactoredPoint`, `Allocation`, cached `Screen`/`FeasibleEntry` entries) outlive
//! the worker thread. Executing all parallel `proposer` stages on one persistent named `rayon`
//! pool keeps per-thread `mimalloc` heaps warm and reusable across cuts while preserving
//! work-stealing across nested scopes.

use std::sync::OnceLock;

/// Shared persistent compute pool for pure data-parallel `proposer` stages.
/// Zero blocking channel waits run inside tasks, so nested and concurrent `scope` / `join`
/// calls work-steal without deadlocking.
pub(crate) fn pool() -> &'static rayon::ThreadPool {
    static POOL: OnceLock<rayon::ThreadPool> = OnceLock::new();
    POOL.get_or_init(|| {
        let workers = crate::factored::worker_threads().max(1);
        rayon::ThreadPoolBuilder::new()
            .num_threads(workers)
            .thread_name(|i| format!("proposer-work-{i}"))
            .build()
            .expect("proposer parallel compute pool")
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;
    use std::sync::Mutex;
    use std::thread::ThreadId;

    #[test]
    fn persistent_pool_reuses_worker_threads_across_nested_scopes() {
        let seen: Mutex<HashSet<ThreadId>> = Mutex::new(HashSet::new());
        for round in 0..20usize {
            let sum: Mutex<usize> = Mutex::new(0);
            pool().scope(|outer| {
                for i in 0..8usize {
                    let seen = &seen;
                    let sum = &sum;
                    outer.spawn(move |_| {
                        seen.lock()
                            .expect("seen lock")
                            .insert(std::thread::current().id());
                        let (left, right) = pool().join(|| i + round, || i * 2);
                        *sum.lock().expect("sum lock") += left + right;
                    });
                }
            });
            let expected: usize = (0..8usize).map(|i| i + round + i * 2).sum();
            assert_eq!(*sum.lock().expect("sum lock"), expected);
        }
        let unique = seen.lock().expect("seen lock").len();
        assert!(
            unique >= 1 && unique <= pool().current_num_threads() + 1,
            "persistent proposer pool spawned unexpected threads: {unique} > {} + 1",
            pool().current_num_threads()
        );
    }
}
