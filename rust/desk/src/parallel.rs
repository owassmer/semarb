//! Persistent work-stealing thread pools for `desk` data-parallel stages.
//!
//! Spawning ephemeral OS threads via `std::thread::scope` on every decision cut causes `mimalloc`
//! under Linux transparent huge pages to abandon thread-local segments whenever long-lived `Arc`
//! outputs (`CachedScope`, `WorldDomain`, `Resolution`, `Block`, `AnchorPair`) outlive the worker
//! thread, growing `VmSize`/`RssAnon` monotonically across cuts. Executing parallel stages on
//! persistent named worker threads eliminates thread-creation overhead, keeps per-thread
//! `mimalloc` heaps warm and reusable across cuts, and provides dynamic work-stealing over skewed
//! workloads.

use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Mutex, OnceLock,
};

fn worker_count() -> usize {
    match std::thread::available_parallelism() {
        Ok(n) => n.get(),
        Err(_) => 1,
    }
}

/// Shared persistent compute pool for pure data-parallel stages (zero blocking channel waits
/// inside tasks, so nested and concurrent `install` / `scope` / `join` calls never deadlock).
pub fn pool() -> &'static rayon::ThreadPool {
    static POOL: OnceLock<rayon::ThreadPool> = OnceLock::new();
    POOL.get_or_init(|| {
        rayon::ThreadPoolBuilder::new()
            .num_threads(worker_count())
            .thread_name(|i| format!("desk-work-{i}"))
            .build()
            .expect("desk parallel compute pool")
    })
}

/// Execute two closures potentially in parallel on the persistent compute pool.
pub fn join<A, B, RA, RB>(a: A, b: B) -> (RA, RB)
where
    A: FnOnce() -> RA + Send,
    B: FnOnce() -> RB + Send,
    RA: Send,
    RB: Send,
{
    pool().join(a, b)
}

/// Execute `work` across `items` in the caller-supplied priority order (e.g. largest-first) using
/// lock-free dynamic work-stealing on the persistent compute pool, returning outputs in exact
/// deterministic `0..items.len()` order paired with the maximum per-worker wall duration.
pub fn map_steal<T, R, F>(items: &[T], work: F) -> (Vec<R>, std::time::Duration)
where
    T: Sync,
    R: Send,
    F: Fn(&T) -> R + Sync,
{
    let n = items.len();
    if n == 0 {
        return (Vec::new(), std::time::Duration::ZERO);
    }
    let threads = pool().current_num_threads().min(n);
    if threads <= 1 {
        let t0 = std::time::Instant::now();
        let out = items.iter().map(&work).collect();
        return (out, t0.elapsed());
    }
    let next = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<R>>> = (0..n).map(|_| Mutex::new(None)).collect();
    let worker_times: Vec<OnceLock<std::time::Duration>> =
        (0..threads).map(|_| OnceLock::new()).collect();
    pool().scope(|s| {
        for worker_slot in &worker_times {
            let next = &next;
            let slots = &slots;
            let work = &work;
            s.spawn(move |_| {
                let started = std::time::Instant::now();
                loop {
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = items.get(idx) else { break };
                    let value = work(item);
                    *slots[idx].lock().expect("work-stealing slot") = Some(value);
                }
                let _ = worker_slot.set(started.elapsed());
            });
        }
    });
    let max_worker = match worker_times
        .into_iter()
        .filter_map(OnceLock::into_inner)
        .max()
    {
        Some(d) => d,
        None => std::time::Duration::ZERO,
    };
    let out = slots
        .into_iter()
        .map(|slot| {
            slot.into_inner()
                .expect("work-stealing slot")
                .expect("work-stealing slot filled")
        })
        .collect();
    (out, max_worker)
}

/// Execute `work` across slice chunks on the persistent compute pool, returning chunk outputs in
/// exact deterministic chunk order.
pub fn map_chunks<T, R, F>(items: &[T], chunk_size: usize, work: F) -> Vec<R>
where
    T: Sync,
    R: Send,
    F: Fn(&[T]) -> R + Sync,
{
    let chunks: Vec<&[T]> = items.chunks(chunk_size.max(1)).collect();
    if chunks.len() <= 1 || pool().current_num_threads() <= 1 {
        return chunks.into_iter().map(work).collect();
    }
    let slots: Vec<Mutex<Option<R>>> = (0..chunks.len()).map(|_| Mutex::new(None)).collect();
    pool().scope(|s| {
        for (chunk, slot) in chunks.into_iter().zip(&slots) {
            let work = &work;
            s.spawn(move |_| {
                *slot.lock().expect("chunk slot") = Some(work(chunk));
            });
        }
    });
    slots
        .into_iter()
        .map(|slot| {
            slot.into_inner()
                .expect("chunk slot")
                .expect("chunk slot filled")
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;
    use std::thread::ThreadId;

    #[test]
    fn persistent_pool_reuses_worker_threads_and_supports_nested_calls() {
        let items: Vec<usize> = (0..128).collect();
        let mut seen: HashSet<ThreadId> = HashSet::new();
        for round in 0..20usize {
            let (out, _) = map_steal(&items, |&x| {
                // Verify nested pool::join inside a worker never deadlocks.
                let (a, b) = join(|| x * 2, || round);
                (a + b, std::thread::current().id())
            });
            assert_eq!(out.len(), items.len());
            for (i, &(val, tid)) in out.iter().enumerate() {
                assert_eq!(val, i * 2 + round);
                seen.insert(tid);
            }
        }
        // Positive witness: 20 rounds * 128 items executed exclusively on the fixed persistent
        // worker pool (plus at most the calling thread on 1-core hosts), never spawning 20*N
        // ephemeral OS threads.
        assert!(
            !seen.is_empty() && seen.len() <= pool().current_num_threads() + 1,
            "persistent pool spawned unexpected extra threads: {} > {} + 1",
            seen.len(),
            pool().current_num_threads()
        );
    }
}
