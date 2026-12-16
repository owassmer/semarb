//! Exact payout arithmetic costs depend on depth, discount and tick distance.
//! Neighboring listings often share all three. Let free workers take the
//! next book while keeping laws and rejections in their original order.
use std::sync::{atomic::{AtomicUsize, Ordering}, OnceLock};

pub(super) fn ordered<T: Sync, S: Default, U: Send + Sync>(
    label: &str,
    jobs: &[T],
    price: impl Fn(&[T], &mut S) -> U + Sync,
) -> Vec<U> {
    let workers = match std::thread::available_parallelism() {
        Ok(n) => n.get(),
        Err(_) => 1,
    };
    // classified(measured_machine): amortize scoped worker startup on small quote sets.
    let parallel_threshold = 64usize;
    if workers == 1 || jobs.len() < workers.max(parallel_threshold) {
        return vec![price(jobs, &mut S::default())];
    }
    let next = AtomicUsize::new(0);
    let out: Vec<_> = jobs.iter().map(|_| OnceLock::new()).collect();
    let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
    let worker = || {
        let mut scratch = S::default();
        let mut visits = 0;
        let mut slowest = std::time::Duration::ZERO;
        loop {
            let index = next.fetch_add(1, Ordering::Relaxed);
            let Some(job) = jobs.get(index) else { break };
            let start = profile.then(std::time::Instant::now);
            let result = price(std::slice::from_ref(job), &mut scratch);
            assert!(out[index].set(result).is_ok());
            if let Some(start) = start {
                visits += 1;
                slowest = slowest.max(start.elapsed());
            }
        }
        (visits, slowest)
    };
    let work = std::thread::scope(|scope| {
        let handles: Vec<_> = (1..workers).map(|_| scope.spawn(worker)).collect();
        std::iter::once(worker())
            .chain(handles.into_iter().map(|handle| handle.join().expect("reward worker")))
            .collect::<Vec<_>>()
    });
    if profile {
        eprintln!("reward_work {}", serde_json::json!({
            "stage": label, "visited": jobs.len(),
            "max_job_seconds": work.iter().map(|p| p.1).max().expect("pricing worker").as_secs_f64(),
            "books_per_worker": work.iter().map(|p| p.0).collect::<Vec<_>>(),
        }));
    }
    out.into_iter().map(|slot| slot.into_inner().expect("priced book")).collect()
}
