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
    // classified(measured_machine): batch jobs per worker task so large universes amortize
    // per-batch accumulator and atomic index overhead while keeping work balanced across cores.
    let batch_size = 64usize;
    let chunks: Vec<&[T]> = jobs.chunks(batch_size).collect();
    if workers == 1 || chunks.len() <= 1 {
        return vec![price(jobs, &mut S::default())];
    }
    let next = AtomicUsize::new(0);
    let out: Vec<_> = chunks.iter().map(|_| OnceLock::new()).collect();
    let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
    let worker = || {
        let mut scratch = S::default();
        let mut visits = 0;
        let mut slowest = std::time::Duration::ZERO;
        loop {
            let index = next.fetch_add(1, Ordering::Relaxed);
            let Some(chunk) = chunks.get(index) else { break };
            let start = profile.then(std::time::Instant::now);
            let result = price(chunk, &mut scratch);
            assert!(out[index].set(result).is_ok());
            if let Some(start) = start {
                visits += chunk.len();
                slowest = slowest.max(start.elapsed());
            }
        }
        (visits, slowest)
    };
    let work_slots: Vec<OnceLock<(usize, std::time::Duration)>> =
        (0..workers).map(|_| OnceLock::new()).collect();
    crate::parallel::pool().scope(|scope| {
        for slot in &work_slots {
            let worker = &worker;
            scope.spawn(move |_| {
                assert!(slot.set(worker()).is_ok());
            });
        }
    });
    let work: Vec<(usize, std::time::Duration)> = work_slots
        .into_iter()
        .map(|slot| slot.into_inner().expect("reward worker"))
        .collect();
    if profile {
        eprintln!("reward_work {}", serde_json::json!({
            "stage": label, "visited": jobs.len(),
            "max_job_seconds": work.iter().map(|p| p.1).max().expect("pricing worker").as_secs_f64(),
            "books_per_worker": work.iter().map(|p| p.0).collect::<Vec<_>>(),
        }));
    }
    out.into_iter().map(|slot| slot.into_inner().expect("priced book")).collect()
}
