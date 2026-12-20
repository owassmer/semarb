//! Each of capture's threads on the CPUs its role is given by the host's plan.
//!
//! The plan (`--thread-cpus`) states roles as `name=cpus`, separated by `;`: `name` is the start
//! of a thread's name as the kernel keeps it, and `cpus` a CPU list (`0,8` or `3-4,11-12`). The
//! role `*` is every thread no other role names. A thread takes the role with the longest name
//! its own name starts with. A supervisor reads this process's threads every second and holds
//! each on its role's CPUs: a thread whose CPUs are not its role's is placed again, whatever made
//! them differ. So a thread spawned in any crate (the tape's archive and compactor, a feed's
//! socket) is placed without its spawner knowing, a thread that renamed itself is placed by its
//! own name, a placement the kernel refused (a CPU outside the unit's CPUs at the time) is made
//! once the unit's CPUs allow it, and a placement the kernel undid (a change of the unit's CPUs
//! resets every thread's set) is made again.

use std::collections::BTreeMap;
#[cfg(target_os = "linux")]
use std::collections::BTreeSet;

/// A role: the start of a thread name, and the CPUs it runs on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Role {
    pub name: String,
    pub cpus: Vec<usize>,
}

/// The CPUs each of capture's threads runs on.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Plan {
    roles: Vec<Role>,
    rest: Option<Vec<usize>>,
}

/// A CPU list (`0,8`, `3-4,11-12`), as the kernel writes one.
pub fn cpulist(text: &str) -> Result<Vec<usize>, String> {
    let mut cpus = Vec::new();
    for part in text.split(',') {
        let (first, last) = match part.split_once('-') {
            Some((first, last)) => (first, last),
            None => (part, part),
        };
        let first: usize = first.trim().parse().map_err(|_| format!("{part:?} is no CPU"))?;
        let last: usize = last.trim().parse().map_err(|_| format!("{part:?} is no CPU"))?;
        if last < first {
            return Err(format!("{part:?} runs backwards"));
        }
        cpus.extend(first..=last);
    }
    cpus.sort_unstable();
    cpus.dedup();
    Ok(cpus)
}

impl Plan {
    /// The plan `text` states; an empty text states no plan, and every thread stays where the
    /// unit's CPUs let it run.
    pub fn parse(text: &str) -> Result<Plan, String> {
        let mut plan = Plan::default();
        for stated in text.split(';').map(str::trim).filter(|stated| !stated.is_empty()) {
            let Some((name, cpus)) = stated.split_once('=') else {
                return Err(format!("{stated:?} states no CPUs"));
            };
            let cpus = cpulist(cpus)?;
            if name == "*" {
                plan.rest = Some(cpus);
            } else if plan.roles.iter().any(|role| role.name == name) {
                return Err(format!("the role {name:?} is stated twice"));
            } else {
                plan.roles.push(Role { name: name.to_owned(), cpus });
            }
        }
        Ok(plan)
    }

    /// Whether the plan places any thread.
    pub fn is_empty(&self) -> bool {
        self.roles.is_empty() && self.rest.is_none()
    }

    /// The CPUs of the thread named `name`: its longest-named role's, or the rest's.
    pub fn cpus_of(&self, name: &str) -> Option<&[usize]> {
        let named = self
            .roles
            .iter()
            .filter(|role| name.as_bytes().get(..role.name.len()) == Some(role.name.as_bytes()))
            .max_by_key(|role| role.name.len());
        match named {
            Some(role) => Some(&role.cpus),
            None => self.rest.as_deref(),
        }
    }
}

/// Hold this process's threads on `plan`'s CPUs, every second until `stop`. Nothing is placed
/// where the kernel has no per-thread CPU sets (anywhere but Linux).
pub fn supervise(plan: Plan, stop: crate::StopSignal) -> std::io::Result<()> {
    if plan.is_empty() {
        return Ok(());
    }
    std::thread::Builder::new().name("placement".to_owned()).spawn(move || {
        let mut refused: BTreeMap<i32, String> = BTreeMap::new();
        while !stop.is_stopped() {
            place(&plan, &mut refused);
            std::thread::sleep(std::time::Duration::from_secs(1));
        }
    })?;
    Ok(())
}

/// One pass: every thread whose CPUs are not its role's is placed on them. `refused` holds, for
/// each thread the kernel would not place, why; a refusal is reported when it begins or changes
/// and when it ends, not at every pass, and goes with its thread.
#[cfg(target_os = "linux")]
fn place(plan: &Plan, refused: &mut BTreeMap<i32, String>) {
    let Ok(tasks) = std::fs::read_dir("/proc/self/task") else {
        return;
    };
    let mut seen = BTreeSet::new();
    for task in tasks.flatten() {
        let tid = match task.file_name().to_str().map(str::parse::<i32>) {
            Some(Ok(tid)) => tid,
            Some(Err(_)) | None => continue,
        };
        let Ok(name) = std::fs::read_to_string(task.path().join("comm")) else {
            continue;
        };
        let name = name.trim_end();
        let (Some(cpus), Some(pid)) = (plan.cpus_of(name), rustix::process::Pid::from_raw(tid)) else {
            continue;
        };
        let mut set = rustix::thread::CpuSet::new();
        for cpu in cpus {
            set.set(*cpu);
        }
        // A thread is seen once the kernel answers for it. One that has ended can still be listed,
        // with its name, until the kernel reaps it (after its join has returned): it is not seen,
        // and a refusal held for it goes.
        let held = match rustix::thread::sched_getaffinity(Some(pid)) {
            Ok(now) => now == set,
            Err(_) => continue,
        };
        seen.insert(tid);
        let placed = held || match rustix::thread::sched_setaffinity(Some(pid), &set) {
            Ok(()) => true,
            // It ended between the reading and the placing: ended, not refused.
            Err(rustix::io::Errno::SRCH) => {
                seen.remove(&tid);
                continue;
            }
            Err(err) => {
                let why = format!("cannot be placed on {cpus:?}: {err}");
                if refused.get(&tid) != Some(&why) {
                    eprintln!("capture: thread {name} ({tid}) {why}");
                    refused.insert(tid, why);
                }
                false
            }
        };
        if placed {
            if let Some(why) = refused.remove(&tid) {
                eprintln!("capture: thread {name} ({tid}) is placed on {cpus:?}, which it earlier {why}");
            }
        }
    }
    refused.retain(|tid, _| seen.contains(tid));
}

#[cfg(not(target_os = "linux"))]
fn place(_plan: &Plan, _refused: &mut BTreeMap<i32, String>) {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_thread_takes_its_longest_named_role_and_every_other_thread_the_rest() {
        let plan = Plan::parse("applier=0,8; market-lane=1,9;market=2;*=3-4,11-12").expect("a plan");
        assert_eq!(plan.cpus_of("applier"), Some(&[0, 8][..]));
        assert_eq!(plan.cpus_of("market-lane"), Some(&[1, 9][..]), "the longer role wins");
        assert_eq!(plan.cpus_of("market"), Some(&[2][..]));
        assert_eq!(plan.cpus_of("kalshi-ws-v2"), Some(&[3, 4, 11, 12][..]), "the rest");
        assert!(Plan::parse("").expect("no plan").is_empty());
        assert_eq!(Plan::parse("applier=0").expect("a plan").cpus_of("session"), None);
    }

    #[test]
    fn a_plan_that_states_a_role_twice_or_no_cpus_is_refused() {
        assert!(Plan::parse("applier=0;applier=1").is_err());
        assert!(Plan::parse("applier").is_err());
        assert!(Plan::parse("applier=4-1").is_err());
        assert!(Plan::parse("applier=x").is_err());
        assert_eq!(cpulist("3-4,11-12,4").expect("a list"), vec![3, 4, 11, 12]);
    }

    /// On Linux, a named thread is placed on its role's CPUs by a pass, placed again by the next
    /// pass after something else changed its CPUs (as a change of the unit's CPUs does), and a
    /// thread the kernel will not place is held as refused, reported once, until its role can be
    /// had.
    #[cfg(target_os = "linux")]
    #[test]
    fn the_supervisor_holds_each_named_thread_on_its_roles_cpus() {
        use std::sync::mpsc;
        let ours = rustix::thread::sched_getaffinity(None).expect("this thread's CPUs");
        let usable: Vec<usize> = (0..rustix::thread::CpuSet::MAX_CPU).filter(|cpu| ours.is_set(*cpu)).collect();
        let first = *usable.first().expect("a CPU this test may run on");
        let plan = Plan::parse(&format!("pinning-probe={first};pinning-absent=1000")).expect("a plan");
        let (ready, wait) = mpsc::channel();
        let (step, steps) = mpsc::channel::<Option<rustix::thread::CpuSet>>();
        let (seen, sees) = mpsc::channel();
        let probe = std::thread::Builder::new()
            .name("pinning-probe".to_owned())
            .spawn(move || {
                ready.send(rustix::thread::gettid()).expect("the test waits");
                // Each step: set this thread's own CPUs (as a cgroup's reset would), or report them.
                while let Ok(stepped) = steps.recv() {
                    match stepped {
                        Some(set) => rustix::thread::sched_setaffinity(None, &set).expect("set its own CPUs"),
                        None => seen.send(rustix::thread::sched_getaffinity(None).expect("its own CPUs")).expect("the test reads"),
                    }
                }
            })
            .expect("spawn");
        let tid = wait.recv().expect("the probe's id").as_raw_nonzero().get();
        let only_first = |set: &rustix::thread::CpuSet| set.is_set(first) && set.count() == 1;
        let mut refused = BTreeMap::new();
        place(&plan, &mut refused);
        step.send(None).expect("the probe reports");
        assert!(only_first(&sees.recv().expect("its CPUs")), "placed on CPU {first} alone");
        assert!(refused.is_empty(), "a placement the kernel made was held as refused: {refused:?}");
        // Its CPUs reset to every CPU it may use: the next pass places it again.
        step.send(Some(ours)).expect("the probe resets");
        step.send(None).expect("the probe reports");
        let reset = sees.recv().expect("its CPUs");
        assert!(reset == ours, "the probe's CPUs were not reset");
        place(&plan, &mut refused);
        step.send(None).expect("the probe reports");
        assert!(only_first(&sees.recv().expect("its CPUs")), "not placed again after its CPUs were reset");
        // A role whose CPUs do not exist: its thread is refused, held, and goes with its thread.
        let (ended, end) = mpsc::channel::<()>();
        let (absent_ready, absent_wait) = mpsc::channel();
        let absent = std::thread::Builder::new()
            .name("pinning-absent".to_owned())
            .spawn(move || {
                absent_ready.send(rustix::thread::gettid()).expect("the test waits");
                let _ = end.recv();
            })
            .expect("spawn");
        let absent_tid = absent_wait.recv().expect("its id").as_raw_nonzero().get();
        place(&plan, &mut refused);
        let why = refused.get(&absent_tid).cloned().expect("a thread the kernel would not place is held as refused");
        place(&plan, &mut refused);
        assert_eq!(refused.get(&absent_tid), Some(&why), "the refusal changed between passes");
        assert!(!refused.contains_key(&tid), "the placed probe is held as refused");
        ended.send(()).expect("the absent thread waits");
        absent.join().expect("the absent thread ends");
        // Linux releases CLONE_CHILD_CLEARTID before removing the task from
        // procfs. Even sched_getaffinity may succeed in that interval. Test
        // the first placement pass with the thread absent from its input.
        let task = std::path::PathBuf::from(format!("/proc/self/task/{absent_tid}"));
        while task.try_exists().expect("read the kernel task list") {
            std::thread::yield_now();
        }
        place(&plan, &mut refused);
        assert!(!refused.contains_key(&absent_tid), "an ended thread's refusal stays held");
        drop(step);
        probe.join().expect("the probe ends");
    }
}
