//! Each of capture's threads on the CPUs its role is given by the host's plan.
//!
//! The plan (`--thread-cpus`) states roles as `name=cpus`, separated by `;`: `name` is the start
//! of a thread's name as the kernel keeps it, and `cpus` a CPU list (`0,8` or `3-4,11-12`). The
//! role `*` is every thread no other role names. A thread takes the role with the longest name
//! its own name starts with. A supervisor reads this process's threads every second and places
//! each by its name, again whenever its name changes, so a thread spawned in any crate (the
//! tape's archive and compactor, a feed's socket) is placed without its spawner knowing, and a
//! thread that named itself after the supervisor first saw it is placed by its own name.

use std::collections::BTreeMap;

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

/// Place this process's threads by `plan`, every second until `stop`. Nothing is placed where
/// the kernel has no per-thread CPU sets (anywhere but Linux).
pub fn supervise(plan: Plan, stop: crate::StopSignal) -> std::io::Result<()> {
    if plan.is_empty() {
        return Ok(());
    }
    std::thread::Builder::new().name("placement".to_owned()).spawn(move || {
        let mut placed: BTreeMap<i32, String> = BTreeMap::new();
        while !stop.is_stopped() {
            place(&plan, &mut placed);
            std::thread::sleep(std::time::Duration::from_secs(1));
        }
    })?;
    Ok(())
}

#[cfg(target_os = "linux")]
fn place(plan: &Plan, placed: &mut BTreeMap<i32, String>) {
    let Ok(tasks) = std::fs::read_dir("/proc/self/task") else {
        return;
    };
    for task in tasks.flatten() {
        let tid = match task.file_name().to_str().map(str::parse::<i32>) {
            Some(Ok(tid)) => tid,
            Some(Err(_)) | None => continue,
        };
        let Ok(name) = std::fs::read_to_string(task.path().join("comm")) else {
            continue;
        };
        let name = name.trim_end().to_owned();
        if placed.get(&tid) == Some(&name) {
            continue;
        }
        if let (Some(cpus), Some(pid)) = (plan.cpus_of(&name), rustix::process::Pid::from_raw(tid)) {
            let mut set = rustix::thread::CpuSet::new();
            for cpu in cpus {
                set.set(*cpu);
            }
            if let Err(err) = rustix::thread::sched_setaffinity(Some(pid), &set) {
                eprintln!("capture: thread {name} ({tid}) cannot be placed on {cpus:?}: {err}");
            }
        }
        placed.insert(tid, name);
    }
}

#[cfg(not(target_os = "linux"))]
fn place(_plan: &Plan, _placed: &mut BTreeMap<i32, String>) {}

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

    /// On Linux, a named thread is placed on its role's CPU by the supervisor's pass.
    #[cfg(target_os = "linux")]
    #[test]
    fn the_supervisor_places_a_named_thread_on_its_roles_cpus() {
        let plan = Plan::parse("pinning-probe=0").expect("a plan");
        let (ready, wait) = std::sync::mpsc::channel();
        let (done, finish) = std::sync::mpsc::channel::<()>();
        let probe = std::thread::Builder::new()
            .name("pinning-probe".to_owned())
            .spawn(move || {
                ready.send(rustix::thread::gettid()).expect("the test waits");
                let _ = finish.recv();
                rustix::thread::sched_getaffinity(None).expect("its own CPUs")
            })
            .expect("spawn");
        let tid = wait.recv().expect("the probe's id");
        let mut placed = BTreeMap::new();
        place(&plan, &mut placed);
        assert_eq!(placed.get(&tid.as_raw_nonzero().get()).map(String::as_str), Some("pinning-probe"));
        done.send(()).expect("the probe waits");
        let cpus = probe.join().expect("the probe ends");
        assert!(cpus.is_set(0) && cpus.count() == 1, "placed on CPU 0 alone");
    }
}
