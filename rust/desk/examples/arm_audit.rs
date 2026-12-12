//! Negative controls on verified public forecast menus. The next sequence
//! number is a *probe* for causality; it is not a credited decision, and no
//! WAL, order or outcome enters a population here.
use desk::{
    settlement::{
        arm::{Citation, Instruction, PublicArm},
        response::committed,
    },
    shadow::{IssuedComparisons, ShadowReplay},
};
use exact::num::Q;
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [dir, destination] = args.as_slice() else {
        return Err("TAPE EMPTY_COMPARISON_DIRECTORY".into());
    };
    let mut replay = ShadowReplay::open(Path::new(dir), None, None)?;
    let cut = replay.poll()?.ok_or("empty tape")?;
    let mut arms = BTreeMap::new();
    let mut concrete = BTreeSet::new();
    let mut legs = 0;
    let mut checked = 0;
    for verify in [false, true] {
        let mut cursor = IssuedComparisons::default();
        let mut menus = 0;
        let mut compatible = 0;
        let mut incompatible = Vec::new();
        let mut explored = 0;
        let counts = cursor.through_with(&cut, Path::new(destination), verify, |a| {
            let Some(response) = committed(a)? else {
                return Ok(());
            };
            let issue = a.issue();
            match response.hold_completion() {
                Ok(completion) => {
                    compatible += completion.laws.len() * (response.actions().len() - 1)
                }
                Err(reason) => incompatible.push((issue.seq, reason)),
            }
            let obs = issue.manifest.observation.as_ref().ok_or("no plan")?;
            let n = issue.seq.checked_add(1).ok_or("sequence overflow")?;
            menus += 1;
            for basket in response.actions() {
                let c = Citation {
                    issue_seq: issue.seq,
                    issue_sha256: issue.manifest_sha256,
                    tag: basket.tag.clone(),
                };
                let bind = |x: &Citation| PublicArm::bind(&response, x, n, issue.tape);
                let arm = bind(&c)?;
                let id = (obs.plan_sha256, obs.role.clone(), basket.tag.clone());
                if let Some(prior) = arms.insert(id, arm.id()) {
                    assert_eq!(prior, arm.id());
                }
                if !verify {
                    assert!(concrete.insert(arm.realization()));
                } else {
                    assert!(concrete.contains(&arm.realization()));
                }
                assert!(arm.at(issue.tape, n));
                assert!(!arm.at(issue.tape, issue.seq));
                assert!(PublicArm::bind_at(&response, &c, issue.seq, n, issue.tape).is_err());
                assert!(PublicArm::bind_at(&response, &c, n, issue.seq, issue.tape).is_err());
                let mut other = issue.tape;
                other[0] ^= 1;
                assert!(PublicArm::bind(&response, &c, n, other).is_err());
                let mut bad = c.clone();
                bad.issue_sha256[1] ^= 1;
                assert!(bind(&bad).is_err());
                bad = c.clone();
                bad.issue_seq = n;
                assert!(bind(&bad).is_err());
                bad = c.clone();
                bad.tag.clear();
                assert!(bind(&bad).is_err());
                let original = basket
                    .legs
                    .iter()
                    .map(Instruction::from)
                    .collect::<Vec<_>>();
                assert!(arm.matches(&original));
                for i in 0..original.len() {
                    let mut changed = original.clone();
                    let o = &original[i];
                    for field in 0..8 {
                        let mut l = o.clone();
                        match field {
                            0 => l.buy = !o.buy,
                            1 => l.reduce_only = !o.reduce_only,
                            2 => l.listing.0.push(0),
                            3 => l.origin.push('!'),
                            4 => l.limit = o.limit.add(&Q::one()),
                            5 => l.quantity = o.quantity.add(&Q::one()),
                            6 => l.condition.push('!'),
                            7 => {
                                l.book_seq = if o.book_seq.is_none() {
                                    Some(issue.seq)
                                } else {
                                    None
                                }
                            }
                            _ => unreachable!(),
                        }
                        changed[i] = l;
                        assert!(!arm.matches(&changed));
                    }
                    if !verify {
                        legs += 1;
                    }
                }
                explored += 1;
            }
            Ok(())
        })?;
        if verify {
            assert_eq!(explored, checked);
        } else {
            checked = explored;
        }
        if checked == 0
            || legs == 0
            || arms.len() != arms.values().collect::<BTreeSet<_>>().len()
            || concrete.len() != checked
        {
            return Err("empty or ambiguous action control".into());
        }
        println!(
            "{}",
            json!({"no_fill_law_action_pairs":compatible,"nonmatching_completions":incompatible,"verify":verify,"pairs":counts.paired,"refused":counts.refused,"menus":menus,"roles_and_tags":arms.len(),"realizations":concrete.len(),"legs":legs,"altered_instructions_rejected":8*legs,"misbound_citations_rejected":6*explored})
        );
    }
    Ok(())
}
