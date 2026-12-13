//! Check the image of the traversal, not just its counter. A shape is an
//! ordered set of original ticket indices. A bound either covers that shape
//! and extensions by optional tickets, or a box of lot counts on that shape.
//! Incumbents are evaluated separately and subtracted from every box.
use super::*;

type Shape = Vec<usize>;
type Region = Vec<(Q, Q)>;

#[derive(Default)]
struct Cells {
    // Multiple assignments of a single vector count once.
    points: BTreeMap<Vec<String>, Region>,
    boxes: Vec<Region>,
    extensions: Option<Shape>,
}

fn indices(v: &Value) -> Result<Shape, String> {
    serde_json::from_value(v.clone()).map_err(|_| "invalid ticket ordinals".into())
}

fn count(n: usize) -> Result<Q, String> {
    Ok(Q::from_u64(
        u64::try_from(n).map_err(|_| "comparison count overflow")?,
    ))
}

// Bipartitions of a quantity box are separated along at least one axis.
// Find a separating plane independently of the searcher's splitting rule.
// No loop depends on the number of lots inside a certified region.
fn disjoint(cells: &Cells) -> Result<(), String> {
    if cells.boxes.is_empty() {
        return Ok(());
    }
    let regions = cells
        .boxes
        .iter()
        .chain(cells.points.values())
        .collect::<Vec<_>>();
    let mut stack = vec![regions];
    while let Some(mut group) = stack.pop() {
        if group.len() < 2 {
            continue;
        }
        let mut separated = false;
        for axis in 0..group[0].len() {
            group.sort_unstable_by(|a, b| proposer::qmath::q_cmp(&a[axis].0, &b[axis].0));
            let mut high = &group[0][axis].1;
            let mut split = None;
            for (i, r) in group.iter().enumerate().skip(1) {
                if r[axis].0.sub(high).is_positive()
                    && split.is_none_or(|k: usize| {
                        i.abs_diff(group.len() / 2) < k.abs_diff(group.len() / 2)
                    })
                {
                    split = Some(i);
                }
                if r[axis].1.sub(high).is_positive() {
                    high = &r[axis].1;
                }
            }
            if let Some(k) = split {
                stack.push(group.split_off(k));
                stack.push(group);
                separated = true;
                break;
            }
        }
        if !separated {
            return Err("overlapping or nonpartitioned quantity bounds".into());
        }
    }
    Ok(())
}

pub(super) fn check(row: &Value) -> Result<(), String> {
    let family = &row["family"];
    let Some(menu) = family["orders"].as_array() else {
        return Ok(());
    };
    let coverage = &family["coverage"];
    let seeds: Vec<Shape> = serde_json::from_value(family["incumbents"].clone())
        .map_err(|_| "missing declared ticket sets")?;
    let mut missing = seeds.iter().cloned().collect::<BTreeSet<_>>();
    let mut cells = BTreeMap::<Shape, Cells>::new();
    let mut visited = 0usize;
    let mut bounded = Q::zero();
    for x in row["funded_components"].as_array().into_iter().flatten()
        .flat_map(|component| component["conditional"]["excluded_allocations"].as_array().into_iter().flatten())
    {
        let action = usize::try_from(x["action"].as_u64().ok_or("missing allocation action")?)
            .map_err(|_| "action overflow")?;
        if let Some(i) = action.checked_sub(1) {
            missing.remove(seeds.get(i).ok_or("foreign seed refusal")?);
        }
    }
    for item in row["alternatives"]
        .as_array()
        .ok_or("missing allocations")?
    {
        if item["legs"].is_null() {
            if !item["refused"].is_string() || item.get("program").is_some() {
                return Err("missing seed batch disposition".into());
            }
            missing.clear();
            continue;
        }
        let ids = indices(&item["legs"])?;
        let mut point = Vec::new();
        let mut key = Vec::new();
        let sizes = item["quantities"]
            .as_array()
            .ok_or("unbound quantity point")?;
        if sizes.len() != ids.len() {
            return Err("incomplete assignment dimensions".into());
        }
        let mut maximal = true;
        for (&i, q) in ids.iter().zip(sizes) {
            let t = menu.get(i).ok_or("unknown comparison ticket")?;
            let k = proposer::qmath::q_div(&rational(q)?, &rational(&t["lot"])?)
                .map_err(|e| e.to_string())?;
            maximal &= k == rational(&t["lots"])?;
            key.push(ratio(&k));
            point.push((k.clone(), k));
        }
        if maximal && seeds.contains(&ids) {
            missing.remove(&ids);
            continue;
        }
        if ids.iter().any(|&i| menu[i].get("refused").is_some()) {
            return Err("retired additional visit".into());
        }
        if cells
            .entry(ids)
            .or_default()
            .points
            .insert(key, point)
            .is_none()
        {
            visited += 1;
        }
    }
    if !missing.is_empty() || count(visited)? != rational(&coverage["additional_visited"])? {
        return Err("missing or substituted portfolio disposition".into());
    }
    for exclusion in family["exclusions"].as_array().into_iter().flatten() {
        let ids = indices(&exclusion["selected"])?;
        let optional = indices(&exclusion["optional"])?;
        let ranges = exclusion["lot_ranges"]
            .as_array()
            .ok_or("missing lot ranges")?;
        if ranges.len() != ids.len() || exclusion["bound"].is_null() {
            return Err("missing quantity proof".into());
        }
        let mut books = BTreeSet::new();
        let mut factors = BTreeMap::new();
        let mut region = Vec::new();
        let mut volume = Q::one();
        let mut maximal = true;
        let mut previous = None;
        for (j, &i) in ids.iter().chain(&optional).enumerate() {
            let t = menu.get(i).ok_or("unknown bounded ticket")?;
            let b = t["book_group"].as_u64().ok_or("missing physical book")?;
            if t.get("refused").is_some() || previous.is_some_and(|p| p >= i) || books.contains(&b)
            {
                return Err("invalid bounded support".into());
            }
            previous = Some(i);
            let n = rational(&t["lots"])?;
            let first = rational(&t["first_lot"])?;
            if !first.is_positive() || n.sub(&first).is_negative()
                || !matches!(first.floored().part, Part::Whole)
                || !matches!(n.floored().part, Part::Whole)
            {
                return Err("invalid lot interval".into());
            }
            if let Some(r) = ranges.get(j) {
                books.insert(b);
                let (lo, hi) = (rational(&r[0])?, rational(&r[1])?);
                if lo.sub(&first).is_negative()
                    || hi.sub(&lo).is_negative()
                    || hi.sub(&n).is_positive()
                    || !matches!(lo.floored().part, Part::Whole)
                    || !matches!(hi.floored().part, Part::Whole)
                    || (!optional.is_empty() && (lo != first || hi != n))
                {
                    return Err("invalid quantity box".into());
                }
                maximal &= hi == n;
                volume = volume.mul(&hi.sub(&lo).add(&Q::one()));
                region.push((lo, hi));
            } else {
                let f = factors.entry(b).or_insert_with(Q::one);
                *f = f.add(&n.sub(&first).add(&Q::one()));
            }
        }
        for v in factors.values() {
            volume = volume.mul(v);
        }
        if ids.is_empty() {
            volume = volume.sub(&Q::one());
        }
        if maximal {
            let declared = seeds
                .iter()
                .filter(|s| {
                    s.get(..ids.len()) == Some(ids.as_slice())
                        && s[ids.len()..]
                            .iter()
                            .all(|v| optional.binary_search(v).is_ok())
                })
                .count();
            volume = volume.sub(&count(declared)?);
        }
        if !volume.is_positive() || volume != rational(&exclusion["covered_additional"])? {
            return Err("wrong quantity bound volume".into());
        }
        bounded = bounded.add(&volume);
        let group = cells.entry(ids).or_default();
        if !optional.is_empty() && group.extensions.replace(optional).is_some() {
            return Err("duplicate bounded prefix".into());
        }
        group.boxes.push(region);
    }
    if bounded != rational(&coverage["additional_bounded"])? {
        return Err("unaccounted bounded allocations".into());
    }
    for (ids, group) in &cells {
        for k in 0..ids.len() {
            if let Some(more) = cells.get(&ids[..k]).and_then(|c| c.extensions.as_ref()) {
                if ids[k..].iter().all(|v| more.binary_search(v).is_ok()) {
                    return Err("bounded prefix revisited".into());
                }
            }
        }
        disjoint(group)?;
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn original_ladders_reject_equal_count_substitution_and_overlapping_bounds() -> Result<(), String> {
    use super::super::group::{Batch, Family};
    use crate::settlement::observation::Program;
    let view = crate::economic::interval::controls::original(true);
    let now = view.last_stamp().ok_or("missing quote clock")?.wall_ns;
    let spec = json!({"schema":3,"role":"joint","first_ns":now,"period_ns":60000000000_u64,"width_ns":5000000000_u64,"cadence_ns":60000000000_u64,"windows_per_period":1,"risk":"1/20","floor":"1/2","contamination":"1/20","learning_rate":0.001,"claims":[],"payouts":[],"group":{"native":true,"sweep":true,"unit":["asset","USD"],"buy":true,"lots":1,"condition":"limit_ioc"},"portfolio":{"estimator_sha256":vec![4u8;32],"horizon_ns":600000000000_u64,"orders":[],"groups":[],"scenarios":[]}});
    let plan = Program::parse(&serde_json::to_vec(&spec).unwrap())?;
    let inspected = plan.inspect_rolling(&view)?;
    let domain = serde_json::from_value(inspected["domain"].clone()).map_err(|e| e.to_string())?;
    let menu = serde_json::from_value(inspected["menu"].clone()).map_err(|e| e.to_string())?;
    let mut row = json!({});
    let mut f = Family::new(&view, &domain, Some((&menu, crate::economic::interval::Registration::SWEEP)), true, &mut row)?;
    f.refresh(&view, &view, &domain, &menu, &mut row)?;
    let mut items = Vec::new();
    // Deliberately partition through both the support and quantity stages.
    // A test token exercises incidence, not the economics of a ceiling.
    while let Some(batch) = f.next(|ids, optional, spans| {
        let by_shape = ids == [0] && !optional.is_empty();
        let by_quantity =
            ids.len() == 1 && optional.is_empty() && spans[0].lo.sub(&Q::one()).is_positive();
        Ok((by_shape || by_quantity).then(|| json!("test partition")))
    })? {
        match batch {
            Batch::Declared => items.push(json!({"legs":null,"refused":"test batch"})),
            Batch::Joint(ids,sizes) => items.push(json!({"legs":ids,"quantities":sizes.iter().map(ratio).collect::<Vec<_>>(),"refused":"test point"})),
        }
    }
    f.finish(&mut row)?;
    assert_eq!(row["family"]["coverage"]["current"], "1549");
    row["alternatives"] = json!(items);
    super::explain(&mut row)?;
    let mut duplicate = row.clone();
    duplicate["alternatives"][1] = row["alternatives"][2].clone();
    assert!(super::explain(&mut duplicate).is_err());
    let bounds = row["family"]["exclusions"]
        .as_array()
        .ok_or("missing branch exclusions")?;
    let mut overlapping = row.clone();
    let j = bounds
        .iter()
        .position(|b| b["optional"] == json!([]) && b["lot_ranges"][0][0] != b["lot_ranges"][0][1])
        .ok_or("no quantity branch")?;
    let region = &mut overlapping["family"]["exclusions"][j]["lot_ranges"][0];
    let width = rational(&region[1])?.sub(&rational(&region[0])?);
    *region = json!(["1", ratio(&width.add(&Q::one()))]);
    assert!(super::explain(&mut overlapping).is_err());
    Ok(())
}
