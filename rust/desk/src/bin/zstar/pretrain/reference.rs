//! A rival is sampled from the fit inventory, excluding the observed
//! amount. Quantities are kept as rationals until the neural boundary.
use super::*;
use latent::archive::Comparison;

struct Atom {
    value: Q,
    start: u64,
    count: u64,
}

pub(super) struct Reference {
    atoms: Vec<Atom>,
    index: BTreeMap<String, usize>,
    scale: Q,
    total: u64,
}

/// Fixed before fitting. The observed outcome, file order, evaluation
/// score and archive cutoff do not seed the random draw.
fn draw(seed: u64, claim: &exact::name::Agreement, width: u64) -> u64 {
    let registry = claim.id().registry();
    let mut key = Vec::from(b"semarb/archived-rival/1".as_slice());
    key.extend_from_slice(&seed.to_le_bytes());
    key.extend_from_slice(&registry.len().to_le_bytes());
    key.extend_from_slice(registry);
    key.extend_from_slice(claim.id().code());
    let threshold = width.wrapping_neg() % width;
    loop {
        let bits = sha256_bytes(&key);
        let n = u64::from_le_bytes(bits[..8].try_into().expect("digest prefix"));
        if n >= threshold {
            return n % width;
        }
        key.extend_from_slice(&bits);
    }
}

impl Reference {
    pub(super) fn from_counts(counts: &BTreeMap<String, u64>) -> Result<Self, String> {
        let mut atoms = Vec::new();
        let mut index = BTreeMap::new();
        let mut total = 0u64;
        let mut scale = Q::zero();
        for (quantity, &count) in counts {
            let value = intake::forecast::number(quantity)?;
            if q_to_ratio_string(&value) != *quantity || count == 0 {
                return Err("noncanonical empirical grade".into());
            }
            scale = scale.max(&value.abs());
            index.insert(quantity.clone(), atoms.len());
            atoms.push(Atom {
                value,
                start: total,
                count,
            });
            total = total
                .checked_add(count)
                .ok_or("reference measure overflow")?;
        }
        Ok(Self {
            atoms,
            index,
            scale,
            total,
        })
    }

    fn rival(&self, observed: &Atom, draw: u64) -> &Atom {
        let rank = if draw < observed.start {
            draw
        } else {
            draw + observed.count
        };
        &self.atoms[self.atoms.partition_point(|a| a.start + a.count <= rank)]
    }

    pub(super) fn compare(
        &self,
        seed: u64,
        case: &Observation<'_>,
    ) -> Result<Option<(Comparison, f64)>, String> {
        let Some(&i) = self.index.get(&q_to_ratio_string(&case.amount)) else {
            return Ok(None);
        };
        let Event::ListingDeclared { listing, .. } = case.declaration else {
            return Err("expected declared listing".into());
        };
        let observed = &self.atoms[i];
        let width = self.total - observed.count;
        if width == 0 {
            return Ok(None);
        }
        let other = self.rival(observed, draw(seed, listing, width));
        let lesson = Comparison::observed(
            case.declaration,
            [
                (&observed.value, observed.count),
                (&other.value, other.count),
            ],
            self.total,
            &self.scale,
        )
        .map_err(|e| e.to_string())?;
        // Negative log probability using the fit population alone. The
        // same sampling correction applies to this reference forecast.
        let loss = (crate::pretrain::as_f64(width)
            / crate::pretrain::as_f64(self.total - other.count))
        .ln_1p();
        Ok(Some((lesson, loss)))
    }
}
