//! Lossless, shared source identity and sparse exact-number serialization.
//!
//! Source chains and native contract names occur once; level bindings refer to their canonical
//! table rows. Numerical dimensions are explicit even when every coordinate is zero. These
//! encodings do not change the complete vectors/matrix supplied to the independent verifier.

use std::collections::BTreeMap;
use std::fmt::Write;

use exact::liquidity::{ResourceCapacity, RouteCapacity};
use exact::name::{Agreement, Source};
use exact::num::{Mag, Q};
use exact::schema::Digest;
use exact::sparse::SparseMatrix;
use serde_json::{Value, json};
use view::liquidity::{BookObservation, LiquidityInventory, SharedBookMirrorBinding};
use view::{VenueTermRule, scoped_key};

use super::{NameKey, NativeLevel, integer, mag_string, name, qs, side_string};

fn table(encoding: &str, fields: &[&str], length: usize, entries: String) -> Value {
    let mut output = serde_json::Map::new();
    output.insert("encoding".to_owned(), Value::String(encoding.to_owned()));
    output.insert("fields".to_owned(), json!(fields));
    output.insert("length".to_owned(), json!(length));
    output.insert("entries".to_owned(), Value::String(entries));
    Value::Object(output)
}

type SourceIdentity = (NameKey, Option<Vec<u8>>);

fn source_index(
    source: &Source,
    digest: Option<&Digest>,
    indices: &mut BTreeMap<SourceIdentity, usize>,
    entries: &mut Vec<u8>,
) -> usize {
    let key = (
        scoped_key(source.id()),
        digest.map(|digest| digest.bytes().to_vec()),
    );
    if let Some(index) = indices.get(&key) {
        return *index;
    }
    let index = indices.len();
    serde_json::to_writer(
        &mut *entries,
        &json!([name(source.id()), digest.map(|digest| digest.bytes())]),
    )
    .expect("source identity consists of JSON values");
    entries.push(b'\n');
    indices.insert(key, index);
    index
}

/// Keep each source/version once and retain every listing's complete unresolved closure as
/// references to that table. JSON lines store the same exact values without allocating one
/// in-memory JSON tree for every repeated source in the full listing universe.
pub(super) fn governing_obligations(
    view: &view::View,
    corpus: &reading::corpus::Corpus,
) -> Option<Value> {
    let mut sources = BTreeMap::new();
    let mut source_entries = Vec::new();
    let mut closure_entries = Vec::new();
    let mut length = 0;
    for book in reading::corpus::Rulebook::listings(view) {
        let closure = book.close(corpus);
        if closure.owed.is_empty() && closure.disputed.is_empty() && closure.unread.is_empty() {
            continue;
        }
        let owed = closure
            .owed
            .iter()
            .map(|source| source_index(source, None, &mut sources, &mut source_entries))
            .collect::<Vec<_>>();
        let disputed = closure
            .disputed
            .iter()
            .map(|source| source_index(source, None, &mut sources, &mut source_entries))
            .collect::<Vec<_>>();
        let unread = closure
            .unread
            .iter()
            .map(|document| {
                let version = document.version();
                source_index(
                    &version.source,
                    Some(&version.digest),
                    &mut sources,
                    &mut source_entries,
                )
            })
            .collect::<Vec<_>>();
        serde_json::to_writer(
            &mut closure_entries,
            &json!([name(book.listing.agreement.id()), owed, disputed, unread]),
        )
        .expect("source closure consists of JSON values");
        closure_entries.push(b'\n');
        length += 1;
    }
    if length == 0 {
        return None;
    }
    Some(json!({
        "sources":table("source_identity_json_lines_v1", &["source","digest"], sources.len(),
            String::from_utf8(source_entries).expect("JSON serialization emits UTF-8")),
        "closures":table("governing_closure_json_lines_v1", &["listing","owed","disputed","unread"], length,
            String::from_utf8(closure_entries).expect("JSON serialization emits UTF-8"))
    }))
}

pub(super) fn resource_capacities(resources: &[ResourceCapacity]) -> Value {
    let mut entries = String::new();
    for resource in resources {
        writeln!(
            &mut entries,
            "{},{},{},{}",
            resource.id,
            resource.source,
            resource.observation,
            qs(&resource.capacity)
        )
        .expect("writing to a string cannot fail");
    }
    table(
        "resource_capacity_rational_lines_v1",
        &["id", "source", "observation", "capacity"],
        resources.len(),
        entries,
    )
}

pub(super) fn route_capacities(routes: &[RouteCapacity]) -> Value {
    let mut entries = String::new();
    for route in routes {
        writeln!(
            &mut entries,
            "{},{},{},{},{},{}",
            route.id,
            route.resource_id,
            route.source,
            route.observation,
            qs(&route.units),
            qs(&route.capacity)
        )
        .expect("writing to a string cannot fail");
    }
    table(
        "route_capacity_rational_lines_v1",
        &[
            "id",
            "resource_id",
            "source",
            "observation",
            "units",
            "capacity",
        ],
        routes.len(),
        entries,
    )
}

pub(super) fn native_levels(levels: &[NativeLevel]) -> Value {
    let mut entries = String::new();
    for level in levels {
        writeln!(
            &mut entries,
            "{},{},{}",
            level.route_id,
            qs(&level.price),
            qs(&level.capacity)
        )
        .expect("writing to a string cannot fail");
    }
    table(
        "native_level_rational_lines_v1",
        &["route_id", "price", "capacity"],
        levels.len(),
        entries,
    )
}

pub(super) fn vector(values: &[Q]) -> Value {
    let mut entries = String::new();
    let mut nonzeros = 0usize;
    for (index, value) in values
        .iter()
        .enumerate()
        .filter(|(_, value)| !value.is_zero())
    {
        writeln!(&mut entries, "{index},{}", qs(value)).expect("writing to a string cannot fail");
        nonzeros += 1;
    }
    let mut output = serde_json::Map::new();
    output.insert("encoding".to_owned(), json!("indexed_rational_lines_v1"));
    output.insert("length".to_owned(), json!(values.len()));
    output.insert("implicit".to_owned(), json!("0"));
    output.insert("nonzeros".to_owned(), json!(nonzeros));
    output.insert("entries".to_owned(), Value::String(entries));
    Value::Object(output)
}

pub(super) fn rows(values: &[Vec<Q>]) -> Value {
    let mut output = serde_json::Map::new();
    output.insert("length".to_owned(), json!(values.len()));
    output.insert(
        "rows".to_owned(),
        Value::Array(values.iter().map(|row| vector(row)).collect()),
    );
    Value::Object(output)
}

pub(super) fn matrix(matrix: &SparseMatrix) -> Value {
    let mut entries = String::new();
    let mut nonzeros = 0usize;
    for coefficient in &matrix.coefficients {
        if !coefficient.value.is_zero() {
            writeln!(
                &mut entries,
                "{},{},{}",
                coefficient.row,
                coefficient.column,
                qs(&coefficient.value)
            )
            .expect("writing to a string cannot fail");
            nonzeros += 1;
        }
    }
    let mut output = serde_json::Map::new();
    output.insert("encoding".to_owned(), json!("row_column_rational_lines_v1"));
    output.insert("rows".to_owned(), json!(matrix.rows));
    output.insert("columns".to_owned(), json!(matrix.columns));
    output.insert("implicit".to_owned(), json!("0"));
    output.insert("nonzeros".to_owned(), json!(nonzeros));
    output.insert("entries".to_owned(), Value::String(entries));
    Value::Object(output)
}

#[derive(Default)]
struct RecordChains {
    pointers: BTreeMap<(usize, usize), usize>,
    values: BTreeMap<Vec<String>, usize>,
    rows: Vec<Value>,
}

impl RecordChains {
    fn intern(&mut self, records: &[Mag]) -> usize {
        // Arc storage shares a chain across its levels. The address is only a local lookup
        // accelerator; persisted IDs are assigned by deterministic traversal and full values.
        let pointer = (records.as_ptr().addr(), records.len());
        if let Some(&id) = self.pointers.get(&pointer) {
            return id;
        }
        let values: Vec<_> = records.iter().map(mag_string).collect();
        let id = match self.values.get(&values) {
            Some(&id) => id,
            None => {
                let id = self.rows.len() + 1;
                self.rows.push(json!({"id":id,"records":values}));
                self.values.insert(values, id);
                id
            }
        };
        self.pointers.insert(pointer, id);
        id
    }
}

type ProvenanceKey = (usize, usize, Option<usize>, Option<usize>, usize, usize);

#[derive(Default)]
struct SourceTables {
    contracts: BTreeMap<(String, NameKey), usize>,
    contract_rows: Vec<Value>,
    observations: BTreeMap<BookObservation, usize>,
    observation_rows: Vec<Value>,
    record_chains: RecordChains,
    mirrors: BTreeMap<String, usize>,
    mirror_rows: Vec<Value>,
    provenance: BTreeMap<ProvenanceKey, usize>,
    provenance_rows: Vec<Value>,
}

impl SourceTables {
    fn contract(&mut self, origin: &str, listing: &Agreement) -> usize {
        let key = (origin.to_owned(), scoped_key(listing.id()));
        match self.contracts.get(&key) {
            Some(&id) => id,
            None => {
                let id = self.contract_rows.len() + 1;
                self.contract_rows
                    .push(json!({"id":id,"origin":origin,"listing":name(listing.id())}));
                self.contracts.insert(key, id);
                id
            }
        }
    }

    fn observation(&mut self, observation: &BookObservation) -> usize {
        if let Some(&id) = self.observations.get(observation) {
            return id;
        }
        let contract = self.contract(&observation.origin, &observation.listing);
        let id = self.observation_rows.len() + 1;
        self.observation_rows.push(
            json!({"id":id,"contract":contract,"stream_id":observation.stream_id,
            "epoch":observation.epoch,"cut":observation.cut,"sequence":observation.sequence}),
        );
        self.observations.insert(observation.clone(), id);
        id
    }

    fn mirror(&mut self, binding: &SharedBookMirrorBinding) -> usize {
        let VenueTermRule::SharedBookMirror(rule) = &binding.term.rule else {
            unreachable!("the common inventory only creates mirror bindings from mirror rules")
        };
        let records = self.record_chains.intern(&binding.records);
        let value = json!({"origin":binding.term.origin,"term_id":binding.term.id,
            "effective_from":binding.term.effective_from.as_ref().map(|t|integer(t.ticks_ns())),
            "effective_until":binding.term.effective_until.as_ref().map(|t|integer(t.ticks_ns())),
            "scope":{"role":binding.term.scope.role.map(|r|format!("{r:?}")),"when":binding.term.scope.when.iter().map(|w|json!({"term":w.term,"values":w.values})).collect::<Vec<_>>()},
            "canonical_suffix":rule.canonical_suffix,"mirror_suffix":rule.mirror_suffix,"full_payout":qs(&rule.full_payout),
            "records":records,
            "citations":binding.term.provenance.iter().map(|p|json!({"source":p.doc_key,"digest":p.sha256.bytes(),"from":p.from,"through":p.through})).collect::<Vec<_>>()});
        let key = value.to_string();
        match self.mirrors.get(&key) {
            Some(&id) => id,
            None => {
                let id = self.mirror_rows.len() + 1;
                self.mirror_rows.push(json!({"id":id,"rule":value}));
                self.mirrors.insert(key, id);
                id
            }
        }
    }
}

pub(super) fn liquidity(inventory: &LiquidityInventory) -> Value {
    let mut tables = SourceTables::default();
    let mut resources = String::new();
    for binding in &inventory.resource_bindings {
        let contract = tables.contract(&binding.key.origin, &binding.key.canonical_listing);
        let observation = tables.observation(&binding.observation);
        let records = tables.record_chains.intern(&binding.records);
        writeln!(
            &mut resources,
            "{},{},{},{},{},{}",
            binding.id,
            contract,
            side_string(binding.key.canonical_side),
            qs(&binding.key.canonical_price),
            observation,
            records
        )
        .expect("writing to a string cannot fail");
    }
    let mut routes = String::new();
    for binding in inventory.route_bindings.iter() {
        let contract = tables.contract(&binding.key.origin, &binding.key.listing);
        let canonical = tables.contract(
            &binding.resource_key.origin,
            &binding.resource_key.canonical_listing,
        );
        let authoritative = tables.observation(&binding.authoritative);
        let native = binding
            .native_observation
            .as_ref()
            .map(|o| tables.observation(o));
        let mirror = binding.mirror.as_ref().map(|m| tables.mirror(m));
        let records = tables.record_chains.intern(&binding.records);
        let key = (contract, authoritative, native, mirror, records, canonical);
        let provenance = match tables.provenance.get(&key) {
            Some(&id) => id,
            None => {
                let id = tables.provenance_rows.len() + 1;
                tables.provenance_rows.push(json!({"id":id,"contract":contract,"canonical_contract":canonical,
                    "authoritative_observation":authoritative,"native_observation":native,"mirror_rule":mirror,"record_chain":records}));
                tables.provenance.insert(key, id);
                id
            }
        };
        let capacity = inventory
            .route_capacity(binding.id)
            .expect("common inventory route binding resolves");
        writeln!(
            &mut routes,
            "{},{},{},{},{},{}",
            binding.id,
            contract,
            side_string(binding.key.side),
            qs(&binding.key.price),
            capacity.resource_id,
            provenance
        )
        .expect("writing to a string cannot fail");
    }
    let mut output = serde_json::Map::new();
    output.insert("encoding".to_owned(), json!("interned_native_liquidity_v2"));
    output.insert("contracts".to_owned(), Value::Array(tables.contract_rows));
    output.insert(
        "book_observations".to_owned(),
        Value::Array(tables.observation_rows),
    );
    output.insert(
        "record_chains".to_owned(),
        Value::Array(tables.record_chains.rows),
    );
    output.insert("mirror_rules".to_owned(), Value::Array(tables.mirror_rows));
    output.insert(
        "route_provenance".to_owned(),
        Value::Array(tables.provenance_rows),
    );
    output.insert(
        "resource_bindings".to_owned(),
        table(
            "resource_binding_lines_v1",
            &[
                "id",
                "contract",
                "side",
                "price",
                "book_observation",
                "record_chain",
            ],
            inventory.resource_bindings.len(),
            resources,
        ),
    );
    output.insert(
        "route_bindings".to_owned(),
        table(
            "route_binding_lines_v1",
            &[
                "id",
                "contract",
                "side",
                "price",
                "resource_id",
                "provenance",
            ],
            inventory.route_bindings.len(),
            routes,
        ),
    );
    Value::Object(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::certificate::Verdict;
    use exact::decimal::{self, Exponents};
    use exact::sparse::{SparseCoefficient, check_sparse_structure};

    fn decoded_table<'a>(
        value: &'a Value,
        encoding: &str,
        fields: &[&str],
    ) -> Result<Vec<Vec<&'a str>>, String> {
        if value["encoding"] != encoding || value["fields"] != json!(fields) {
            return Err("unknown table encoding or field order".to_owned());
        }
        let entries = value["entries"].as_str().ok_or("table entries")?;
        if !entries.is_empty() && entries.as_bytes().last() != Some(&b'\n') {
            return Err("unterminated table row".to_owned());
        }
        let rows: Vec<Vec<_>> = entries
            .lines()
            .map(|line| line.split(',').collect())
            .collect();
        if rows.iter().any(|row| row.len() != fields.len())
            || Some(u64::try_from(rows.len()).map_err(|e| e.to_string())?)
                != value["length"].as_u64()
        {
            return Err("table row count or arity".to_owned());
        }
        Ok(rows)
    }

    fn positive_id(field: &str) -> Result<u64, String> {
        let value = field.parse::<u64>().map_err(|e| e.to_string())?;
        if value == 0 || value.to_string() != field {
            return Err("noncanonical or missing identity".to_owned());
        }
        Ok(value)
    }

    fn decoded_resources(value: &Value) -> Result<Vec<ResourceCapacity>, String> {
        let rows = decoded_table(
            value,
            "resource_capacity_rational_lines_v1",
            &["id", "source", "observation", "capacity"],
        )?;
        let mut ids = std::collections::BTreeSet::new();
        let mut result = Vec::new();
        for row in rows {
            let id = positive_id(row[0])?;
            if !ids.insert(id) {
                return Err("duplicate resource identity".to_owned());
            }
            result.push(ResourceCapacity {
                id,
                source: positive_id(row[1])?,
                observation: positive_id(row[2])?,
                capacity: rational(row[3])?,
            });
        }
        Ok(result)
    }

    fn decoded_routes(value: &Value) -> Result<Vec<RouteCapacity>, String> {
        let rows = decoded_table(
            value,
            "route_capacity_rational_lines_v1",
            &[
                "id",
                "resource_id",
                "source",
                "observation",
                "units",
                "capacity",
            ],
        )?;
        let mut ids = std::collections::BTreeSet::new();
        let mut result = Vec::new();
        for row in rows {
            let id = positive_id(row[0])?;
            if !ids.insert(id) {
                return Err("duplicate native route identity".to_owned());
            }
            result.push(RouteCapacity {
                id,
                resource_id: positive_id(row[1])?,
                source: positive_id(row[2])?,
                observation: positive_id(row[3])?,
                units: rational(row[4])?,
                capacity: rational(row[5])?,
            });
        }
        Ok(result)
    }

    fn rational(text: &str) -> Result<Q, String> {
        let parts: Vec<_> = text.split('/').collect();
        let numerator =
            decimal::read(parts[0].as_bytes(), Exponents::None).ok_or("invalid numerator")?;
        let value = match parts.as_slice() {
            [_] => numerator,
            [_, denominator] => {
                let denominator = decimal::read(denominator.as_bytes(), Exponents::None)
                    .ok_or("invalid denominator")?;
                if !denominator.is_positive() {
                    return Err("denominator must be positive".to_owned());
                }
                proposer::qmath::q_div(&numerator, &denominator).map_err(|e| e.to_string())?
            }
            _ => return Err("rational has multiple separators".to_owned()),
        };
        if qs(&value) != text {
            return Err("rational is not in canonical reduced form".to_owned());
        }
        Ok(value)
    }

    fn decoded_vector(value: &Value) -> Result<Vec<Q>, String> {
        if value["encoding"] != "indexed_rational_lines_v1" || value["implicit"] != "0" {
            return Err("unknown vector encoding".to_owned());
        }
        let length = usize::try_from(value["length"].as_u64().ok_or("vector length")?)
            .map_err(|e| e.to_string())?;
        let mut entries = Vec::new();
        let mut previous = None;
        let text = value["entries"].as_str().ok_or("vector entries")?;
        if !text.is_empty() && text.as_bytes().last() != Some(&b'\n') {
            return Err("unterminated vector entry".to_owned());
        }
        for entry in text.lines() {
            let pair: Vec<_> = entry.split(',').collect();
            let [index, coefficient] = pair.as_slice() else {
                return Err("vector pair arity".to_owned());
            };
            let index = index.parse::<usize>().map_err(|e| e.to_string())?;
            let coefficient = rational(coefficient)?;
            if index >= length || previous.is_some_and(|p| p >= index) || coefficient.is_zero() {
                return Err("vector coordinate order, bounds or zero".to_owned());
            }
            previous = Some(index);
            entries.push((index, coefficient));
        }
        if Some(u64::try_from(entries.len()).map_err(|e| e.to_string())?)
            != value["nonzeros"].as_u64()
        {
            return Err("vector nonzero count".to_owned());
        }
        let mut result = vec![Q::zero(); length];
        for (index, coefficient) in entries {
            result[index] = coefficient;
        }
        Ok(result)
    }

    fn decoded_matrix(value: &Value) -> Result<SparseMatrix, String> {
        if value["encoding"] != "row_column_rational_lines_v1" || value["implicit"] != "0" {
            return Err("unknown matrix encoding".to_owned());
        }
        let rows = usize::try_from(value["rows"].as_u64().ok_or("matrix rows")?)
            .map_err(|e| e.to_string())?;
        let columns = usize::try_from(value["columns"].as_u64().ok_or("matrix columns")?)
            .map_err(|e| e.to_string())?;
        let mut coefficients = Vec::new();
        let entries = value["entries"].as_str().ok_or("matrix entries")?;
        if !entries.is_empty() && entries.as_bytes().last() != Some(&b'\n') {
            return Err("unterminated matrix row".to_owned());
        }
        for line in entries.lines() {
            let fields: Vec<_> = line.split(',').collect();
            let [row, column, coefficient] = fields.as_slice() else {
                return Err("matrix triplet arity".to_owned());
            };
            let row = row.parse::<usize>().map_err(|e| e.to_string())?;
            let column = column.parse::<usize>().map_err(|e| e.to_string())?;
            let value = rational(coefficient)?;
            if value.is_zero() {
                return Err("explicit zero is not canonical".to_owned());
            }
            coefficients.push(SparseCoefficient { row, column, value });
        }
        if Some(u64::try_from(coefficients.len()).map_err(|e| e.to_string())?)
            != value["nonzeros"].as_u64()
        {
            return Err("matrix nonzero count".to_owned());
        }
        let result = SparseMatrix {
            rows,
            columns,
            coefficients,
        };
        if !matches!(check_sparse_structure(&result), Verdict::Established { .. }) {
            return Err("matrix structure".to_owned());
        }
        Ok(result)
    }

    #[test]
    fn exact_sparse_payloads_reconstruct_independently_including_implicit_coordinates() {
        let third = rational("-1/3").expect("rational");
        let huge = rational("123456789012345678901234567891/7").expect("wide rational");
        let original = vec![Q::zero(), third.clone(), Q::zero(), huge.clone(), Q::zero()];
        assert!(decoded_vector(&vector(&original)).expect("vector decode") == original);
        let original = SparseMatrix {
            rows: 4,
            columns: 5,
            coefficients: vec![
                SparseCoefficient {
                    row: 0,
                    column: 1,
                    value: third,
                },
                SparseCoefficient {
                    row: 3,
                    column: 4,
                    value: huge,
                },
            ],
        };
        assert!(decoded_matrix(&matrix(&original)).expect("matrix decode") == original);
        let empty = SparseMatrix {
            rows: 3,
            columns: 7,
            coefficients: Vec::new(),
        };
        assert!(decoded_matrix(&matrix(&empty)).expect("empty matrix") == empty);
    }

    #[test]
    fn sparse_payloads_reject_coordinate_and_rational_forgery() {
        for entries in [
            "1,1\n1,2\n",
            "2,1\n1,2\n",
            "3,1\n",
            "1,1/0\n",
            "1,0\n",
            "1,2/4\n",
        ] {
            assert!(decoded_vector(&json!({"encoding":"indexed_rational_lines_v1","length":3,"implicit":"0","nonzeros":entries.lines().count(),"entries":entries})).is_err());
        }
        for entries in [
            "0,1,1\n0,1,2\n",
            "1,0,1\n0,0,1\n",
            "0,2,1\n",
            "0,0,1/0\n",
            "0,0,2/4\n",
            "0,0,0\n",
        ] {
            assert!(decoded_matrix(&json!({"encoding":"row_column_rational_lines_v1","rows":2,"columns":2,"implicit":"0","nonzeros":entries.lines().count(),"entries":entries})).is_err());
        }
    }

    #[test]
    fn native_capacity_and_price_tables_reconstruct_exact_numbers_and_kernel_inputs() {
        let resources = vec![ResourceCapacity {
            id: 7,
            source: 11,
            observation: 13,
            capacity: rational("3/2").unwrap(),
        }];
        let routes = vec![RouteCapacity {
            id: u64::MAX,
            resource_id: 7,
            source: 11,
            observation: 13,
            units: Q::one(),
            capacity: rational("3/2").unwrap(),
        }];
        let decoded_resources =
            decoded_resources(&resource_capacities(&resources)).expect("resource decode");
        let mut decoded_routes = decoded_routes(&route_capacities(&routes)).expect("route decode");
        assert!(decoded_resources == resources);
        assert!(decoded_routes == routes);
        let usage = [exact::liquidity::RouteUse {
            route_id: u64::MAX,
            quantity: Q::one(),
        }];
        assert!(matches!(
            exact::liquidity::check_shared_liquidity(
                &decoded_resources,
                &decoded_routes,
                &[],
                &usage
            ),
            Verdict::Established { .. }
        ));
        decoded_routes[0].observation = 14;
        assert!(matches!(
            exact::liquidity::check_shared_liquidity(
                &decoded_resources,
                &decoded_routes,
                &[],
                &usage
            ),
            Verdict::Rejected {
                reason: exact::certificate::RejectReason::LiquidityObservationMismatch
            }
        ));

        let wide = rational("123456789012345678901234567891/7").unwrap();
        let levels = [NativeLevel {
            route_id: u64::MAX,
            price: rational("199/1000").unwrap(),
            capacity: wide,
        }];
        let encoded = native_levels(&levels);
        let rows = decoded_table(
            &encoded,
            "native_level_rational_lines_v1",
            &["route_id", "price", "capacity"],
        )
        .unwrap();
        assert_eq!(positive_id(rows[0][0]).unwrap(), levels[0].route_id);
        assert!(rational(rows[0][1]).unwrap() == levels[0].price);
        assert!(rational(rows[0][2]).unwrap() == levels[0].capacity);
    }

    #[test]
    fn native_tables_reject_wrong_shape_identity_and_noncanonical_rationals() {
        for entries in [
            "1,2,3,1\n1,2,3,2\n",
            "0,2,3,1\n",
            "01,2,3,1\n",
            "1,2,3,1/0\n",
            "1,2,3,2/4\n",
            "1,2,3\n",
            "1,2,3,1",
        ] {
            let encoded = table(
                "resource_capacity_rational_lines_v1",
                &["id", "source", "observation", "capacity"],
                entries.lines().count(),
                entries.to_owned(),
            );
            assert!(decoded_resources(&encoded).is_err());
        }
        let valid = table(
            "route_capacity_rational_lines_v1",
            &[
                "id",
                "resource_id",
                "source",
                "observation",
                "units",
                "capacity",
            ],
            1,
            "1,2,3,4,1,3/2\n".to_owned(),
        );
        assert!(decoded_routes(&valid).is_ok());
        let mut wrong_count = valid.clone();
        wrong_count["length"] = json!(2);
        assert!(decoded_routes(&wrong_count).is_err());
        let mut wrong_order = valid;
        wrong_order["fields"][1] = json!("source");
        assert!(decoded_routes(&wrong_order).is_err());
    }

    #[test]
    fn publisher_mirror_identity_is_independent_of_the_archive_locator() {
        use exact::name::{Quantity, Scoped, Source};
        use exact::schema::{Param, ParamValue};
        use view::{Event, RetainedSourceDocument, Stamp, VenueTermRecord, View};

        let publisher_bytes = include_bytes!(
            "../../../rows/evidence/sources/0e75e196d592706afed916e99ec78846c6660d53836c25de38c94c89866f0a0a.pdf"
        );
        let mut declared = intake::Fold::new();
        declared
            .load_venue_terms_bytes(include_bytes!("../../../rows/sources/ibkr.json"))
            .expect("actual dated venue declarations");
        let original = declared
            .view()
            .venue_terms()
            .values()
            .find(|term| {
                matches!(term.rule, VenueTermRule::SharedBookMirror(_))
                    && term
                        .provenance
                        .iter()
                        .any(|citation| citation.doc_key == "forecastex_rulebook_pdf")
            })
            .expect("actual inverse matching rule")
            .clone();
        let listing = Agreement::of(Scoped::of(b"ibkr", b"CFBTC_12102616_46000_NO"));
        let source = Source::of(Scoped::of(
            b"governing-document",
            b"forecastex_rulebook_pdf",
        ));
        let stamp = Stamp {
            wall_ns: 1_796_880_000_000_000_000,
            monotonic_ns: 1,
        };
        let binding = |term: &VenueTermRecord, corrupt: bool| {
            let mut view = View::new();
            view.apply(0, stamp, &Event::VenueTermDeclared(term.clone()));
            view.apply(
                1,
                stamp,
                &Event::ListingDeclared {
                    listing: listing.clone(),
                    constituting_source: Source::of(Scoped::of(b"ibkr", b"tws/v228")),
                    params: vec![Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"exchange")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"exchange", b"FORECASTX")),
                        },
                    }],
                    legs: vec![],
                },
            );
            let mut event =
                RetainedSourceDocument::from_bytes(source.clone(), publisher_bytes.to_vec())
                    .into_event();
            if corrupt {
                let Event::SourceServed {
                    body: Some(bytes), ..
                } = &mut event
                else {
                    panic!("original publisher bytes");
                };
                bytes[0] ^= 1;
            }
            view.apply(2, stamp, &event);
            view.shared_book_mirror_binding(
                "ibkr",
                &listing,
                &view::terms::utc_from_wall_ns(stamp.wall_ns),
            )
        };
        let encode = |binding: &SharedBookMirrorBinding| {
            let mut tables = SourceTables::default();
            assert_eq!(tables.mirror(binding), 1);
            serde_json::to_vec(&tables.mirror_rows).expect("canonical source identity")
        };
        let baseline = binding(&original, false)
            .expect("actual named source")
            .expect("actual native mirror route");
        let canonical = encode(&baseline);
        let decoded: Value = serde_json::from_slice(&canonical).expect("independent JSON reader");
        let citation = &decoded[0]["rule"]["citations"][0];
        assert!(citation.get("file").is_none());
        assert_eq!(citation["source"], original.provenance[0].doc_key);
        assert_eq!(
            citation["digest"],
            json!(original.provenance[0].sha256.bytes())
        );
        assert_eq!(citation["from"], original.provenance[0].from);
        assert_eq!(citation["through"], original.provenance[0].through);
        for locator in ["", "/relocated/immutable/archive/publisher.pdf"] {
            let mut relocated = original.clone();
            for citation in &mut relocated.provenance {
                citation.file = locator.to_owned();
            }
            let relocated = binding(&relocated, false)
                .expect("archive location is not publisher authority")
                .expect("same native matching law");
            assert_eq!(encode(&relocated), canonical);
        }
        let mut wrong_source = original.clone();
        wrong_source.provenance[0].doc_key = "unrelated-publisher-document".to_owned();
        assert!(binding(&wrong_source, false).is_err());
        let mut wrong_digest = original.clone();
        let mut digest = wrong_digest.provenance[0].sha256.bytes().to_vec();
        digest[0] ^= 1;
        wrong_digest.provenance[0].sha256 =
            exact::schema::Digest::from_bytes(&digest).expect("different full digest");
        assert!(binding(&wrong_digest, false).is_err());
        assert!(binding(&original, true).is_err());
        let mut empty_anchor = original.clone();
        empty_anchor.provenance[0].from.clear();
        assert!(binding(&empty_anchor, false).is_err());
        let mut changed_anchor = baseline;
        changed_anchor.term.provenance[0].from.push_str(" changed");
        assert_ne!(encode(&changed_anchor), canonical);
    }

    #[test]
    fn binding_tables_reconstruct_full_names_observations_and_record_ancestry() {
        use exact::name::Scoped;
        use exact::schema::Side;
        use std::sync::Arc;
        use view::liquidity::{NativeRouteKey, ResourceBinding, RouteBinding};

        let origin = "publisher,with\nseparators".to_owned();
        let listing = Agreement::of(Scoped::of(b"registry,\xff", b"claim,\n\0"));
        let price = rational("7/13").unwrap();
        let observation = BookObservation {
            origin: origin.clone(),
            listing: listing.clone(),
            stream_id: 7,
            epoch: 4,
            cut: 19,
            sequence: Some(83),
        };
        let key = view::SharedResourceKey {
            origin: origin.clone(),
            canonical_listing: listing.clone(),
            canonical_side: Side::Buy,
            canonical_price: price.clone(),
        };
        let native = NativeRouteKey {
            origin: origin.clone(),
            listing: listing.clone(),
            side: Side::Buy,
            price: price.clone(),
        };
        let records: Arc<[Mag]> =
            vec![Mag::from_u64(2), Mag::from_u64(7), Mag::from_u64(19)].into();
        let mut inventory = LiquidityInventory::default();
        inventory.resources.push(ResourceCapacity {
            id: 1,
            source: 9,
            observation: 13,
            capacity: Q::from_u64(3),
        });
        inventory.routes.push(RouteCapacity {
            id: 1,
            resource_id: 1,
            source: 9,
            observation: 13,
            units: Q::one(),
            capacity: Q::from_u64(3),
        });
        inventory.resource_bindings.push(ResourceBinding {
            id: 1,
            key: key.clone(),
            observation: observation.clone(),
            records: Arc::clone(&records),
        });
        inventory.route_bindings = vec![RouteBinding {
            id: 1,
            key: native.clone(),
            resource_key: key,
            authoritative: observation.clone(),
            native_observation: Some(observation.clone()),
            mirror: None,
            records,
        }]
        .into();
        let encoded = liquidity(&inventory);
        let route = decoded_table(
            &encoded["route_bindings"],
            "route_binding_lines_v1",
            &[
                "id",
                "contract",
                "side",
                "price",
                "resource_id",
                "provenance",
            ],
        )
        .unwrap();
        let resource = decoded_table(
            &encoded["resource_bindings"],
            "resource_binding_lines_v1",
            &[
                "id",
                "contract",
                "side",
                "price",
                "book_observation",
                "record_chain",
            ],
        )
        .unwrap();
        assert_eq!(route[0][0], "1");
        assert_eq!(route[0][4], resource[0][0]);
        let contract =
            &encoded["contracts"][usize::try_from(positive_id(route[0][1]).unwrap() - 1).unwrap()];
        let bytes = |value: &Value| match value {
            Value::String(text) => text.as_bytes().to_vec(),
            Value::Array(bytes) => bytes
                .iter()
                .map(|value| u8::try_from(value.as_u64().unwrap()).unwrap())
                .collect::<Vec<_>>(),
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::Object(_) => {
                panic!("native name encoding")
            }
        };
        let decoded_listing = Agreement::of(Scoped::of(
            &bytes(&contract["listing"]["registry"]),
            &bytes(&contract["listing"]["code"]),
        ));
        let side = match route[0][2] {
            "buy" => Side::Buy,
            "sell" => Side::Sell,
            _ => panic!("native side"),
        };
        let decoded_key = NativeRouteKey {
            origin: contract["origin"].as_str().unwrap().to_owned(),
            listing: decoded_listing.clone(),
            side,
            price: rational(route[0][3]).unwrap(),
        };
        assert!(decoded_key == native);
        let book = &encoded["book_observations"]
            [usize::try_from(positive_id(resource[0][4]).unwrap() - 1).unwrap()];
        let decoded_observation = BookObservation {
            origin,
            listing: decoded_listing,
            stream_id: book["stream_id"].as_u64().unwrap(),
            epoch: book["epoch"].as_u64().unwrap(),
            cut: book["cut"].as_u64().unwrap(),
            sequence: book["sequence"].as_u64(),
        };
        assert!(decoded_observation == observation);
        let chain = &encoded["record_chains"]
            [usize::try_from(positive_id(resource[0][5]).unwrap() - 1).unwrap()];
        assert_eq!(chain["records"], json!(["2", "7", "19"]));
        let provenance = &encoded["route_provenance"]
            [usize::try_from(positive_id(route[0][5]).unwrap() - 1).unwrap()];
        assert_eq!(provenance["authoritative_observation"], book["id"]);
        assert_eq!(provenance["native_observation"], book["id"]);
        assert_eq!(provenance["record_chain"], chain["id"]);
        assert!(provenance["mirror_rule"].is_null());
    }

    #[test]
    fn equal_record_chains_have_one_identity_without_losing_a_different_cut() {
        let mut chains = RecordChains::default();
        let first = vec![Mag::from_u64(2), Mag::from_u64(7), Mag::from_u64(19)];
        let same = first.clone();
        let mut later = first.clone();
        later.push(Mag::from_u64(23));
        let original = chains.intern(&first);
        assert_eq!(chains.intern(&same), original);
        assert_eq!(chains.intern(&first), original);
        assert_ne!(chains.intern(&later), original);
        assert_eq!(chains.rows.len(), 2);
        assert_eq!(chains.rows[0]["records"], json!(["2", "7", "19"]));
        assert_eq!(chains.rows[1]["records"], json!(["2", "7", "19", "23"]));
    }
}
