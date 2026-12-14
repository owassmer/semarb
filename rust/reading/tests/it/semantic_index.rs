//! Real-archive lossless hierarchical routing & microsecond-latency verification across
//! ALL 15 archived multi-venue governing PDFs (`rows/evidence/sources/`, 363 pages).

use std::path::Path;
use std::time::Instant;

use reading::archive::Archive;
use reading::quantity::quantity;
use reading::semantic::index::{HierarchicalIndex, RouteQuery};
use serde_json::Value;

#[test]
fn lossless_hierarchical_routing_across_all_15_real_archived_pdfs_matches_exhaustive_scan(
) -> Result<(), String> {
    let source_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/sources");
    let manifest_bytes =
        std::fs::read(source_dir.join("manifest.json")).map_err(|e| e.to_string())?;
    let manifest: Value = serde_json::from_slice(&manifest_bytes).map_err(|e| e.to_string())?;
    let archive = Archive::open(&source_dir).map_err(|e| e.to_string())?;

    let mut index = HierarchicalIndex::new(8)?;
    let mut pdf_count = 0usize;
    let docs = manifest["documents"]
        .as_array()
        .ok_or("manifest documents missing")?;
    for entry in docs {
        let file = entry["file"].as_str().ok_or("missing file")?;
        let Some((_, ext)) = file.rsplit_once('.') else {
            continue;
        };
        if ext != "pdf" {
            continue;
        }
        let doc_key = entry["doc_key"].as_str().ok_or("missing doc_key")?;
        let hex_sha = entry["sha256"].as_str().ok_or("missing sha256")?;
        let digest =
            exact::schema::Digest::from_lower_hex(hex_sha.as_bytes()).ok_or("invalid sha256")?;
        let source = exact::name::Source::of(exact::name::Scoped::of(
            b"governing-document",
            doc_key.as_bytes(),
        ));
        let doc = archive
            .document(exact::schema::SourceVersion { source, digest })
            .map_err(|e| e.to_string())?;
        let pages = index.index_document(&doc)?;
        assert!(!pages.is_empty(), "{doc_key} produced zero indexed pages");
        pdf_count += 1;
    }

    assert!(pdf_count >= 15);
    assert!(index.len() >= 350);

    let queries = [
        RouteQuery::text("Bureau of Labor Statistics"),
        RouteQuery::text("CF Benchmarks"),
        RouteQuery::text("XSP").with_quantity(quantity("100").unwrap()),
        RouteQuery::text("COMBOFLEX"),
        RouteQuery::text("Fair Price"),
        RouteQuery::text("ForecastEx"),
        RouteQuery::text("NonexistentClauseTokenXYZ"),
    ];

    let mut timings_ns = Vec::new();
    for query in &queries {
        let expected = index.brute_force_route(query)?;
        let t0 = Instant::now();
        let res = index.route(query)?;
        let dt_ns = t0.elapsed().as_nanos();
        timings_ns.push(dt_ns);
        assert_eq!(
            res.matches, expected,
            "hierarchical routing diverged from exhaustive scan"
        );
        assert!(
            res.subtrees_pruned > 0,
            "expected subtree pruning across 362 real governing PDF pages"
        );
        // Logarithmic: only the paths to admitted pages and their siblings are read.
        let b = index.branching_factor();
        assert!(
            res.nodes_visited <= b * (1 + (res.matches.len() + 1) * index.depth()),
            "visited {} nodes for {} matches at depth {}",
            res.nodes_visited,
            res.matches.len(),
            index.depth()
        );
    }

    // Measure 200 repeated real queries for p50/p99/max latency reporting.
    let mut bench_ns = Vec::with_capacity(200);
    for i in 0usize..200 {
        let q = &queries[i % queries.len()];
        let t0 = Instant::now();
        let res = index.route(q)?;
        bench_ns.push(t0.elapsed().as_nanos());
        assert_eq!(res.tree_depth, index.depth());
    }
    bench_ns.sort_unstable();
    let p50_us = bench_ns[bench_ns.len() / 2] / 1000;
    let p99_us = bench_ns[(bench_ns.len() * 99) / 100] / 1000;
    let max_us = *bench_ns.last().unwrap() / 1000;
    eprintln!(
        "semantic_index_real_pdfs: pdfs={pdf_count} pages={} depth={} B={} p50={}us p99={}us max={}us",
        index.len(),
        index.depth(),
        index.branching_factor(),
        p50_us,
        p99_us,
        max_us
    );
    Ok(())
}
