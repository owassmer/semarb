//! Measured level coordinates, controlled changes. Maximize gross side
//! value subject to a shared quantity cap; not an executable trade.
use super::{kalshi_book, pmus_book, qu};
use exact::{
    num::Q,
    sparse::{SparseCoefficient, SparseMatrix},
};
use proposer::{
    qmath::q_cmp,
    sparse_portfolio::{
        sensitivity::{Book, Region, Update},
        solve_with_slack_basis,
    },
    BookLevel,
};

fn problem(levels: &[BookLevel], limit: Q) -> (SparseMatrix, Vec<Q>, Vec<Q>) {
    let n = levels.len();
    let mut matrix = SparseMatrix {
        rows: n + 1,
        columns: 2 * n + 1,
        coefficients: vec![],
    };
    let mut push = |row, column| {
        matrix.coefficients.push(SparseCoefficient {
            row,
            column,
            value: Q::one(),
        })
    };
    let mut b = vec![];
    let mut c = vec![Q::zero(); 2 * n + 1];
    for (j, l) in levels.iter().enumerate() {
        push(j, j);
        push(j, n + j);
        b.push(l.qty.clone());
        c[j] = l.price.neg();
    }
    for j in 0..n {
        push(n, j);
    }
    push(n, 2 * n);
    b.push(limit);
    (matrix, b, c)
}

fn greedy(b: &[Q], c: &[Q]) -> Q {
    let (limit, depth) = b.split_last().unwrap();
    let mut left = limit.clone();
    let mut sum = Q::zero();
    let mut ids: Vec<_> = (0..depth.len()).collect();
    ids.sort_by(|&i, &j| q_cmp(&c[i], &c[j]));
    for j in ids {
        let q = left.min(&depth[j]);
        sum = sum.add(&q.mul(&c[j]));
        left = left.sub(&q);
    }
    sum
}

#[test]
fn all_recorded_levels_cross_both_faces_and_rebind_the_full_cut() {
    let mut stats = [0usize; 3];
    for raw in [pmus_book(), kalshi_book()] {
        for levels in [&raw.asks, &raw.bids] {
            let n = levels.len();
            let (a, mut b, mut c) = problem(levels, levels[0].qty.clone());
            let mut book = Book::compile(a.clone(), b.clone(), c.clone(), 0).unwrap();
            for (j, level) in levels.iter().enumerate() {
                let k = u64::try_from(j).unwrap();
                let bounds = [
                    (j, level.qty.mul(&qu(1, 2))),
                    (n, levels[(j + 1) % n].qty.clone()),
                ];
                let costs = [(j, levels[(j + 1) % n].price.neg())];
                let u = Update {
                    from: k,
                    to: k + 1,
                    bounds: &bounds,
                    costs: &costs,
                };
                match book.advance(&u).unwrap() {
                    Region::Inside { .. } => stats[0] += 1,
                    why @ (Region::PrimalExit { .. } | Region::DualExit { .. }) => {
                        stats[if matches!(why, Region::PrimalExit { .. }) {
                            1
                        } else {
                            2
                        }] += 1;
                        book.certify(&a, &b, &c, k).unwrap();
                        book.repair(&u).unwrap();
                    }
                }
                b[j] = bounds[0].1.clone();
                b[n] = bounds[1].1.clone();
                c[j] = costs[0].1.clone();
                let checked = book.certify(&a, &b, &c, k + 1).unwrap();
                assert!(checked.objective == greedy(&b, &c));
                assert!(book.advance(&u).is_err());
            }
            let rev = u64::try_from(n).unwrap();
            let cold = solve_with_slack_basis(&a, &b, &c, n).unwrap();
            assert!(cold.objective == book.certify(&a, &b, &c, rev).unwrap().objective);
            let mut stale = a.clone();
            stale.coefficients[0].value = qu(2, 1);
            assert!(book.certify(&stale, &b, &c, rev).is_err());
            let bad = Update {
                from: rev,
                to: rev + 1,
                bounds: &[(0, Q::one().neg())],
                costs: &[],
            };
            assert!(book.repair(&bad).is_err());
            book.certify(&a, &b, &c, rev).unwrap();
            assert!(book
                .advance(&Update {
                    costs: &[(n, Q::zero())],
                    ..bad
                })
                .is_err());
            assert!(book
                .advance(&Update {
                    bounds: &[(0, Q::zero()), (0, Q::one())],
                    ..bad
                })
                .is_err());
        }
    }
    eprintln!("unchanged basis, primal exits, dual exits: {stats:?}");
    assert_eq!(stats.iter().sum::<usize>(), 324);
    assert!(stats.iter().all(|&n| n > 0));
}

#[test]
#[ignore = "explicit release benchmark of search updates, not custody or wire latency"]
fn parametric_search_latency() {
    use std::time::Instant;
    for levels in [pmus_book().asks, kalshi_book().asks] {
        let (a, mut b, mut c) = problem(&levels, Q::from_u64(100_000_000));
        let mut book = Book::compile(a.clone(), b.clone(), c.clone(), 0).unwrap();
        let mut ns = Vec::with_capacity(10000);
        for k in 0u64..10000 {
            let j = usize::try_from(k).unwrap() % levels.len();
            // Cycle actual recorded price-size pairs, not off-grid deltas.
            let pass = usize::try_from(k).unwrap() / levels.len();
            let level = &levels[(j + pass + 1) % levels.len()];
            b[j] = level.qty.clone();
            c[j] = level.price.neg();
            let u = Update {
                from: k,
                to: k + 1,
                bounds: &[(j, b[j].clone())],
                costs: &[(j, c[j].clone())],
            };
            let start = Instant::now();
            let r = std::hint::black_box(book.advance(&u).unwrap());
            ns.push(start.elapsed().as_nanos());
            assert!(matches!(r, Region::Inside { .. }));
        }
        assert!(book.certify(&a, &b, &c, 10000).unwrap().objective == greedy(&b, &c));
        ns.sort_unstable();
        eprintln!("{} offers, 10000 in-region simultaneous quantity/price changes ns p50={} p99={} p999={} max={}",levels.len(),ns[4999],ns[9899],ns[9989],ns[9999]);
    }
}
