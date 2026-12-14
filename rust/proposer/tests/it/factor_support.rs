use exact::num::Q;
use proposer::replication::{
    optimize_separator_messages, support::Support, FactorClique, FactorGraph, SeparatorMessage,
};

#[test]
fn coupled_support_prices_without_cartesian_materialization() {
    // 2^128 potential assignments. Neighbor constraints leave two. Half
    // the factors prefer zero and the other half prefer one.
    let mut cliques = Vec::new();
    let mut costs = Vec::new();
    let mut msgs = Vec::new();
    for i in 0..127 {
        cliques.push(FactorClique {
            vars: vec![i, i + 1],
            allowed_tuples: vec![vec![0, 0], vec![1, 1]],
        });
        costs.push(if i % 2 == 0 {
            vec![Q::one(), Q::zero()]
        } else {
            vec![Q::zero(), Q::one()]
        });
        if i % 2 == 1 {
            msgs.push(SeparatorMessage {
                from_clique: i - 1,
                to_clique: i,
                sep_vars: vec![i],
                values: [(vec![0], Q::one())].into(),
            });
        }
    }
    let graph = FactorGraph::build(vec![2; 128], cliques).unwrap();
    let support = Support::compile(&graph, &msgs, &[1; 128]).unwrap();
    let bound = support.price(&costs).unwrap();
    assert!(bound.dual_objective == Q::from_u64(63) && bound.gap.is_zero());
    costs[0][1] = Q::one();
    assert!(support.price(&costs).unwrap().primal_objective == Q::from_u64(64));
    costs[0].pop();
    assert!(support.price(&costs).is_err());
    let mut forged = [1; 128];
    forged[10] = 0;
    assert!(Support::compile(&graph, &msgs, &forged).is_err());
    msgs[0].sep_vars[0] = 0;
    assert!(Support::compile(&graph, &msgs, &[1; 128]).is_err());
}

#[test]
fn frustrated_cycle_leaves_a_gap_and_does_not_manufacture_a_world() {
    let graph = FactorGraph::build(
        vec![2; 3],
        (0..3)
            .map(|i| FactorClique {
                vars: vec![i, (i + 1) % 3],
                allowed_tuples: vec![vec![0, 0], vec![0, 1], vec![1, 0], vec![1, 1]],
            })
            .collect(),
    )
    .unwrap();
    let costs = vec![vec![Q::one(), Q::zero(), Q::zero(), Q::one()]; 3];
    let (messages, price) = optimize_separator_messages(&graph, &costs, 3)
        .unwrap()
        .unwrap();
    let support = Support::compile(&graph, &messages, &[0, 1, 0]).unwrap();
    let bound = support.price(&costs).unwrap();
    assert!(price.is_zero() && bound.dual_objective == price && bound.gap == Q::one());
    let mut invalid = graph.clone();
    invalid.cliques[0].vars[0] = 1;
    assert!(Support::compile(&invalid, &messages, &[0, 1, 0]).is_err());
}
