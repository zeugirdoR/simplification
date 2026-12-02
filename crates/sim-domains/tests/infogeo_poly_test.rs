use sim_core::{
    Arena, CategoryGuide, LatexSimLoss, RissanenUniversalLoss, SimConfig, SimEngine, SymAssumptions,
};
use sim_domains::build_algebra_rules;

#[test]
fn test_native_b2_laurent_split_and_mdl_coordinate_invention() {
    let mut arena = Arena::new();
    let pos = SymAssumptions {
        positive: true,
        real: true,
        nonzero: true,
        ..Default::default()
    };
    for s in ["s1", "s2", "ds1", "ds2", "drho"] {
        arena.set_sym_assumptions(s, pos);
    }
    let rules = build_algebra_rules(&mut arena);
    let src = "(-drho^2*s1^2*s2^2 + ds1^2*rho^2*s2^2 - ds1^2*s2^2 - 2*ds1*ds2*rho^2*s1*s2 + 2*ds1*ds2*s1*s2 + ds2^2*rho^2*s1^2 - ds2^2*s1^2)*(1 - rho)^2*(1 + rho)^2 / (s1^2 * s2^2 * (rho^4 - 2*rho^2 + 1)^2)";
    let start = arena.parse_raw(src).unwrap();
    let loss = LatexSimLoss {
        header_cost: 0.5,
        ..Default::default()
    };
    let cfg = SimConfig {
        steps: 2000,
        replicas: 6,
        enable_two_part_mdl: true,
        dict_prefix: "a".to_string(),
        max_dict_defs: 6,
        seed: 42,
        ..Default::default()
    };
    let res = SimEngine::new(cfg, &rules, &loss, &CategoryGuide).simplify(&mut arena, start);
    assert!(
        res.final_two_part_energy <= 35.0,
        "Expected MDL <= 35.0, got {} ({})",
        res.final_two_part_energy,
        arena.to_plain(res.best_node)
    );
    assert!(!res.dictionary.is_empty(), "Expected invented coordinate a1 := -1 + rho^2");
}

#[test]
fn test_native_beta_pair_shared_fisher_determinant_mdl() {
    let mut arena = Arena::new();
    let rules = build_algebra_rules(&mut arena);
    // Unreduced pair(R, det_g^(-3) * num) where denominators are expanded powers of det_g
    let src = "pair(((p1a*p2ab*p2b - p1ab*p2a*p2b + p1b*p2a*p2ab)*(p1a*p1b - p1a*p1ab - p1b*p1ab)^2)/(2*(p1a*p1b - p1a*p1ab - p1b*p1ab)^4), ((p2a^2*p1b^3 - p2b^2*p1a^3)*(p1a*p1b - p1a*p1ab - p1b*p1ab))/(p1a*p1b - p1a*p1ab - p1b*p1ab)^4)";
    let start = arena.parse_raw(src).unwrap();
    let loss = RissanenUniversalLoss::default();
    let cfg = SimConfig {
        steps: 2000,
        replicas: 6,
        enable_two_part_mdl: true,
        dict_prefix: "a".to_string(),
        max_dict_defs: 4,
        seed: 42,
        ..Default::default()
    };
    let res = SimEngine::new(cfg, &rules, &loss, &CategoryGuide).simplify(&mut arena, start);
    assert!(
        !res.dictionary.is_empty(),
        "Expected Two-Part MDL to invent shared Fisher determinant across pair(...)"
    );
}
