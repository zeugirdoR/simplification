//! C-ABI Shared Library (`libsim_ffi.so`) for seamless Python, Jupyter, and SageMath integration.
//! Compatible with *any* Python/SageMath interpreter via `ctypes` without ABI version lock-in!

use sim_core::{
    Arena, CategoryGuide, LatexSimLoss, RissanenUniversalLoss, RuleCategory, RuleSet, SimConfig,
    SimEngine, SymAssumptions,
};
use sim_domains::{build_algebra_rules, build_ant_rules};
use std::ffi::{CStr, CString};
use std::os::raw::c_char;

pub struct FfiSession {
    pub arena: Arena,
    pub rules: RuleSet,
}

#[no_mangle]
pub extern "C" fn sim_session_new(include_ant: bool) -> *mut FfiSession {
    let mut arena = Arena::new();
    let mut rules = build_algebra_rules(&mut arena);
    if include_ant {
        rules.merge(build_ant_rules(&mut arena));
    }
    Box::into_raw(Box::new(FfiSession { arena, rules }))
}

#[no_mangle]
pub unsafe extern "C" fn sim_session_free(ptr: *mut FfiSession) {
    if !ptr.is_null() {
        drop(Box::from_raw(ptr));
    }
}

#[no_mangle]
pub unsafe extern "C" fn sim_string_free(s: *mut c_char) {
    if !s.is_null() {
        drop(CString::from_raw(s));
    }
}

#[no_mangle]
pub unsafe extern "C" fn sim_assume_symbol(
    ptr: *mut FfiSession,
    sym_c: *const c_char,
    lower_bound: f64,
    has_lower: bool,
    upper_bound: f64,
    has_upper: bool,
    positive: bool,
    integer: bool,
) {
    let sess = &mut *ptr;
    let name = CStr::from_ptr(sym_c).to_string_lossy();
    sess.arena.set_sym_assumptions(
        &name,
        SymAssumptions {
            positive,
            real: true,
            integer,
            nonzero: positive || (has_lower && lower_bound > 0.0),
            lower_bound: if has_lower { Some(lower_bound) } else { None },
            upper_bound: if has_upper { Some(upper_bound) } else { None },
        },
    );
}

#[no_mangle]
pub unsafe extern "C" fn sim_add_equiv_rule(
    ptr: *mut FfiSession,
    name_c: *const c_char,
    lhs_c: *const c_char,
    rhs_c: *const c_char,
    weight: f64,
) -> bool {
    let sess = &mut *ptr;
    let name = CStr::from_ptr(name_c).to_string_lossy();
    let lhs = CStr::from_ptr(lhs_c).to_string_lossy();
    let rhs = CStr::from_ptr(rhs_c).to_string_lossy();
    sess.rules
        .add_equiv(
            &mut sess.arena,
            &name,
            RuleCategory::Domain,
            RuleCategory::Domain,
            &lhs,
            &rhs,
            vec![],
            weight,
        )
        .is_ok()
}

#[no_mangle]
pub unsafe extern "C" fn sim_add_directed_rule(
    ptr: *mut FfiSession,
    name_c: *const c_char,
    lhs_c: *const c_char,
    rhs_c: *const c_char,
    weight: f64,
) -> bool {
    let sess = &mut *ptr;
    let name = CStr::from_ptr(name_c).to_string_lossy();
    let lhs = CStr::from_ptr(lhs_c).to_string_lossy();
    let rhs = CStr::from_ptr(rhs_c).to_string_lossy();
    sess.rules
        .add_directed(
            &mut sess.arena,
            &name,
            RuleCategory::Compress,
            &lhs,
            &rhs,
            vec![],
            weight,
        )
        .is_ok()
}

/// Simplify `expr_c` and return a tab-separated result string:
/// `"OK\t<plain>\t<latex>\t<init_energy>\t<final_energy>\t<dict_entries>"`
#[no_mangle]
pub unsafe extern "C" fn sim_simplify_expr(
    ptr: *mut FfiSession,
    expr_c: *const c_char,
    steps: usize,
    replicas: usize,
    sqrt_multiplier: f64,
    two_part_mdl: bool,
    universal_mdl: bool,
    seed: u64,
) -> *mut c_char {
    let sess = &mut *ptr;
    let expr_str = CStr::from_ptr(expr_c).to_string_lossy();
    let parsed = match sess.arena.parse_raw(&expr_str) {
        Ok(id) => id,
        Err(e) => {
            return CString::new(format!("ERR\t{}", e)).unwrap().into_raw();
        }
    };

    let cfg = SimConfig {
        replicas: replicas.max(1),
        steps,
        enable_two_part_mdl: two_part_mdl,
        dict_prefix: "a".to_string(),
        max_dict_defs: 6,
        seed,
        ..Default::default()
    };
    let guide = CategoryGuide;

    let res = if universal_mdl {
        let loss = RissanenUniversalLoss::default();
        SimEngine::new(cfg, &sess.rules, &loss, &guide).simplify(&mut sess.arena, parsed)
    } else {
        let loss = LatexSimLoss {
            sqrt_multiplier,
            header_cost: 0.5,
            ..Default::default()
        };
        SimEngine::new(cfg, &sess.rules, &loss, &guide).simplify(&mut sess.arena, parsed)
    };

    let plain = sess.arena.to_plain(res.best_node);
    let latex = sess.arena.to_latex(res.best_node);
    let dict_str: Vec<String> = res
        .dictionary
        .iter()
        .map(|&(sym, def)| {
            format!(
                "{}:={}",
                sess.arena.sym_name(sym),
                sess.arena.to_plain(def)
            )
        })
        .collect();

    let payload = format!(
        "OK\t{}\t{}\t{:.4}\t{:.4}\t{}",
        plain,
        latex,
        res.initial_energy,
        res.final_two_part_energy,
        dict_str.join("; ")
    );
    CString::new(payload).unwrap().into_raw()
}
