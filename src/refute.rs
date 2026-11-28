//! Glushkov's Other Half: Finite Counterexample & Refutation Engine
//! («вместе с построением опровергающих примеров», Кибернетика №2, 1970).
//!
//! Runs in Rust prior to Lean elaboration on `FormsStructure` metric-space
//! candidates and set-algebra equations, searching finite domains (`ℝ` grid,
//! `ℝ²`, and subsets of `Fin 3`) to exhibit a concrete refuting example in
//! Russian and as a Lean 4 refutation witness. (It does not inspect Lean goals;
//! Lean-side counterexample search lives in `lean/Ochevidnost/`.)

use std::collections::HashMap;

use crate::lexer::{BinOp, MathExpr, MathFormula, RelOp};

#[derive(Clone, Debug, PartialEq)]
pub struct Refutation {
    pub axiom_name_ru: String,
    pub witness_bindings: Vec<(String, String)>,
    pub explanation_ru: String,
    pub lean_counterexample_comment: String,
}

/// Evaluate a scalar real-valued `MathExpr` under variable map `env`.
pub fn eval_real_expr(e: &MathExpr, env: &HashMap<String, f64>) -> Option<f64> {
    match e {
        MathExpr::Ident(v) => env.get(v).copied(),
        MathExpr::Number(n) => Some(*n as f64),
        MathExpr::Neg(inner) => Some(-eval_real_expr(inner, env)?),
        MathExpr::Abs(inner) => Some(eval_real_expr(inner, env)?.abs()),
        MathExpr::Sqrt(inner) => {
            let v = eval_real_expr(inner, env)?;
            if v < -1e-12 {
                return None; // Ontological domain violation!
            }
            Some(v.max(0.0).sqrt())
        }
        MathExpr::Bin(op, a, b) => {
            let va = eval_real_expr(a, env)?;
            let vb = eval_real_expr(b, env)?;
            match op {
                BinOp::Add => Some(va + vb),
                BinOp::Sub => Some(va - vb),
                BinOp::Mul => Some(va * vb),
                BinOp::Div => {
                    if vb.abs() < 1e-12 {
                        None
                    } else {
                        Some(va / vb)
                    }
                }
                BinOp::Pow => Some(va.powf(vb)),
                _ => None,
            }
        }
        MathExpr::Cases(branches) => {
            for (val_e, cond_opt) in branches {
                match cond_opt {
                    None => return eval_real_expr(val_e, env),
                    Some(cond) => {
                        if eval_real_formula(cond, env)? {
                            return eval_real_expr(val_e, env);
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}

pub fn eval_real_formula(f: &MathFormula, env: &HashMap<String, f64>) -> Option<bool> {
    match f {
        MathFormula::Rel(op, a, b) => {
            let va = eval_real_expr(a, env)?;
            let vb = eval_real_expr(b, env)?;
            let eps = 1e-9;
            Some(match op {
                RelOp::Eq => (va - vb).abs() <= eps,
                RelOp::Ne => (va - vb).abs() > eps,
                RelOp::Lt => va < vb - eps,
                RelOp::Le => va <= vb + eps,
                RelOp::Gt => va > vb + eps,
                RelOp::Ge => va >= vb - eps,
                _ => return None,
            })
        }
        MathFormula::Not(inner) => Some(!eval_real_formula(inner, env)?),
        MathFormula::And(a, b) => Some(eval_real_formula(a, env)? && eval_real_formula(b, env)?),
        MathFormula::Or(a, b) => Some(eval_real_formula(a, env)? || eval_real_formula(b, env)?),
        MathFormula::Imp(a, b) => Some(!eval_real_formula(a, env)? || eval_real_formula(b, env)?),
        MathFormula::Iff(a, b) => Some(eval_real_formula(a, env)? == eval_real_formula(b, env)?),
        MathFormula::Chain(links) => {
            for (op, a, b) in links {
                if !eval_real_formula(&MathFormula::Rel(*op, a.clone(), b.clone()), env)? {
                    return Some(false);
                }
            }
            Some(true)
        }
    }
}

/// Test whether a proposed binary distance expression `rho_body(x_var, y_var)`
/// satisfies all four Kolmogorov-Fomin metric space conditions (`[S7]` + `[A1]–[A3]`)
/// over scalar grid `{-2, -1, 0, 1, 2}` when evaluable on `ℝ`.
pub fn refute_metric_candidate(
    x_var: &str,
    y_var: &str,
    rho_body: &MathExpr,
) -> Option<Refutation> {
    let grid = [0.0, 1.0, 2.0, -1.0, -2.0];
    let eval_pair = |vx: f64, vy: f64| -> Option<f64> {
        let mut env = HashMap::new();
        env.insert(x_var.to_string(), vx);
        env.insert(y_var.to_string(), vy);
        eval_real_expr(rho_body, &env)
    };
    // Skip vector/indexed sums that cannot be evaluated as plain scalar `ℝ` expressions:
    if eval_pair(0.0, 0.0).is_none() && matches!(rho_body, MathExpr::Sqrt(_) | MathExpr::Sum { .. }) {
        // Still check ontological domain violation if `Sqrt` went negative at `(0, 1)`!
        let mut env = HashMap::new();
        env.insert(x_var.to_string(), 0.0);
        env.insert(y_var.to_string(), 1.0);
        if let MathExpr::Sqrt(inner) = rho_body {
            if let Some(rad) = eval_real_expr(inner, &env) {
                if rad < -1e-9 {
                    return Some(Refutation {
                        axiom_name_ru: "онтологическая определенность квадратного корня".to_string(),
                        witness_bindings: vec![(x_var.into(), "0".into()), (y_var.into(), "1".into())],
                        explanation_ru: format!(
                            "подкоренное выражение принимает отрицательное значение {rad} при {x_var} = 0, {y_var} = 1"
                        ),
                        lean_counterexample_comment: format!(
                            "-- Опровергающий пример (онтологическая ошибка): при {x_var} = 0, {y_var} = 1 подкоренное выражение = {rad} < 0"
                        ),
                    });
                }
            }
        }
        return None;
    }
    eval_pair(0.0, 0.0)?;

    let eps = 1e-9;
    // 1. Check nonnegativity (`неотрицательной функции`)
    for &vx in &grid {
        for &vy in &grid {
            if let Some(d) = eval_pair(vx, vy) {
                if d < -eps {
                    return Some(Refutation {
                        axiom_name_ru: "неотрицательность расстояния".to_string(),
                        witness_bindings: vec![
                            (x_var.into(), format!("{vx}")),
                            (y_var.into(), format!("{vy}")),
                        ],
                        explanation_ru: format!(
                            "Опровергающий пример для неотрицательности: при {x_var} = {vx}, {y_var} = {vy} имеем ρ({x_var}, {y_var}) = {d} < 0."
                        ),
                        lean_counterexample_comment: format!(
                            "-- Опровергающий пример: при {x_var} = {vx}, {y_var} = {vy}, ρ = {d} < 0"
                        ),
                    });
                }
            }
        }
    }

    // 2. Check Axiom 1 (`ρ(x, y) = 0 ↔ x = y`)
    for &vx in &grid {
        for &vy in &grid {
            if let Some(d) = eval_pair(vx, vy) {
                if (vx - vy).abs() <= eps && d.abs() > eps {
                    return Some(Refutation {
                        axiom_name_ru: "аксиома тождества 1) (ρ(x, x) = 0)".to_string(),
                        witness_bindings: vec![
                            (x_var.into(), format!("{vx}")),
                            (y_var.into(), format!("{vy}")),
                        ],
                        explanation_ru: format!(
                            "Опровергающий пример для аксиомы 1): при {x_var} = {y_var} = {vx} имеем ρ({x_var}, {y_var}) = {d} ≠ 0."
                        ),
                        lean_counterexample_comment: format!(
                            "-- Опровергающий пример для аксиомы 1): ρ({vx}, {vy}) = {d} ≠ 0"
                        ),
                    });
                }
                if (vx - vy).abs() > eps && d.abs() <= eps {
                    return Some(Refutation {
                        axiom_name_ru: "аксиома тождества 1) (ρ(x, y) = 0 → x = y)".to_string(),
                        witness_bindings: vec![
                            (x_var.into(), format!("{vx}")),
                            (y_var.into(), format!("{vy}")),
                        ],
                        explanation_ru: format!(
                            "Опровергающий пример для аксиомы 1): при {x_var} = {vx} ≠ {vy} = {y_var} имеем ρ({x_var}, {y_var}) = 0."
                        ),
                        lean_counterexample_comment: format!(
                            "-- Опровергающий пример для аксиомы 1): {vx} ≠ {vy}, но ρ({vx}, {vy}) = 0"
                        ),
                    });
                }
            }
        }
    }

    // 3. Check Axiom 2 (`аксиома симметрии`: `ρ(x, y) = ρ(y, x)`)
    for &vx in &grid {
        for &vy in &grid {
            if let (Some(d1), Some(d2)) = (eval_pair(vx, vy), eval_pair(vy, vx)) {
                if (d1 - d2).abs() > eps {
                    return Some(Refutation {
                        axiom_name_ru: "аксиома симметрии 2)".to_string(),
                        witness_bindings: vec![
                            (x_var.into(), format!("{vx}")),
                            (y_var.into(), format!("{vy}")),
                        ],
                        explanation_ru: format!(
                            "Опровергающий пример для аксиомы симметрии: при {x_var} = {vx}, {y_var} = {vy} имеем ρ({x_var}, {y_var}) = {d1} ≠ {d2} = ρ({y_var}, {x_var})."
                        ),
                        lean_counterexample_comment: format!(
                            "-- Опровергающий пример для аксиомы симметрии: ρ({vx}, {vy}) = {d1} ≠ {d2} = ρ({vy}, {vx})"
                        ),
                    });
                }
            }
        }
    }

    // 4. Check Axiom 3 (`аксиома треугольника`: `ρ(x, z) ≤ ρ(x, y) + ρ(y, z)`)
    for &vx in &grid {
        for &vy in &grid {
            for &vz in &grid {
                if let (Some(dxz), Some(dxy), Some(dyz)) =
                    (eval_pair(vx, vz), eval_pair(vx, vy), eval_pair(vy, vz))
                {
                    if dxz > dxy + dyz + eps {
                        return Some(Refutation {
                            axiom_name_ru: "аксиома треугольника 3)".to_string(),
                            witness_bindings: vec![
                                ("x".into(), format!("{vx}")),
                                ("y".into(), format!("{vy}")),
                                ("z".into(), format!("{vz}")),
                            ],
                            explanation_ru: format!(
                                "Опровергающий пример для аксиомы треугольника: при x = {vx}, y = {vy}, z = {vz} имеем ρ(x, z) = {dxz} > {} = ρ(x, y) + ρ(y, z).",
                                dxy + dyz
                            ),
                            lean_counterexample_comment: format!(
                                "-- Опровергающий пример для аксиомы треугольника: x = {vx}, y = {vy}, z = {vz} => ρ(x,z) = {dxz} > {}",
                                dxy + dyz
                            ),
                        });
                    }
                }
            }
        }
    }

    None
}

/// Evaluate set-algebra expressions over a 3-element universe `{0, 1, 2}`
/// represented as 3-bit masks `0..8`.
fn eval_set_expr(e: &MathExpr, env: &HashMap<String, u8>) -> Option<u8> {
    match e {
        MathExpr::EmptySet => Some(0),
        MathExpr::Ident(v) => env.get(v).copied(),
        MathExpr::Bin(op, a, b) => {
            let sa = eval_set_expr(a, env)?;
            let sb = eval_set_expr(b, env)?;
            match op {
                BinOp::Union => Some(sa | sb),
                BinOp::Inter => Some(sa & sb),
                BinOp::Diff => Some(sa & !sb),
                BinOp::SymDiff => Some(sa ^ sb),
                _ => None,
            }
        }
        _ => None,
    }
}

fn format_bit_set(mask: u8) -> String {
    if mask == 0 {
        return "∅".to_string();
    }
    let mut els = Vec::new();
    for bit in 0..3 {
        if (mask & (1 << bit)) != 0 {
            els.push(bit.to_string());
        }
    }
    format!("{{{}}}", els.join(", "))
}

/// Search all $8^k$ subset valuations over `{0, 1, 2}` to refute a false
/// set-algebra equality or inclusion!
pub fn refute_set_formula(f: &MathFormula) -> Option<Refutation> {
    let (op, lhs, rhs) = match f {
        MathFormula::Rel(op @ (RelOp::Eq | RelOp::Subset | RelOp::ProperSubset), a, b) => {
            (*op, a, b)
        }
        _ => return None,
    };
    let mut vars = Vec::new();
    lhs.collect_vars(&mut vars);
    rhs.collect_vars(&mut vars);
    if vars.is_empty() || vars.len() > 4 {
        return None;
    }

    let total = 1usize << (3 * vars.len());
    for combo in 0..total {
        let mut env = HashMap::new();
        for (idx, v) in vars.iter().enumerate() {
            let mask = ((combo >> (3 * idx)) & 0b111) as u8;
            env.insert(v.clone(), mask);
        }
        let lval = eval_set_expr(lhs, &env)?;
        let rval = eval_set_expr(rhs, &env)?;
        let holds = match op {
            RelOp::Eq => lval == rval,
            RelOp::Subset => (lval & !rval) == 0,
            RelOp::ProperSubset => (lval & !rval) == 0 && lval != rval,
            _ => unreachable!(),
        };
        if !holds {
            let bindings: Vec<(String, String)> = vars
                .iter()
                .map(|v| (v.clone(), format_bit_set(env[v])))
                .collect();
            let b_str: Vec<String> = bindings.iter().map(|(k, v)| format!("{k} = {v}")).collect();
            return Some(Refutation {
                axiom_name_ru: "теоретико-множественное соотношение".to_string(),
                witness_bindings: bindings,
                explanation_ru: format!(
                    "Опровергающий пример (в универсуме {{0, 1, 2}}): при {} левая часть равна {}, а правая часть равна {}.",
                    b_str.join(", "),
                    format_bit_set(lval),
                    format_bit_set(rval)
                ),
                lean_counterexample_comment: format!(
                    "-- Опровергающий пример: {} => LHS = {}, RHS = {}",
                    b_str.join(", "),
                    format_bit_set(lval),
                    format_bit_set(rval)
                ),
            });
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::{parse_math_span, MathNode};

    #[test]
    fn refutes_squared_distance_and_accepts_true_metrics() {
        // False metric `(x - y)^2`: violates triangle inequality at x=0, y=1, z=2!
        let MathNode::Expr(sq_dist) = parse_math_span("(x - y)^2").unwrap() else {
            panic!();
        };
        let r = refute_metric_candidate("x", "y", &sq_dist).expect("must refute (x-y)^2");
        assert!(r.axiom_name_ru.contains("треугольника"));
        assert!(r.explanation_ru.contains("4"));

        // True metric `|x - y|`: no refutation!
        let MathNode::Expr(abs_dist) = parse_math_span("|x - y|").unwrap() else {
            panic!();
        };
        assert_eq!(refute_metric_candidate("x", "y", &abs_dist), None);

        // True discrete metric: no refutation!
        let MathNode::Expr(disc_dist) =
            parse_math_span("\\cases{ 0, если x = y ; 1, если x \\neq y }").unwrap()
        else {
            panic!();
        };
        assert_eq!(refute_metric_candidate("x", "y", &disc_dist), None);
    }

    #[test]
    fn refutes_false_set_identity_and_accepts_distributivity() {
        let MathNode::Formula(bad) = parse_math_span("(A \\cup B) \\setminus C = A \\cup (B \\setminus C)").unwrap() else {
            panic!();
        };
        let r = refute_set_formula(&bad).expect("must refute false set identity");
        assert!(r.explanation_ru.contains("Опровергающий пример"));

        let MathNode::Formula(good) =
            parse_math_span("(A \\cup B) \\cap C = (A \\cap C) \\cup (B \\cap C)").unwrap()
        else {
            panic!();
        };
        assert_eq!(refute_set_formula(&good), None);
    }
}
