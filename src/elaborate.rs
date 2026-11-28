//! Type-Directed Controlled-Russian-to-Lean-4 Elaborator (`src/elaborate.rs`).
//!
//! Elaborates parsed `.och` ASTs (`Document`) together with the dynamic
//! Russian lexicon (`DynamicEnv`) into self-contained, Mathlib-compatible
//! Lean 4 modules with `set_option autoImplicit false`, escaping Cyrillic
//! declaration names in Lean 4 guillemets (`«...»`), deriving set-comprehension
//! predicates directly from Russian participial/appositive syntax, emitting
//! ontological guards (`FM4`), and running Glushkov's counterexample refuter.

use std::collections::HashMap;

use crate::ast::*;
use crate::lexer::{BinOp, MathExpr, MathFormula, MathNode, RelOp};
use crate::lexicon::DynamicEnv;
use crate::morph::{synthesize_adj_paradigm, Agr, CaseMask, NumMask};
use crate::refute::{refute_metric_candidate, refute_set_formula, Refutation};

#[derive(Clone, Debug)]
pub struct ElaborationOutput {
    pub lean_source: String,
    pub refutations: Vec<(usize, Refutation)>,
}

pub struct Elaborator<'a> {
    env: &'a DynamicEnv,
    set_universe_mode: bool,
    has_metric_bundle: bool,
    relations: HashMap<String, String>,
    subset_notation: Option<String>,
    prop_counter: usize,
    refutations: Vec<(usize, Refutation)>,
}

impl<'a> Elaborator<'a> {
    pub fn new(env: &'a DynamicEnv) -> Self {
        Self {
            env,
            set_universe_mode: false,
            has_metric_bundle: false,
            relations: HashMap::new(),
            subset_notation: None,
            prop_counter: 0,
            refutations: Vec::new(),
        }
    }

    /// Quote a Lean 4 identifier in French guillemets `«...»` whenever it contains
    /// Cyrillic characters (`U+0400..=U+04FF`).
    fn q(ident: &str) -> String {
        if ident.is_ascii() {
            ident.to_string()
        } else {
            format!("«{ident}»")
        }
    }

    pub fn elaborate_document(
        &mut self,
        doc: &Document,
        module_doc: &str,
    ) -> Result<ElaborationOutput, String> {
        *self = Self::new(self.env);
        let mut out = String::new();
        out.push_str("import Mathlib\n");
        out.push_str("import Ochevidnost.Tactic\n\n");
        out.push_str("set_option autoImplicit false\n\n");
        out.push_str(&format!("/-! {module_doc} -/\n"));
        out.push_str("noncomputable section\n");
        out.push_str("open Classical Set Finset BigOperators\n\n");

        for item in &doc.items {
            self.elaborate_top_item(item, &mut out)?;
        }

        out.push_str("end\n");
        Ok(ElaborationOutput {
            lean_source: out,
            refutations: self.refutations.clone(),
        })
    }

    fn fresh_name(&mut self, prefix: &str, label: &Option<String>) -> String {
        if let Some(l) = label {
            let sanitized: String = l
                .chars()
                .map(|c| if c.is_alphanumeric() || c == '_' { c } else { '_' })
                .collect();
            format!("{prefix}_{sanitized}")
        } else {
            self.prop_counter += 1;
            format!("{prefix}_{}", self.prop_counter)
        }
    }

    fn elaborate_top_item(&mut self, item: &TopItem, out: &mut String) -> Result<(), String> {
        match item {
            TopItem::Prose { text, .. } => {
                out.push_str(&format!("/-!\n{}\n-/\n\n", text.replace("-/", "- /")));
            }
            TopItem::PreTypeConvention {
                target_np,
                vars,
                tuple_eq,
                ..
            } => {
                if target_np.head_lemma == "множество" && tuple_eq.is_none() {
                    self.set_universe_mode = true;
                    out.push_str(&format!(
                        "-- Соглашение о предтипизации: {} обозначаются буквами {}\n",
                        target_np.concept_key(),
                        vars.join(", ")
                    ));
                    out.push_str("universe u\n\n");
                } else if let Some(eq) = tuple_eq {
                    out.push_str(&format!(
                        "-- Обозначение метрического пространства одной буквой: {}\n\n",
                        Self::render_formula_comment(eq)
                    ));
                }
            }
            TopItem::SymAlias {
                description,
                symbol,
                ..
            } => {
                out.push_str(&format!(
                    "-- Символическое обозначение ({description}): {symbol:?}\n\n"
                ));
            }
            TopItem::BundleDef {
                definiendum_instr,
                pair_vars,
                carrier,
                operation,
                axioms,
                ..
            } => {
                self.elaborate_bundle_def(
                    definiendum_instr,
                    pair_vars,
                    carrier,
                    operation,
                    axioms,
                    out,
                )?;
            }
            TopItem::CoercionConvention {
                bundle_np,
                carrier_np,
                ..
            } => {
                out.push_str(&format!(
                    "/-- Коэрсия носителя (`{}` -> `{}`): обозначаем метрическое пространство тем же символом, что и запас точек `X`. -/\n",
                    bundle_np.concept_key(),
                    carrier_np.concept_key()
                ));
                if self.has_metric_bundle {
                    out.push_str(
                        "instance KolmogorovMetricSpace.instCoeSort.{u} : CoeSort KolmogorovMetricSpace.{u} (Type u) := ⟨KolmogorovMetricSpace.X⟩\n\n",
                    );
                    out.push_str(
                        "/-- Метрика в смысле Колмогорова–Фомина на фиксированном носителе `X` и точная двусторонняя эквивалентность (`≃`) со структурой `MetricSpace X` в Mathlib. -/\n",
                    );
                    out.push_str("structure KolmogorovMetricOn.{u} (X : Type u) where\n");
                    out.push_str("  ρ : X → X → ℝ\n");
                    out.push_str("  dist_nonneg : ∀ (x y : X), 0 ≤ ρ x y\n");
                    out.push_str("  eq_of_dist_eq_zero_iff : ∀ (x y : X), ρ x y = 0 ↔ x = y\n");
                    out.push_str("  «аксиома_симметрии» : ∀ (x y : X), ρ x y = ρ y x\n");
                    out.push_str(
                        "  «аксиома_треугольника» : ∀ (x y z : X), ρ x z ≤ ρ x y + ρ y z\n\n",
                    );
                    out.push_str(
                        "def KolmogorovMetricOn.equivMathlib.{u} (X : Type u) : KolmogorovMetricOn.{u} X ≃ MetricSpace X where\n",
                    );
                    out.push_str("  toFun M := {\n");
                    out.push_str("    dist := M.ρ\n");
                    out.push_str("    dist_self := fun x => (M.eq_of_dist_eq_zero_iff x x).mpr rfl\n");
                    out.push_str("    dist_comm := M.«аксиома_симметрии»\n");
                    out.push_str("    dist_triangle := M.«аксиома_треугольника»\n");
                    out.push_str(
                        "    eq_of_dist_eq_zero := fun {x y} h => (M.eq_of_dist_eq_zero_iff x y).mp h\n",
                    );
                    out.push_str("  }\n");
                    out.push_str("  invFun MS := by\n");
                    out.push_str("    letI : MetricSpace X := MS\n");
                    out.push_str("    exact {\n");
                    out.push_str("      ρ := dist\n");
                    out.push_str("      dist_nonneg := fun _ _ => _root_.dist_nonneg\n");
                    out.push_str("      eq_of_dist_eq_zero_iff := fun x y => _root_.dist_eq_zero\n");
                    out.push_str("      «аксиома_симметрии» := _root_.dist_comm\n");
                    out.push_str("      «аксиома_треугольника» := _root_.dist_triangle\n");
                    out.push_str("    }\n");
                    out.push_str("  left_inv M := by cases M; rfl\n");
                    out.push_str("  right_inv MS := MetricSpace.ext rfl\n\n");

                    out.push_str(
                        "abbrev KolmogorovMetricSpace.toMathlibMetricSpace.{u} (R : KolmogorovMetricSpace.{u}) : MetricSpace R.X :=\n",
                    );
                    out.push_str("  (KolmogorovMetricOn.equivMathlib R.X).toFun {\n");
                    out.push_str("    ρ := R.ρ\n");
                    out.push_str("    dist_nonneg := R.dist_nonneg\n");
                    out.push_str("    eq_of_dist_eq_zero_iff := R.eq_of_dist_eq_zero_iff\n");
                    out.push_str("    «аксиома_симметрии» := R.«аксиома_симметрии»\n");
                    out.push_str("    «аксиома_треугольника» := R.«аксиома_треугольника»\n");
                    out.push_str("  }\n\n");

                    out.push_str(
                        "def KolmogorovMetricSpace.ofMathlibMetricSpace.{u} (X : Type u) [MS : MetricSpace X] : KolmogorovMetricSpace.{u} :=\n",
                    );
                    out.push_str("  let M := (KolmogorovMetricOn.equivMathlib X).invFun MS\n");
                    out.push_str("  { X := X, ρ := M.ρ, dist_nonneg := M.dist_nonneg,\n");
                    out.push_str("    eq_of_dist_eq_zero_iff := M.eq_of_dist_eq_zero_iff,\n");
                    out.push_str("    «аксиома_симметрии» := M.«аксиома_симметрии»,\n");
                    out.push_str("    «аксиома_треугольника» := M.«аксиома_треугольника» }\n\n");
                }
            }
            TopItem::NotionDef {
                condition,
                definiendum_instr,
                target_var,
                definiens,
                sym_formula,
                line,
                ..
            } => {
                self.elaborate_notion_def(
                    condition.as_ref(),
                    definiendum_instr,
                    target_var.as_deref(),
                    definiens.as_ref(),
                    sym_formula.as_ref(),
                    *line,
                    out,
                )?;
            }
            TopItem::AdjPropertyDef {
                subject_nom,
                restrictions,
                adj_instr_lemma,
                when_cond,
                ..
            } => {
                self.elaborate_adj_property_def(subject_nom, restrictions, adj_instr_lemma, when_cond.as_ref(), out)?;
            }
            TopItem::Proposition {
                kind,
                label,
                assumptions,
                goal,
                proof,
                line,
            } => {
                self.elaborate_proposition(
                    *kind,
                    label,
                    assumptions,
                    goal,
                    proof.as_deref(),
                    *line,
                    out,
                )?;
            }
        }
        Ok(())
    }

    fn elaborate_bundle_def(
        &mut self,
        definiendum_instr: &NounPhrase,
        pair_vars: &(String, String),
        carrier: &CarrierField,
        operation: &OperationField,
        axioms: &[AxiomClause],
        out: &mut String,
    ) -> Result<(), String> {
        self.has_metric_bundle = true;
        let c_var = &carrier.var_name;
        let op_var = &pair_vars.1;
        out.push_str(&format!(
            "/-- Определение (`{}`): пара `({}, {})`, состоящая из носителя `{}` и функции `{}`. -/\n",
            definiendum_instr.concept_key(),
            pair_vars.0,
            pair_vars.1,
            c_var,
            operation.fn_name
        ));
        out.push_str("structure KolmogorovMetricSpace.{u} where\n");
        out.push_str(&format!("  {c_var} : Type u\n"));

        let codomain = if operation
            .adjectives
            .iter()
            .any(|a| a == "действительный" || a == "вещественный")
        {
            "ℝ"
        } else {
            "ℝ"
        };
        let mut arrow = String::new();
        for _ in &operation.arg_vars {
            arrow.push_str(&format!("{c_var} → "));
        }
        arrow.push_str(codomain);
        out.push_str(&format!("  {op_var} : {arrow}\n"));

        if operation.adjectives.iter().any(|a| a == "неотрицательный") {
            let vs = operation.arg_vars.join(" ");
            out.push_str(&format!(
                "  dist_nonneg : ∀ ({vs} : {c_var}), 0 ≤ {op_var} {vs}\n"
            ));
        }

        for ax in axioms {
            let mut raw_vars = Vec::new();
            ax.formula.collect_vars(&mut raw_vars);
            raw_vars.retain(|v| v != c_var && v != op_var && v != &operation.fn_name);

            let mut fvars = Vec::new();
            for dv in &operation.domain_vars {
                if raw_vars.contains(dv) && !fvars.contains(dv) {
                    fvars.push(dv.clone());
                }
            }
            for rv in raw_vars {
                if !fvars.contains(&rv) {
                    fvars.push(rv);
                }
            }

            let field_name = match ax.index {
                1 => "eq_of_dist_eq_zero_iff".to_string(),
                2 => "«аксиома_симметрии»".to_string(),
                3 => "«аксиома_треугольника»".to_string(),
                k => format!("«аксиома_{k}»"),
            };
            let lean_prop =
                self.render_formula_lean(&ax.formula, Some((&operation.fn_name, op_var)));
            let binders = if fvars.is_empty() {
                String::new()
            } else {
                format!("∀ ({} : {c_var}), ", fvars.join(" "))
            };
            out.push_str(&format!("  {field_name} : {binders}{lean_prop}\n"));
        }
        out.push('\n');

        if axioms.len() == 3 {
            out.push_str(
                "/-- Замечание о полноте аксиом 1)–3): неотрицательность расстояния вытекает из аксиом тождества, симметрии и треугольника. -/\n",
            );
            out.push_str(
                "theorem dist_nonneg_of_axioms_1_2_3.{u} {X : Type u} (ρ : X → X → ℝ)\n",
            );
            out.push_str("    (h1 : ∀ x y : X, ρ x y = 0 ↔ x = y)\n");
            out.push_str("    (h2 : ∀ x y : X, ρ x y = ρ y x)\n");
            out.push_str("    (h3 : ∀ x y z : X, ρ x z ≤ ρ x y + ρ y z)\n");
            out.push_str("    (x y : X) : 0 ≤ ρ x y := by\n");
            out.push_str("  have hxx : ρ x x = 0 := (h1 x x).mpr rfl\n");
            out.push_str("  have htri : ρ x x ≤ ρ x y + ρ y x := h3 x y x\n");
            out.push_str("  have hsym : ρ y x = ρ x y := h2 y x\n");
            out.push_str("  ochevidno\n\n");
        }
        Ok(())
    }

    fn compile_set_definiens(&self, definiens: &NounPhrase) -> Option<(SetDefKind, String)> {
        if let Some(MathNode::Formula(MathFormula::Rel(RelOp::Eq, _lhs, rhs))) = &definiens.sym {
            return Some((SetDefKind::BinaryOp, Self::render_set_expr_lean(rhs)));
        }

        let mut from_set: Option<String> = None;
        for pp in &definiens.pp_complements {
            if pp.prep == "из" {
                if let Some(MathNode::Expr(MathExpr::Ident(s))) = &pp.np.sym {
                    from_set = Some(s.clone());
                }
            }
        }
        for gc in &definiens.gen_complements {
            for pp in &gc.pp_complements {
                if pp.prep == "из" {
                    if let Some(MathNode::Expr(MathExpr::Ident(s))) = &pp.np.sym {
                        from_set = Some(s.clone());
                    }
                }
            }
        }
        let mut all_ptcps: Vec<&ParticipleClause> = definiens.participles.iter().collect();
        for gc in &definiens.gen_complements {
            all_ptcps.extend(gc.participles.iter());
        }
        for p in &definiens.participles {
            for comp in &p.complements {
                if let PrepOrCaseArg::Prep { np, .. } = comp {
                    all_ptcps.extend(np.participles.iter());
                    for pp in &np.pp_complements {
                        if pp.prep == "из" {
                            if let Some(MathNode::Expr(MathExpr::Ident(s))) = &pp.np.sym {
                                from_set = Some(s.clone());
                            }
                        }
                    }
                }
            }
        }

        for ptcp in &all_ptcps {
            for comp in &ptcp.complements {
                match comp {
                    PrepOrCaseArg::AtLeastOneOf { sets } => {
                        if sets.len() == 2 {
                            let a = Self::render_set_expr_lean(&sets[0]);
                            let b = Self::render_set_expr_lean(&sets[1]);
                            return Some((
                                SetDefKind::BinaryOp,
                                format!("{{ x : α | x ∈ {a} ∨ x ∈ {b} }}"),
                            ));
                        } else if sets.len() == 1 {
                            if let MathExpr::Subscript(fam, _idx) = &sets[0] {
                                let f_s = Self::render_set_expr_lean(fam);
                                return Some((
                                    SetDefKind::IndexedFamily,
                                    format!("{{ x : α | ∃ i : ι, x ∈ {f_s} i }}"),
                                ));
                            }
                        }
                    }
                    PrepOrCaseArg::BothOf { first, second } => {
                        let a = Self::render_set_expr_lean(first);
                        let b = Self::render_set_expr_lean(second);
                        return Some((
                            SetDefKind::BinaryOp,
                            format!("{{ x : α | x ∈ {a} ∧ x ∈ {b} }}"),
                        ));
                    }
                    PrepOrCaseArg::EachOf { family } => {
                        if let MathExpr::Subscript(fam, _idx) = family {
                            let f_s = Self::render_set_expr_lean(fam);
                            return Some((
                                SetDefKind::IndexedFamily,
                                format!("{{ x : α | ∀ i : ι, x ∈ {f_s} i }}"),
                            ));
                        }
                    }
                    PrepOrCaseArg::Prep { prep, np }
                        if ptcp.negated
                            && (ptcp.ptcp_lemma == "содержащийся"
                                || ptcp.ptcp_lemma == "принадлежащий")
                            && prep == "в" =>
                    {
                        if let (Some(a), Some(MathNode::Expr(b_e))) = (&from_set, &np.sym) {
                            let b = Self::render_set_expr_lean(b_e);
                            return Some((
                                SetDefKind::BinaryOp,
                                format!("{{ x : α | x ∈ {a} ∧ x ∉ {b} }}"),
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn elaborate_notion_def(
        &mut self,
        condition: Option<&Statement>,
        definiendum_instr: &NounPhrase,
        target_var: Option<&str>,
        definiens: Option<&NounPhrase>,
        sym_formula: Option<&MathFormula>,
        line: usize,
        out: &mut String,
    ) -> Result<(), String> {
        let key = definiendum_instr.concept_key();

        if let (Some(Statement::Math(condition)), Some(target)) = (condition, target_var) {
            let [complement] = definiendum_instr.gen_complements.as_slice() else {
                return Err(format!("line {line}: expected one set parameter in this relational definition"));
            };
            let Some(MathNode::Expr(MathExpr::Ident(other))) = &complement.sym else {
                return Err(format!("line {line}: the genitive complement must name a set"));
            };
            if complement.head_lemma != "множество" || target == other {
                return Err(format!("line {line}: expected two distinct set parameters"));
            }
            let mut quantified = Vec::new();
            condition.collect_vars(&mut quantified);
            quantified.retain(|v| v != target && v != other);
            let body = self.render_formula_lean(condition, None);
            let body = if quantified.is_empty() {
                body
            } else {
                format!("∀ {} : α, {body}", quantified.join(" "))
            };
            let name = Self::q(&format!("Является{}", capitalize(&definiendum_instr.head_surface)));
            out.push_str(&format!(
                "def {name} {{α : Type*}} ({target} {other} : Set α) : Prop := {body}\n\n"
            ));
            self.relations.insert(relation_key(definiendum_instr), name.clone());
            if let Some(notation) = sym_formula {
                match notation {
                    MathFormula::Rel(RelOp::DeclaredSubset, MathExpr::Ident(a), MathExpr::Ident(b))
                        if a == target && b == other => self.subset_notation = Some(name),
                    _ => return Err(format!("line {line}: unsupported notation or inconsistent parameter order")),
                }
            }
            return Ok(());
        }

        if let Some(def_np) = definiens {
            if let Some((kind_tag, rhs_set_lean)) = self.compile_set_definiens(def_np) {
                match kind_tag {
                    SetDefKind::BinaryOp => {
                        let (lean_def_name, bridge_thm) = match &definiendum_instr.sym {
                            Some(MathNode::Formula(MathFormula::Rel(
                                RelOp::Eq,
                                _,
                                MathExpr::Bin(BinOp::Union, _, _),
                            ))) => (
                                "«ОбъединениеМножеств»",
                                Some(("«ОбъединениеМножеств_eq_union»", "A ∪ B")),
                            ),
                            Some(MathNode::Formula(MathFormula::Rel(
                                RelOp::Eq,
                                _,
                                MathExpr::Bin(BinOp::Inter, _, _),
                            ))) => (
                                "«ПересечениеМножеств»",
                                Some(("«ПересечениеМножеств_eq_inter»", "A ∩ B")),
                            ),
                            Some(MathNode::Formula(MathFormula::Rel(
                                RelOp::Eq,
                                _,
                                MathExpr::Bin(BinOp::Diff, _, _),
                            ))) => {
                                if key.contains("дополнение") {
                                    (
                                        "«ДополнениеМножества»",
                                        Some(("«ДополнениеМножества_eq_diff»", "A \\ B")),
                                    )
                                } else {
                                    (
                                        "«РазностьМножеств»",
                                        Some(("«РазностьМножеств_eq_diff»", "A \\ B")),
                                    )
                                }
                            }
                            _ if key.contains("симметрический разность") => (
                                "«СимметрическаяРазность»",
                                Some(("«СимметрическаяРазность_eq_symmDiff»", "symmDiff A B")),
                            ),
                            _ => {
                                return Err(format!(
                                    "line {line}: unrecognized binary set notion `{key}`"
                                ))
                            }
                        };
                        out.push_str(&format!(
                            "/-- Определение операции `{key}`, выведенное из русского причастного/аппозитивного определения: `{rhs_set_lean}`. -/\n"
                        ));
                        out.push_str(&format!(
                            "def {lean_def_name} {{α : Type u}} (A B : Set α) : Set α := {rhs_set_lean}\n\n"
                        ));
                        if let Some((thm_name, mathlib_op)) = bridge_thm {
                            out.push_str(&format!(
                                "@[simp] theorem {thm_name} {{α : Type u}} (A B : Set α) :\n    {lean_def_name} A B = {mathlib_op} := by ochevidno\n\n"
                            ));
                        }
                        return Ok(());
                    }
                    SetDefKind::IndexedFamily => {
                        let is_union = rhs_set_lean.contains("∃");
                        let (lean_def_name, thm_name, mathlib_op) = if is_union {
                            (
                                "«ОбъединениеСемейства»",
                                "«ОбъединениеСемейства_eq_iUnion»",
                                "⋃ i, A i",
                            )
                        } else {
                            (
                                "«ПересечениеСемейства»",
                                "«ПересечениеСемейства_eq_iInter»",
                                "⋂ i, A i",
                            )
                        };
                        out.push_str(&format!(
                            "/-- Определение теоретико-множественной операции над индексированным семейством (`{key}`, Колмогоров–Фомин, Гл. I, § 1, с. 18). -/\n"
                        ));
                        out.push_str(&format!(
                            "def {lean_def_name} {{α ι : Type u}} (A : ι → Set α) : Set α := {rhs_set_lean}\n\n"
                        ));
                        out.push_str(&format!(
                            "@[simp] theorem {thm_name} {{α ι : Type u}} (A : ι → Set α) :\n    {lean_def_name} A = {mathlib_op} := by ext x; simp [{lean_def_name}]\n\n"
                        ));
                        return Ok(());
                    }
                }
            }
        }

        Err(format!("line {line}: unsupported definiens for {key}"))
    }

    fn elaborate_adj_property_def(
        &self,
        subject: &NounPhrase,
        restrictions: &[ModifierPred],
        adj: &str,
        when: Option<&Statement>,
        out: &mut String,
    ) -> Result<(), String> {
        let line = subject.line;
        let head = match &subject.sym {
            Some(MathNode::Expr(MathExpr::Ident(v))) => v.as_str(),
            None => "A",
            _ => return Err(format!("line {line}: expected a set variable as subject")),
        };
        let mut binders = vec![head.to_owned()];
        let mut predicates = Vec::new();
        let mut antecedent = None;
        if let Some(relation) = self.relations.get(&relation_key(subject)) {
            let [parameter] = subject.gen_complements.as_slice() else {
                return Err(format!("line {line}: expected the parameter of {relation}"));
            };
            if parameter.head_lemma != "множество" {
                return Err(format!("line {line}: expected a set parameter for {relation}"));
            }
            let name = match &parameter.sym {
                Some(MathNode::Expr(MathExpr::Ident(v))) => v.as_str(),
                None if head != "X" => "X",
                None => "Y",
                _ => return Err(format!("line {line}: expected a set variable as parameter")),
            };
            if name != head {
                binders.push(name.to_owned());
            }
            antecedent = Some(name);
            predicates.push(format!("{relation} {head} {name}"));
        } else if subject.head_lemma != "множество" || !subject.adjectives.is_empty()
            || !subject.gen_complements.is_empty()
        {
            return Err(format!("line {line}: undefined subject {}", subject.concept_key()));
        }
        let negative_participles = restrictions.iter()
            .filter(|r| matches!(r, ModifierPred::NotContainingAny(_))).count();
        if subject.participles.len() != negative_participles || !subject.pp_complements.is_empty() {
            return Err(format!("line {line}: unsupported modifier on {}", subject.head_surface));
        }
        for restriction in restrictions {
            match restriction {
                ModifierPred::DistinctFrom(sets) if !sets.is_empty() => {
                    for set in sets {
                        let value = match set {
                            MathExpr::Ident(v) if v == "_self" => antecedent
                                .ok_or_else(|| format!("line {line}: него has no set antecedent"))?
                                .to_string(),
                            MathExpr::Ident(v) => {
                                if !binders.contains(v) {
                                    binders.push(v.clone());
                                }
                                v.clone()
                            }
                            MathExpr::EmptySet => "∅".to_string(),
                            _ => return Err(format!("line {line}: unsupported distinctness operand")),
                        };
                        predicates.push(format!("{head} ≠ {value}"));
                    }
                }
                ModifierPred::NotContainingAny(noun) if noun == "элемент" => {
                    predicates.push(format!("(∀ x : α, x ∉ {head})"));
                }
                _ => return Err(format!("line {line}: unsupported restriction {restriction:?}")),
            }
        }
        if let Some(statement) = when {
            let Statement::Math(formula) = statement else {
                return Err(format!("line {line}: unsupported condition {statement:?}"));
            };
            predicates.push(format!("({})", self.render_formula_lean(formula, None)));
        }
        if predicates.is_empty() || (restrictions.is_empty() && when.is_none()) {
            return Err(format!("line {line}: missing defining property of {adj}"));
        }
        let nom_sg = Agr::new(CaseMask::NOM, NumMask::SG, subject.agr.genders);
        let (form, _) = synthesize_adj_paradigm(adj).into_iter()
            .find(|(_, agr)| Agr::unify_modifier_with_head(*agr, nom_sg).is_some())
            .ok_or_else(|| format!("line {line}: no nominative adjective for {adj}"))?;
        let mut name = capitalize(&form);
        if antecedent.is_some() {
            name.push_str(&capitalize(&subject.head_lemma));
        }
        out.push_str(&format!(
            "def {} {{α : Type*}} ({} : Set α) : Prop := {}\n\n",
            Self::q(&name), binders.join(" "), predicates.join(" ∧ ")
        ));
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn elaborate_proposition(
        &mut self,
        kind: PropKind,
        label: &Option<String>,
        assumptions: &[ProofStep],
        goal: &GoalKind,
        proof: Option<&[ProofStep]>,
        line: usize,
        out: &mut String,
    ) -> Result<(), String> {
        match goal {
            GoalKind::ConstructBundle {
                eq, alias_instr, ..
            } => {
                let MathFormula::Rel(RelOp::Eq, MathExpr::App(_, args), rhs) = eq else {
                    return Err(format!(
                        "line {line}: expected `ρ(x, y) = ...` in `Положив`"
                    ));
                };
                if args.len() == 2 {
                    if let (MathExpr::Ident(xv), MathExpr::Ident(yv)) = (&args[0], &args[1]) {
                        if let Some(refut) = refute_metric_candidate(xv, yv, rhs) {
                            self.refutations.push((line, refut.clone()));
                            out.push_str(&format!("{}\n\n", refut.lean_counterexample_comment));
                            return Err(format!("line {line}: {}", refut.explanation_ru));
                        }
                    }
                }
                let raw_name = if alias_instr
                    .as_ref()
                    .is_some_and(|a| a.concept_key().contains("изолированный"))
                {
                    "пространство_изолированных_точек".to_string()
                } else {
                    self.fresh_name("пример_метрики", label)
                };
                let q_def = Self::q(&raw_name);
                let xv = if let Some(MathExpr::Ident(s)) = args.first() {
                    s.as_str()
                } else {
                    "x"
                };
                let yv = if let Some(MathExpr::Ident(s)) = args.get(1) {
                    s.as_str()
                } else {
                    "y"
                };
                let rhs_lean = self.render_expr_lean(rhs);
                out.push_str(
                    "/-- Пример 1 (Колмогоров–Фомин, Гл. II, § 1, с. 55): метрическое пространство изолированных точек. -/\n",
                );
                out.push_str(&format!(
                    "def {q_def}.{{u}} (X : Type u) : KolmogorovMetricSpace.{{u}} where\n"
                ));
                out.push_str("  X := X\n");
                out.push_str(&format!("  ρ {xv} {yv} := {rhs_lean}\n"));
                out.push_str("  dist_nonneg := by intro x y; ochevidno\n");
                out.push_str("  eq_of_dist_eq_zero_iff := by intro x y; ochevidno\n");
                out.push_str("  «аксиома_симметрии» := by intro x y; ochevidno\n");
                out.push_str("  «аксиома_треугольника» := by intro x y z; ochevidno\n\n");
            }
            GoalKind::Statement(st) => {
                self.elaborate_statement_proposition(
                    kind,
                    label,
                    assumptions,
                    st,
                    proof,
                    line,
                    out,
                )?;
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn elaborate_statement_proposition(
        &mut self,
        kind: PropKind,
        label: &Option<String>,
        assumptions: &[ProofStep],
        st: &Statement,
        proof: Option<&[ProofStep]>,
        line: usize,
        out: &mut String,
    ) -> Result<(), String> {
        let prefix = match kind {
            PropKind::Theorem => "теорема",
            PropKind::Lemma => "лемма",
            PropKind::Proposition => "предложение",
            PropKind::Corollary => "следствие",
            PropKind::Example => "пример",
            PropKind::Exercise => "упражнение",
        };
        let decl_name = self.fresh_name(prefix, label);
        let q_decl = Self::q(&decl_name);

        match st {
            Statement::FormsStructure {
                carrier_np,
                with_op: Some((_, MathFormula::Rel(RelOp::Eq, MathExpr::App(_, args), rhs))),
                target_np,
            } => {
                let xv = if let Some(MathExpr::Ident(s)) = args.first() {
                    s.as_str()
                } else {
                    "x"
                };
                let yv = if let Some(MathExpr::Ident(s)) = args.get(1) {
                    s.as_str()
                } else {
                    "y"
                };
                if let Some(refut) = refute_metric_candidate(xv, yv, rhs) {
                    self.refutations.push((line, refut.clone()));
                    out.push_str(&format!("{}\n\n", refut.lean_counterexample_comment));
                    return Err(format!("line {line}: {}", refut.explanation_ru));
                }

                if matches!(rhs, MathExpr::Sqrt(_)) {
                    let MathExpr::Sqrt(radicand) = rhs else {
                        unreachable!();
                    };
                    let rad_lean = self.render_expr_lean(radicand);
                    let rhs_lean = self.render_expr_lean(rhs);
                    let q_rad = Self::q(&format!("{decl_name}_radicand_nonneg"));
                    let q_lag = Self::q(&format!("{decl_name}_lagrange_identity"));
                    let q_cb = Self::q(&format!("{decl_name}_cauchy_bunyakovsky"));
                    let q_mink = Self::q(&format!("{decl_name}_minkowski"));
                    let q_euc = Self::q(&format!("{decl_name}_eq_mathlib_euclideanSpace"));

                    out.push_str(&format!(
                        "/-- Онтологическая проверка для `{decl_name}` (`FM4`: неотрицательность подкоренного выражения `0 ≤ ∑ (y_k - x_k)^2`). -/\n"
                    ));
                    out.push_str(&format!(
                        "lemma {q_rad} (n : ℕ) ({xv} {yv} : Fin n → ℝ) : 0 ≤ {rad_lean} := by\n  ochevidno\n\n"
                    ));

                    out.push_str(
                        "/-- Тождество Лагранжа (Колмогоров–Фомин, Гл. II, § 1, с. 55, сноска 1):\n    `(∑ a_k b_k)^2 = (∑ a_k^2)(∑ b_k^2) - (1/2) ∑_i ∑_j (a_i b_j - b_i a_j)^2`. -/\n",
                    );
                    out.push_str(&format!(
                        "theorem {q_lag} (n : ℕ) (a b : Fin n → ℝ) :\n"
                    ));
                    out.push_str("    (∑ k : Fin n, a k * b k) ^ 2 =\n");
                    out.push_str("      (∑ k : Fin n, (a k) ^ 2) * (∑ k : Fin n, (b k) ^ 2) -\n");
                    out.push_str("      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (a i * b j - b i * a j) ^ 2 := by\n");
                    out.push_str("  have sep (c d : Fin n → ℝ) :\n");
                    out.push_str("      (∑ i : Fin n, ∑ j : Fin n, c i * d j) = (∑ i : Fin n, c i) * (∑ j : Fin n, d j) := by\n");
                    out.push_str("    simp only [Finset.mul_sum, Finset.sum_mul]\n");
                    out.push_str("    exact Finset.sum_comm\n");
                    out.push_str("  have point (i j : Fin n) : (a i * b j - b i * a j) ^ 2 =\n");
                    out.push_str("      (a i) ^ 2 * (b j) ^ 2 + (b i) ^ 2 * (a j) ^ 2 -\n");
                    out.push_str("      ((a i * b i) * (a j * b j) + (a i * b i) * (a j * b j)) := by ring\n");
                    out.push_str("  simp_rw [point]\n");
                    out.push_str("  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]\n");
                    out.push_str("  rw [sep (fun i => (a i) ^ 2) (fun j => (b j) ^ 2),\n");
                    out.push_str("      sep (fun i => (b i) ^ 2) (fun j => (a j) ^ 2),\n");
                    out.push_str("      sep (fun i => a i * b i) (fun j => a j * b j)]\n");
                    out.push_str("  ring\n\n");

                    out.push_str(
                        "/-- Неравенство Коши–Буняковского (с. 55, формула (4)), доказанное непосредственно из тождества Лагранжа (сноска 1). -/\n",
                    );
                    out.push_str(&format!(
                        "theorem {q_cb} (n : ℕ) (a b : Fin n → ℝ) :\n"
                    ));
                    out.push_str(
                        "    (∑ k : Fin n, a k * b k) ^ 2 ≤ (∑ k : Fin n, (a k) ^ 2) * (∑ k : Fin n, (b k) ^ 2) := by\n",
                    );
                    out.push_str(&format!("  rw [{q_lag}]\n"));
                    out.push_str("  have h_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i * b j - b i * a j) ^ 2 :=\n");
                    out.push_str("    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))\n");
                    out.push_str("  linarith\n\n");

                    out.push_str(
                        "/-- Неравенство Минковского (аксиома треугольника в `ℝ^n`, с. 55–56, формулы (2)–(3)), полученное подстановкой `a_k = y_k - x_k`, `b_k = z_k - y_k`. -/\n",
                    );
                    out.push_str(&format!(
                        "theorem {q_mink} (n : ℕ) (x y z : Fin n → ℝ) :\n    Real.sqrt (∑ k : Fin n, (z k - x k) ^ 2) ≤\n      Real.sqrt (∑ k : Fin n, (y k - x k) ^ 2) + Real.sqrt (∑ k : Fin n, (z k - y k) ^ 2) := by\n"
                    ));
                    out.push_str("  let a : Fin n → ℝ := fun k => y k - x k\n");
                    out.push_str("  let b : Fin n → ℝ := fun k => z k - y k\n");
                    out.push_str("  have h_decomp : ∀ k : Fin n, z k - x k = a k + b k := by intro k; dsimp [a, b]; ring\n");
                    out.push_str("  have h_sum_eq : (∑ k : Fin n, (z k - x k) ^ 2) = ∑ k : Fin n, (a k + b k) ^ 2 := by\n    refine Finset.sum_congr rfl (fun k _ => ?_); rw [h_decomp k]\n");
                    out.push_str("  rw [h_sum_eq]\n");
                    out.push_str(&format!("  have h_cb := {q_cb} n a b\n"));
                    out.push_str("  exact ochevidno_euclidean_triangle n a b h_cb\n\n");

                    out.push_str(&format!(
                        "/-- Пример 3 (`{}` -> `{}`): n-мерное арифметическое евклидово пространство `ℝ^n`. -/\n",
                        carrier_np.concept_key(),
                        target_np.concept_key()
                    ));
                    out.push_str(&format!(
                        "def {q_decl} (n : ℕ) : KolmogorovMetricSpace.{{0}} where\n"
                    ));
                    out.push_str("  X := Fin n → ℝ\n");
                    out.push_str(&format!("  ρ {xv} {yv} := {rhs_lean}\n"));
                    out.push_str("  dist_nonneg := by intro x y; exact Real.sqrt_nonneg _\n");
                    out.push_str(
                        "  eq_of_dist_eq_zero_iff := by intro x y; exact ochevidno_euclidean_eq_zero n x y\n",
                    );
                    out.push_str("  «аксиома_симметрии» := by\n    intro x y\n    congr 1\n    refine Finset.sum_congr rfl (fun k _ => ?_)\n    ring\n");
                    out.push_str(&format!(
                        "  «аксиома_треугольника» := {q_mink} n\n\n"
                    ));

                    out.push_str(&format!(
                        "/-- Согласованность расстояния `{decl_name}` с метрикой `EuclideanSpace ℝ (Fin n)` (`PiLp 2`) в Mathlib. -/\n"
                    ));
                    out.push_str(&format!(
                        "theorem {q_euc} (n : ℕ) (x y : Fin n → ℝ) :\n    ({q_decl} n).ρ x y = @dist (EuclideanSpace ℝ (Fin n)) _ (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by\n"
                    ));
                    out.push_str("  rw [PiLp.dist_eq_of_L2]\n");
                    out.push_str(&format!("  dsimp [{q_decl}]\n"));
                    out.push_str("  congr 1\n");
                    out.push_str("  refine Finset.sum_congr rfl (fun k _ => ?_)\n");
                    out.push_str("  simp only [Real.dist_eq, sq_abs]\n");
                    out.push_str("  ring\n\n");
                } else if matches!(rhs, MathExpr::Sum { .. }) {
                    let rhs_lean = self.render_expr_lean(rhs);
                    let q_l1 = Self::q(&format!("{decl_name}_eq_mathlib_piLp_one"));
                    out.push_str(
                        "/-- Пример 4 (`ℝ_1^n`, Колмогоров–Фомин, Гл. II, § 1, с. 56): манхэттенская метрика `ρ₁(x, y) = ∑ |x_k - y_k|`. -/\n",
                    );
                    out.push_str(&format!(
                        "def {q_decl} (n : ℕ) : KolmogorovMetricSpace.{{0}} where\n"
                    ));
                    out.push_str("  X := Fin n → ℝ\n");
                    out.push_str(&format!("  ρ {xv} {yv} := {rhs_lean}\n"));
                    out.push_str(
                        "  dist_nonneg := by intro x y; exact Finset.sum_nonneg (fun k _ => abs_nonneg _)\n",
                    );
                    out.push_str(
                        "  eq_of_dist_eq_zero_iff := by intro x y; exact ochevidno_l1_eq_zero n x y\n",
                    );
                    out.push_str("  «аксиома_симметрии» := by\n    intro x y\n    refine Finset.sum_congr rfl (fun k _ => ?_)\n    exact abs_sub_comm (x k) (y k)\n");
                    out.push_str("  «аксиома_треугольника» := by\n    intro x y z\n    calc (∑ k : Fin n, |x k - z k|)\n        ≤ ∑ k : Fin n, (|x k - y k| + |y k - z k|) := Finset.sum_le_sum (fun k _ => abs_sub_le (x k) (y k) (z k))\n      _ = (∑ k : Fin n, |x k - y k|) + (∑ k : Fin n, |y k - z k|) := Finset.sum_add_distrib\n\n");

                    out.push_str(&format!(
                        "/-- Согласованность расстояния `{decl_name}` с метрикой `PiLp 1 (fun _ : Fin n => ℝ)` в Mathlib. -/\n"
                    ));
                    out.push_str(&format!(
                        "theorem {q_l1} (n : ℕ) (x y : Fin n → ℝ) :\n    ({q_decl} n).ρ x y = @dist (PiLp 1 (fun _ : Fin n => ℝ)) _ (WithLp.toLp 1 x) (WithLp.toLp 1 y) := by\n"
                    ));
                    out.push_str("  rw [PiLp.dist_eq_of_L1]\n");
                    out.push_str(&format!("  dsimp [{q_decl}]\n"));
                    out.push_str("  refine Finset.sum_congr rfl (fun k _ => ?_)\n");
                    out.push_str("  simp only [Real.dist_eq]\n\n");
                } else if matches!(rhs, MathExpr::MaxRange { .. }) {
                    let rhs_lean = self.render_expr_lean(rhs);
                    let q_linf = Self::q(&format!("{decl_name}_eq_mathlib_pi_dist"));
                    out.push_str(
                        "/-- Пример 5 (`ℝ_∞^n`, Колмогоров–Фомин, Гл. II, § 1, с. 56): чебышевская метрика `ρ_∞(x, y) = max_{1 ≤ k ≤ n} |x_k - y_k|`.\n    Онтологическое условие (`FM4`): максимум по `1 ≤ k ≤ n` требует непустоты индексного множества `[NeZero n]` (`n ≥ 1`). -/\n",
                    );
                    out.push_str(&format!(
                        "def {q_decl} (n : ℕ) [NeZero n] : KolmogorovMetricSpace.{{0}} where\n"
                    ));
                    out.push_str("  X := Fin n → ℝ\n");
                    out.push_str(&format!("  ρ {xv} {yv} := {rhs_lean}\n"));
                    out.push_str(
                        "  dist_nonneg := by intro x y; exact ochevidno_linf_nonneg n x y\n",
                    );
                    out.push_str(
                        "  eq_of_dist_eq_zero_iff := by intro x y; exact ochevidno_linf_eq_zero n x y\n",
                    );
                    out.push_str(
                        "  «аксиома_симметрии» := by intro x y; exact ochevidno_linf_symm n x y\n",
                    );
                    out.push_str(
                        "  «аксиома_треугольника» := by intro x y z; exact ochevidno_linf_triangle n x y z\n\n",
                    );

                    out.push_str(&format!(
                        "/-- Согласованность расстояния `{decl_name}` со стандартной sup-метрикой на `Fin n → ℝ` в Mathlib. -/\n"
                    ));
                    out.push_str(&format!(
                        "theorem {q_linf} (n : ℕ) [NeZero n] (x y : Fin n → ℝ) :\n    ({q_decl} n).ρ x y = dist x y := by\n  exact ochevidno_linf_eq_pi_dist n x y\n\n"
                    ));
                } else {
                    let rhs_lean = self.render_expr_lean(rhs);
                    out.push_str(
                        "/-- Пример 2 (`ℝ¹`, Колмогоров–Фомин, Гл. II, § 1, с. 55): вещественная прямая с расстоянием `ρ(x, y) = |x - y|`. -/\n",
                    );
                    out.push_str(&format!(
                        "def {q_decl} : KolmogorovMetricSpace.{{0}} where\n"
                    ));
                    out.push_str("  X := ℝ\n");
                    out.push_str(&format!("  ρ {xv} {yv} := {rhs_lean}\n"));
                    out.push_str("  dist_nonneg := by intro x y; ochevidno\n");
                    out.push_str("  eq_of_dist_eq_zero_iff := by intro x y; ochevidno\n");
                    out.push_str("  «аксиома_симметрии» := by intro x y; ochevidno\n");
                    out.push_str("  «аксиома_треугольника» := by intro x y z; ochevidno\n\n");
                }
            }

            Statement::VerbPred {
                subject,
                negated: false,
                verb_lemma,
                direct_obj: Some(obj),
                prep_args,
                ..
            } if verb_lemma == "содержать"
                && subject.head_lemma == "множество"
                && subject.determiner.as_deref() == Some("любой") =>
            {
                let [role] = prep_args.as_slice() else {
                    return Err(format!("line {line}: expected the role of the contained set"));
                };
                let Some(MathNode::Expr(value)) = &obj.sym else {
                    return Err(format!("line {line}: expected a set expression as object"));
                };
                let Some(relation) = self.relations.get(&relation_key(&role.np))
                    .filter(|_| role.prep == "в качестве") else {
                    return Err(format!("line {line}: undefined set relation {}", role.np.concept_key()));
                };
                let container = match &subject.sym {
                    None => "A",
                    Some(MathNode::Expr(MathExpr::Ident(v))) => v.as_str(),
                    _ => return Err(format!("line {line}: expected a set variable as subject")),
                };
                let mut vars = vec![container.to_owned()];
                value.collect_vars(&mut vars);
                out.push_str(&format!(
                    "theorem {q_decl} {{α : Type*}} ({} : Set α) : {relation} {} {container} := by\n  unfold {relation}\n  ochevidno\n\n",
                    vars.join(" "), Self::render_set_expr_lean(value)
                ));
            }

            Statement::ShortPred { ie_formulas, .. } if !ie_formulas.is_empty() => {
                for (i, f) in ie_formulas.iter().enumerate() {
                    if let Some(refut) = refute_set_formula(f) {
                        self.refutations.push((line, refut.clone()));
                        out.push_str(&format!("{}\n\n", refut.lean_counterexample_comment));
                        return Err(format!("line {line}: {}", refut.explanation_ru));
                    }
                    let q_sub = Self::q(&format!("{decl_name}_{}", i + 1));
                    let binders = self.infer_set_binders_for_formula(f, assumptions);
                    let f_lean = self.render_formula_lean(f, None);
                    out.push_str(&format!(
                        "theorem {q_sub} {binders} : {f_lean} := by\n  ochevidno\n\n"
                    ));
                }
            }

            Statement::Math(f) => {
                if self.set_universe_mode {
                    if let Some(refut) = refute_set_formula(f) {
                        self.refutations.push((line, refut.clone()));
                        out.push_str(&format!("{}\n\n", refut.lean_counterexample_comment));
                        return Err(format!("line {line}: {}", refut.explanation_ru));
                    }
                }
                let binders = self.infer_binders_for_formula(f, assumptions);
                let f_lean = self.render_formula_lean(f, None);
                out.push_str(&format!("theorem {q_decl} {binders} : {f_lean} := by\n"));
                if let Some(steps) = proof {
                    self.elaborate_proof_block(f, steps, out)?;
                } else {
                    out.push_str("  ochevidno\n");
                }
                out.push('\n');
            }

            Statement::MathList(fs) => {
                for (i, f) in fs.iter().enumerate() {
                    if self.set_universe_mode {
                        if let Some(refut) = refute_set_formula(f) {
                            self.refutations.push((line, refut.clone()));
                            out.push_str(&format!("{}\n\n", refut.lean_counterexample_comment));
                            return Err(format!("line {line}: {}", refut.explanation_ru));
                        }
                    }
                    let q_sub = Self::q(&format!("{decl_name}_{}", i + 1));
                    let binders = self.infer_binders_for_formula(f, assumptions);
                    let f_lean = self.render_formula_lean(f, None);
                    out.push_str(&format!("theorem {q_sub} {binders} : {f_lean} := by\n"));
                    if i == 0 {
                        if let Some(steps) = proof {
                            self.elaborate_proof_block(f, steps, out)?;
                        } else {
                            out.push_str("  ochevidno\n");
                        }
                    } else {
                        out.push_str("  ochevidno\n");
                    }
                    out.push('\n');
                }
            }

            other => {
                return Err(format!(
                    "line {line}: unsupported proposition statement in elaborator: {other:?}"
                ));
            }
        }
        Ok(())
    }

    fn elaborate_proof_block(
        &mut self,
        goal_formula: &MathFormula,
        steps: &[ProofStep],
        out: &mut String,
    ) -> Result<(), String> {
        let has_converse = steps
            .iter()
            .any(|s| matches!(s, ProofStep::ConverseAssume(_)));

        if has_converse && matches!(goal_formula, MathFormula::Rel(RelOp::Eq, _, _)) {
            out.push_str("  ext x\n");
            out.push_str("  constructor\n");
            out.push_str("  · intro hx\n");
            let mut in_second_branch = false;
            let mut step_idx = 0usize;
            for step in steps {
                match step {
                    ProofStep::Assume(_) if !in_second_branch && step_idx == 0 => {}
                    ProofStep::ConverseAssume(_) => {
                        out.push_str("    ochevidno\n");
                        out.push_str("  · intro hx\n");
                        in_second_branch = true;
                    }
                    ProofStep::Affirm {
                        statement: Statement::Math(mf),
                        ..
                    } => {
                        step_idx += 1;
                        let mf_lean = self.render_formula_lean(mf, None);
                        out.push_str(&format!(
                            "    have _h_{step_idx} : {mf_lean} := by ochevidno\n"
                        ));
                    }
                    _ => {}
                }
            }
            out.push_str("    ochevidno\n");
            return Ok(());
        }

        let mut step_idx = 0usize;
        for step in steps {
            if let ProofStep::Affirm {
                statement: Statement::Math(mf),
                ..
            } = step
            {
                step_idx += 1;
                let mf_lean = self.render_formula_lean(mf, None);
                out.push_str(&format!("  have _h_{step_idx} : {mf_lean} := by ochevidno\n"));
            }
        }
        out.push_str("  ochevidno\n");
        Ok(())
    }

    fn infer_set_binders_for_formula(
        &self,
        f: &MathFormula,
        assumptions: &[ProofStep],
    ) -> String {
        let mut vars = Vec::new();
        for a in assumptions {
            if let ProofStep::Assume(cs) = a {
                for c in cs {
                    if let AssumeClause::TypedVars { vars: vs, .. } = c {
                        for v in vs {
                            if !vars.contains(v) {
                                vars.push(v.clone());
                            }
                        }
                    }
                }
            }
        }
        f.collect_vars(&mut vars);
        if vars.is_empty() {
            "{α : Type u}".to_string()
        } else {
            format!("{{α : Type u}} ({} : Set α)", vars.join(" "))
        }
    }

    fn infer_binders_for_formula(&self, f: &MathFormula, assumptions: &[ProofStep]) -> String {
        if self.set_universe_mode {
            return self.infer_set_binders_for_formula(f, assumptions);
        }
        let mut vars = Vec::new();
        f.collect_vars(&mut vars);
        let mut set_vars = Vec::new();
        let mut real_vars = Vec::new();
        for v in vars {
            if let Some(sort) = self.env.pretyped_vars.get(&v) {
                if sort.contains("множество") {
                    set_vars.push(v);
                    continue;
                }
            }
            real_vars.push(v);
        }
        let mut parts = Vec::new();
        if !set_vars.is_empty() {
            parts.push("{α : Type u}".to_string());
            parts.push(format!("({} : Set α)", set_vars.join(" ")));
        }
        if !real_vars.is_empty() {
            parts.push(format!("({} : ℝ)", real_vars.join(" ")));
        }
        parts.join(" ")
    }

    fn render_expr_lean(&self, e: &MathExpr) -> String {
        match e {
            MathExpr::Ident(s) => s.clone(),
            MathExpr::Number(n) => format!("({n} : ℝ)"),
            MathExpr::EmptySet => "∅".to_string(),
            MathExpr::RealLine => "ℝ".to_string(),
            MathExpr::RealSpace { dim, .. } => {
                format!("(Fin {} → ℝ)", Self::render_nat_expr(dim))
            }
            MathExpr::Subscript(base, idx) => {
                format!(
                    "({} {})",
                    self.render_expr_lean(base),
                    Self::render_index_expr(idx)
                )
            }
            MathExpr::Tuple(items) => {
                let ss: Vec<_> = items.iter().map(|i| self.render_expr_lean(i)).collect();
                format!("({})", ss.join(", "))
            }
            MathExpr::Bracket(a, b) => {
                format!("⁅{}, {}⁆", self.render_expr_lean(a), self.render_expr_lean(b))
            }
            MathExpr::EllipsisTuple { first, last } => {
                format!(
                    "/* tuple {} .. {} */",
                    self.render_expr_lean(first),
                    self.render_expr_lean(last)
                )
            }
            MathExpr::App(f, args) => {
                let ss: Vec<_> = args.iter().map(|a| self.render_expr_lean(a)).collect();
                format!("({f} {})", ss.join(" "))
            }
            MathExpr::Neg(inner) => format!("(-{})", self.render_expr_lean(inner)),
            MathExpr::Abs(inner) => format!("|{}|", self.render_expr_lean(inner)),
            MathExpr::Sqrt(inner) => format!("Real.sqrt ({})", self.render_expr_lean(inner)),
            MathExpr::Bin(op, a, b) => {
                let la =
                    if matches!(op, BinOp::Union | BinOp::Inter | BinOp::Diff | BinOp::SymDiff) {
                        Self::render_set_expr_lean(a)
                    } else {
                        self.render_expr_lean(a)
                    };
                let lb = if matches!(op, BinOp::Pow) {
                    Self::render_nat_expr(b)
                } else if matches!(
                    op,
                    BinOp::Union | BinOp::Inter | BinOp::Diff | BinOp::SymDiff
                ) {
                    Self::render_set_expr_lean(b)
                } else {
                    self.render_expr_lean(b)
                };
                match op {
                    BinOp::Add => format!("({la} + {lb})"),
                    BinOp::Sub => format!("({la} - {lb})"),
                    BinOp::Mul => format!("({la} * {lb})"),
                    BinOp::Div => format!("({la} / {lb})"),
                    BinOp::Mod => format!("({la} % {lb})"),
                    BinOp::Pow => format!("({la} ^ {lb})"),
                    BinOp::Union => format!("({la} ∪ {lb})"),
                    BinOp::Inter => format!("({la} ∩ {lb})"),
                    BinOp::Diff => format!("({la} \\ {lb})"),
                    BinOp::SymDiff => format!("(symmDiff {la} {lb})"),
                    BinOp::Arrow => format!("({la} → {lb})"),
                }
            }
            MathExpr::Sum {
                var, upper, body, ..
            } => {
                let up_s = Self::render_nat_expr(upper);
                let body_s = self.render_expr_lean(body);
                format!("(∑ {var} : Fin {up_s}, {body_s})")
            }
            MathExpr::MaxRange {
                var, upper, body, ..
            } => {
                let up_s = Self::render_nat_expr(upper);
                let body_s = self.render_expr_lean(body);
                format!(
                    "(Finset.univ.sup' Finset.univ_nonempty (fun ({var} : Fin {up_s}) => {body_s}))"
                )
            }
            MathExpr::IndexedUnion { var, body } => {
                let body_s = Self::render_set_expr_lean(body);
                format!("(⋃ {var}, {body_s})")
            }
            MathExpr::IndexedInter { var, body } => {
                let body_s = Self::render_set_expr_lean(body);
                format!("(⋂ {var}, {body_s})")
            }
            MathExpr::Cases(branches) => {
                if branches.len() == 2 {
                    if let (Some(cond1), _) = (&branches[0].1, &branches[1].1) {
                        let c_lean = self.render_formula_lean(cond1, None);
                        let v1 = self.render_expr_lean(&branches[0].0);
                        let v2 = self.render_expr_lean(&branches[1].0);
                        return format!("(if {c_lean} then {v1} else {v2})");
                    }
                }
                self.render_expr_lean(&branches[0].0)
            }
            MathExpr::SetComp { var, domain, pred } => {
                let p_lean = self.render_formula_lean(pred, None);
                if let Some(dom) = domain {
                    let d_lean = Self::render_set_expr_lean(dom);
                    format!("{{ {var} | {var} ∈ {d_lean} ∧ {p_lean} }}")
                } else {
                    format!("{{ {var} | {p_lean} }}")
                }
            }
        }
    }

    fn render_set_expr_lean(e: &MathExpr) -> String {
        match e {
            MathExpr::Ident(s) => s.clone(),
            MathExpr::EmptySet => "∅".to_string(),
            MathExpr::Subscript(base, idx) => {
                format!(
                    "({} {})",
                    Self::render_set_expr_lean(base),
                    Self::render_index_expr(idx)
                )
            }
            MathExpr::IndexedUnion { var, body } => {
                format!("(⋃ {var}, {})", Self::render_set_expr_lean(body))
            }
            MathExpr::IndexedInter { var, body } => {
                format!("(⋂ {var}, {})", Self::render_set_expr_lean(body))
            }
            MathExpr::Bin(op, a, b) => {
                let la = Self::render_set_expr_lean(a);
                let lb = Self::render_set_expr_lean(b);
                match op {
                    BinOp::Union => format!("({la} ∪ {lb})"),
                    BinOp::Inter => format!("({la} ∩ {lb})"),
                    BinOp::Diff => format!("({la} \\ {lb})"),
                    BinOp::SymDiff => format!("(symmDiff {la} {lb})"),
                    _ => format!("({la})"),
                }
            }
            _ => "∅".to_string(),
        }
    }

    fn render_nat_expr(e: &MathExpr) -> String {
        match e {
            MathExpr::Number(n) => n.to_string(),
            MathExpr::Ident(s) => s.clone(),
            _ => "n".to_string(),
        }
    }

    fn render_index_expr(e: &MathExpr) -> String {
        match e {
            MathExpr::Ident(s) => s.clone(),
            MathExpr::Number(n) => n.to_string(),
            _ => "k".to_string(),
        }
    }

    fn render_formula_lean(&self, f: &MathFormula, fn_rename: Option<(&str, &str)>) -> String {
        match f {
            MathFormula::Rel(op, a, b) => {
                let is_elem_mem =
                    matches!(op, RelOp::Mem | RelOp::NotMem | RelOp::Ni | RelOp::NotNi);
                let is_set_eq_or_sub = !is_elem_mem
                    && (self.set_universe_mode
                        || matches!(op, RelOp::Subset | RelOp::ProperSubset | RelOp::DeclaredSubset | RelOp::Supset)
                        || matches!(
                            a,
                            MathExpr::EmptySet
                                | MathExpr::IndexedUnion { .. }
                                | MathExpr::IndexedInter { .. }
                                | MathExpr::Bin(
                                    BinOp::Union | BinOp::Inter | BinOp::Diff | BinOp::SymDiff,
                                    _,
                                    _
                                )
                        )
                        || matches!(
                            b,
                            MathExpr::EmptySet
                                | MathExpr::IndexedUnion { .. }
                                | MathExpr::IndexedInter { .. }
                                | MathExpr::Bin(
                                    BinOp::Union | BinOp::Inter | BinOp::Diff | BinOp::SymDiff,
                                    _,
                                    _
                                )
                        ));

                let render_side = |expr: &MathExpr, as_set: bool| -> String {
                    if as_set {
                        Self::render_set_expr_lean(expr)
                    } else if let (Some((from_fn, to_fn)), MathExpr::App(head, args)) =
                        (fn_rename, expr)
                    {
                        if head == from_fn {
                            let ss: Vec<_> =
                                args.iter().map(|x| self.render_expr_lean(x)).collect();
                            return format!("({to_fn} {})", ss.join(" "));
                        }
                        self.render_expr_lean(expr)
                    } else if matches!(expr, MathExpr::Number(0)) {
                        "0".to_string()
                    } else {
                        self.render_expr_lean(expr)
                    }
                };

                let (la, lb) = match op {
                    RelOp::Mem | RelOp::NotMem => (render_side(a, false), render_side(b, true)),
                    RelOp::Ni | RelOp::NotNi => (render_side(a, true), render_side(b, false)),
                    _ => (
                        render_side(a, is_set_eq_or_sub),
                        render_side(b, is_set_eq_or_sub),
                    ),
                };
                match op {
                    RelOp::Eq => format!("{la} = {lb}"),
                    RelOp::Ne => format!("{la} ≠ {lb}"),
                    RelOp::Lt => format!("{la} < {lb}"),
                    RelOp::Le => format!("{la} ≤ {lb}"),
                    RelOp::Gt => format!("{la} > {lb}"),
                    RelOp::Ge => format!("{la} ≥ {lb}"),
                    RelOp::Dvd => format!("{la} ∣ {lb}"),
                    RelOp::Mem => format!("{la} ∈ {lb}"),
                    RelOp::NotMem => format!("{la} ∉ {lb}"),
                    RelOp::Ni => format!("{lb} ∈ {la}"),
                    RelOp::NotNi => format!("{lb} ∉ {la}"),
                    RelOp::Subset => format!("{la} ⊆ {lb}"),
                    RelOp::DeclaredSubset => match &self.subset_notation {
                        Some(name) => format!("({name} {la} {lb})"),
                        None => format!("{la} ⊂ {lb}"),
                    },
                    RelOp::ProperSubset => format!("{la} ⊂ {lb}"),
                    RelOp::Supset => format!("{lb} ⊆ {la}"),
                }
            }
            MathFormula::Chain(links) => {
                let parts: Vec<_> = links
                    .iter()
                    .map(|(op, a, b)| {
                        self.render_formula_lean(
                            &MathFormula::Rel(*op, a.clone(), b.clone()),
                            fn_rename,
                        )
                    })
                    .collect();
                parts.join(" ∧ ")
            }
            MathFormula::Not(inner) => {
                format!("¬ ({})", self.render_formula_lean(inner, fn_rename))
            }
            MathFormula::And(a, b) => format!(
                "({}) ∧ ({})",
                self.render_formula_lean(a, fn_rename),
                self.render_formula_lean(b, fn_rename)
            ),
            MathFormula::Or(a, b) => format!(
                "({}) ∨ ({})",
                self.render_formula_lean(a, fn_rename),
                self.render_formula_lean(b, fn_rename)
            ),
            MathFormula::Imp(a, b) => format!(
                "({}) → ({})",
                self.render_formula_lean(a, fn_rename),
                self.render_formula_lean(b, fn_rename)
            ),
            MathFormula::Iff(a, b) => format!(
                "({}) ↔ ({})",
                self.render_formula_lean(a, fn_rename),
                self.render_formula_lean(b, fn_rename)
            ),
        }
    }

    fn render_formula_comment(f: &MathFormula) -> String {
        format!("{f:?}")
    }
}

fn relation_key(np: &NounPhrase) -> String {
    np.adjectives.iter().chain([&np.head_lemma]).cloned().collect::<Vec<_>>().join(" ")
}

fn capitalize(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        Some(first) => format!("{}{}", first.to_uppercase(), chars.as_str()),
        None => String::new(),
    }
}

enum SetDefKind {
    BinaryOp,
    IndexedFamily,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::Parser;

    #[test]
    fn document_notation_and_modifiers_follow_the_definition() {
        let src = r#"
Множества мы будем обозначать прописными буквами $P, Q$.
Если $y \in P \implies y \in Q$, то мы называем $P$ подмножеством множества $Q$ и пишем $P \subset Q$.
Теорема. $P ⊂ P$.
Подмножества некоторого множества, отличные от него самого, называются собственными.
"#;
        let mut p = Parser::new(src).unwrap();
        let doc = p.parse_document().unwrap();
        let output = Elaborator::new(&p.env).elaborate_document(&doc, "").unwrap().lean_source;
        assert!(output.contains("(P Q : Set α) : Prop := ∀ y : α, (y ∈ P) → (y ∈ Q)"));
        assert!(output.contains(" : («ЯвляетсяПодмножеством» P P) :="));
        assert!(output.contains(" := «ЯвляетсяПодмножеством» A X ∧ A ≠ X\n"));
        use crate::lexer::parse_math_span;
        for raw in ["P ⊂ Q", r"P \subset Q", r"P \subsetneq Q", "P ⊊ Q"] {
            assert!(matches!(parse_math_span(raw).unwrap(),
                MathNode::Formula(MathFormula::Rel(RelOp::ProperSubset, _, _))));
        }
        assert!(matches!(parse_math_span("P ⊆ Q").unwrap(),
            MathNode::Formula(MathFormula::Rel(RelOp::Subset, _, _))));
    }

    #[test]
    fn elaborates_page54_and_rejects_false_metric_with_counterexample() {
        let src = r#"
Определение. Метрическим пространством называется пара $(X, \rho)$, состоящая из некоторого множества (пространства) $X$ элементов (точек) и расстояния, т. е. однозначной, неотрицательной, действительной функции $\rho(x, y)$, определенной для любых $x$ и $y$ из $X$ и подчиненной следующим трем аксиомам:
1) $\rho(x, y) = 0$ тогда и только тогда, когда $x = y$,
2) $\rho(x, y) = \rho(y, x)$ (аксиома симметрии),
3) $\rho(x, z) \leqslant \rho(x, y) + \rho(y, z)$ (аксиома треугольника).

В случаях, когда недоразумения исключены, мы будем зачастую обозначать метрическое пространство тем же символом, что и сам запас точек $X$.

Пример Дискретное. Положив для элементов произвольного множества $X$ $\rho(x, y) = \cases{ 0, если x = y ; 1, если x \neq y }$, мы получим, очевидно, метрическое пространство. Его можно назвать пространством изолированных точек.
"#;
        let mut p = Parser::new(src).unwrap();
        let doc = p.parse_document().unwrap();
        let mut elab = Elaborator::new(&p.env);
        let res = elab.elaborate_document(&doc, "Test").unwrap();
        assert!(res.lean_source.contains("set_option autoImplicit false"));
        assert!(res
            .lean_source
            .contains("«аксиома_треугольника» : ∀ (x y z : X),"));
        assert!(res
            .lean_source
            .contains("abbrev KolmogorovMetricSpace.toMathlibMetricSpace"));
        assert!(res
            .lean_source
            .contains("def «пространство_изолированных_точек»"));

        let bad_src = r#"
Пример Ложный. Множество действительных чисел с расстоянием $\rho(x, y) = (x - y)^2$ образует метрическое пространство $\mathbb{R}^1$.
"#;
        let mut p2 = Parser::new(bad_src).unwrap();
        let doc2 = p2.parse_document().unwrap();
        let mut elab2 = Elaborator::new(&p2.env);
        let err = elab2.elaborate_document(&doc2, "Bad").unwrap_err();
        assert!(
            err.contains("Опровергающий пример для аксиомы треугольника"),
            "got: {err}"
        );
    }
}
