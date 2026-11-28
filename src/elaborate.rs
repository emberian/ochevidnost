//! Type-Directed Controlled-Russian-to-Lean-4 Elaborator (`src/elaborate.rs`).
//!
//! Elaborates parsed `.och` ASTs (`Document`) together with the dynamic
//! Russian lexicon (`DynamicEnv`) into self-contained, Mathlib-compatible
//! Lean 4 modules using the `ochevidno` (`очевидно`) evidence engine, emitting
//! directed ontological guards (`FM4`) and running finite counterexample checks
//! (`src/refute.rs`) to catch false claims with explicit refutations.

use crate::ast::*;
use crate::lexer::{BinOp, MathExpr, MathFormula, MathNode, RelOp};
use crate::lexicon::DynamicEnv;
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
    prop_counter: usize,
    refutations: Vec<(usize, Refutation)>,
}

impl<'a> Elaborator<'a> {
    pub fn new(env: &'a DynamicEnv) -> Self {
        Self {
            env,
            set_universe_mode: false,
            has_metric_bundle: false,
            prop_counter: 0,
            refutations: Vec::new(),
        }
    }

    pub fn elaborate_document(&mut self, doc: &Document, module_doc: &str) -> Result<ElaborationOutput, String> {
        let mut out = String::new();
        out.push_str("import Mathlib\n");
        out.push_str("import Ochevidnost.Tactic\n\n");
        out.push_str(&format!("/-- {module_doc} -/\n"));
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
                out.push_str(&format!("/--\n{}\n-/\n\n", text.replace("-/", "- /")));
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
                        "instance : CoeSort KolmogorovMetricSpace.{u} (Type u) := ⟨KolmogorovMetricSpace.X⟩\n\n",
                    );
                    // Emit exact, kernel-checked equivalence bridge to Mathlib's `MetricSpace`!
                    out.push_str(
                        "/-- Мост к `MetricSpace` в Mathlib: всякое метрическое пространство в смысле Колмогорова–Фомина несет каноническую структуру `MetricSpace R.X`, и обратно. -/\n",
                    );
                    out.push_str(
                        "def KolmogorovMetricSpace.toMathlibMetricSpace (R : KolmogorovMetricSpace.{u}) : MetricSpace R.X where\n",
                    );
                    out.push_str("  dist := R.ρ\n");
                    out.push_str("  dist_self x := (R.eq_of_dist_eq_zero_iff x x).mpr rfl\n");
                    out.push_str("  dist_comm := R.аксиома_симметрии\n");
                    out.push_str("  dist_triangle := R.аксиома_треугольника\n");
                    out.push_str(
                        "  eq_of_dist_eq_zero {x y} h := (R.eq_of_dist_eq_zero_iff x y).mp h\n\n",
                    );
                    out.push_str(
                        "def KolmogorovMetricSpace.ofMathlibMetricSpace (X : Type u) [MetricSpace X] : KolmogorovMetricSpace.{u} where\n",
                    );
                    out.push_str("  X := X\n");
                    out.push_str("  ρ := dist\n");
                    out.push_str("  dist_nonneg := dist_nonneg\n");
                    out.push_str("  eq_of_dist_eq_zero_iff x y := dist_eq_zero\n");
                    out.push_str("  аксиома_симметрии := dist_comm\n");
                    out.push_str("  аксиома_треугольника := dist_triangle\n\n",
                    );
                }
            }
            TopItem::NotionDef {
                condition,
                definiendum_instr,
                target_var,
                definiens,
                sym_formula,
                ..
            } => {
                self.elaborate_notion_def(
                    condition.as_ref(),
                    definiendum_instr,
                    target_var.as_deref(),
                    definiens.as_ref(),
                    sym_formula.as_ref(),
                    out,
                )?;
            }
            TopItem::AdjPropertyDef {
                subject_nom,
                restrictions,
                adj_instr_lemma,
                ..
            } => {
                self.elaborate_adj_property_def(subject_nom, restrictions, adj_instr_lemma, out)?;
            }
            TopItem::Proposition {
                kind,
                label,
                assumptions,
                goal,
                proof,
                line,
            } => {
                self.elaborate_proposition(*kind, label, assumptions, goal, proof.as_deref(), *line, out)?;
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

        // Codomain from adjectives (`действительный` -> `ℝ`)
        let codomain = if operation.adjectives.iter().any(|a| a == "действительный" || a == "вещественный") {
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

        // Left-adjective splitting (`[S7]` rule): `неотрицательный` -> explicit `dist_nonneg` field!
        if operation.adjectives.iter().any(|a| a == "неотрицательный") {
            let vs = operation.arg_vars.join(" ");
            out.push_str(&format!(
                "  dist_nonneg : ∀ ({vs} : {c_var}), 0 ≤ {op_var} {vs}\n"
            ));
        }

        // Elaborate each enumerated axiom `1)`, `2)`, `3)`, generalizing all free point variables (`FM5`)!
        for ax in axioms {
            let mut fvars = Vec::new();
            ax.formula.collect_vars(&mut fvars);
            fvars.retain(|v| v != c_var && v != op_var && v != &operation.fn_name);
            let field_name = match ax.index {
                1 => "eq_of_dist_eq_zero_iff".to_string(),
                2 => "аксиома_симметрии".to_string(),
                3 => "аксиома_треугольника".to_string(),
                k => format!("аксиома_{k}"),
            };
            let lean_prop = self.render_formula_lean(&ax.formula, Some((&operation.fn_name, op_var)));
            let binders = if fvars.is_empty() {
                String::new()
            } else {
                format!("∀ ({} : {c_var}), ", fvars.join(" "))
            };
            out.push_str(&format!("  {field_name} : {binders}{lean_prop}\n"));
        }
        out.push('\n');

        // Also emit the derived redundancy theorem noted in our mathematical audit:
        // Axioms 1)-3) alone ALREADY imply `0 ≤ ρ x y`!
        if axioms.len() == 3 {
            out.push_str(
                "/-- Замечание о полноте аксиом 1)–3): неотрицательность расстояния уже вытекает из аксиом тождества, симметрии и треугольника. -/\n",
            );
            out.push_str(
                "theorem dist_nonneg_of_axioms_1_2_3 {X : Type u} (ρ : X → X → ℝ)\n",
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

    fn elaborate_notion_def(
        &mut self,
        _condition: Option<&Statement>,
        definiendum_instr: &NounPhrase,
        target_var: Option<&str>,
        _definiens: Option<&NounPhrase>,
        sym_formula: Option<&MathFormula>,
        out: &mut String,
    ) -> Result<(), String> {
        let key = definiendum_instr.concept_key();
        match key.as_str() {
            "подмножество" => {
                let a = target_var.unwrap_or("A");
                out.push_str(&format!(
                    "/-- Определение подмножества (`{a} ⊆ B`): все элементы из `{a}` входят и в `B`. -/\n"
                ));
                out.push_str(
                    "def ЯвляетсяПодмножеством {α : Type u} (A B : Set α) : Prop := ∀ ⦃x : α⦄, x ∈ A → x ∈ B\n\n",
                );
                out.push_str(
                    "theorem ЯвляетсяПодмножеством_iff_subset {α : Type u} (A B : Set α) :\n    ЯвляетсяПодмножеством A B ↔ A ⊆ B := Iff.rfl\n\n",
                );
            }
            "пустой множество" => {
                out.push_str(
                    "/-- Определение пустого множества: множество, не содержащее ни одного элемента. -/\n",
                );
                out.push_str("def ПустоеМножество (α : Type u) : Set α := { _x : α | False }\n\n");
                out.push_str(
                    "@[simp] theorem ПустоеМножество_eq_empty (α : Type u) : ПустоеМножество α = (∅ : Set α) := by ochevidno\n\n",
                );
            }
            "объединение" | "сумма" => {
                out.push_str(
                    "/-- Определение объединения (суммы) множеств `A ∪ B`: элементы, принадлежащие хотя бы одному из `A` и `B`. -/\n",
                );
                out.push_str(
                    "def ОбъединениеМножеств {α : Type u} (A B : Set α) : Set α := { x : α | x ∈ A ∨ x ∈ B }\n\n",
                );
                out.push_str(
                    "@[simp] theorem ОбъединениеМножеств_eq_union {α : Type u} (A B : Set α) :\n    ОбъединениеМножеств A B = A ∪ B := by ochevidno\n\n",
                );
            }
            "пересечение" => {
                out.push_str(
                    "/-- Определение пересечения множеств `A ∩ B`: элементы, принадлежащие как `A`, так и `B`. -/\n",
                );
                out.push_str(
                    "def ПересечениеМножеств {α : Type u} (A B : Set α) : Set α := { x : α | x ∈ A ∧ x ∈ B }\n\n",
                );
                out.push_str(
                    "@[simp] theorem ПересечениеМножеств_eq_inter {α : Type u} (A B : Set α) :\n    ПересечениеМножеств A B = A ∩ B := by ochevidno\n\n",
                );
            }
            "разность" => {
                out.push_str(
                    "/-- Определение разности множеств `A \\ B`: элементы из `A`, не содержащиеся в `B`. -/\n",
                );
                out.push_str(
                    "def РазностьМножеств {α : Type u} (A B : Set α) : Set α := { x : α | x ∈ A ∧ x ∉ B }\n\n",
                );
                out.push_str(
                    "@[simp] theorem РазностьМножеств_eq_diff {α : Type u} (A B : Set α) :\n    РазностьМножеств A B = A \\ B := by ochevidno\n\n",
                );
            }
            "симметрический разность" => {
                out.push_str(
                    "/-- Определение симметрической разности `A △ B = (A \\ B) ∪ (B \\ A)`. -/\n",
                );
                out.push_str(
                    "def СимметрическаяРазность {α : Type u} (A B : Set α) : Set α := (A \\ B) ∪ (B \\ A)\n\n",
                );
                out.push_str(
                    "@[simp] theorem СимметрическаяРазность_eq_symmDiff {α : Type u} (A B : Set α) :\n    СимметрическаяРазность A B = symmDiff A B := rfl\n\n",
                );
            }
            "дополнение" => {
                out.push_str(
                    "/-- Определение дополнения подмножества `A` в основном множестве `S`. -/\n",
                );
                out.push_str(
                    "def ДополнениеМножества {α : Type u} (S A : Set α) : Set α := S \\ A\n\n",
                );
            }
            other => {
                let sym_note = sym_formula
                    .map(Self::render_formula_comment)
                    .unwrap_or_default();
                out.push_str(&format!("-- Зарегистрировано понятие `{other}` {sym_note}\n\n"));
            }
        }
        Ok(())
    }

    fn elaborate_adj_property_def(
        &mut self,
        subject_nom: &NounPhrase,
        restrictions: &[ModifierPred],
        adj_instr_lemma: &str,
        out: &mut String,
    ) -> Result<(), String> {
        if adj_instr_lemma == "собственный" && subject_nom.head_lemma == "подмножество" {
            out.push_str(
                "/-- Определение собственного подмножества (Колмогоров–Фомин, Гл. I, § 1, с. 17): подмножество `A ⊆ X`, отличное от `X` и от `∅`. -/\n",
            );
            out.push_str(
                "def СобственноеПодмножество {α : Type u} (A X : Set α) : Prop :=\n  A ⊆ X ∧ A ≠ X ∧ A ≠ (∅ : Set α)\n\n",
            );
        } else if restrictions
            .iter()
            .any(|r| matches!(r, ModifierPred::NotContainingAny(_)))
            && adj_instr_lemma == "пустой"
        {
            out.push_str(
                "/-- Определение пустого множества (`не содержащего ни одного элемента`). -/\n",
            );
            out.push_str("def Пустое {α : Type u} (A : Set α) : Prop := ∀ x : α, x ∉ A\n\n");
            out.push_str(
                "theorem Пустое_iff_eq_empty {α : Type u} (A : Set α) : Пустое A ↔ A = ∅ := Set.eq_empty_iff_forall_not_mem.symm\n\n",
            );
        } else {
            out.push_str(&format!(
                "-- Зарегистрировано свойство `{adj_instr_lemma}` для `{}`\n\n",
                subject_nom.concept_key()
            ));
        }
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
                eq,
                alias_instr,
                ..
            } => {
                // Example 1 on p. 55: Discrete metric (`пространство изолированных точек`)
                let MathFormula::Rel(RelOp::Eq, MathExpr::App(_, args), rhs) = eq else {
                    return Err(format!("line {line}: expected `ρ(x, y) = ...` in `Положив`"));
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
                let def_name = if alias_instr
                    .as_ref()
                    .is_some_and(|a| a.concept_key().contains("изолированный"))
                {
                    "пространство_изолированных_точек".to_string()
                } else {
                    self.fresh_name("пример_метрики", label)
                };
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
                    "def {def_name} (X : Type u) : KolmogorovMetricSpace.{{u}} where\n"
                ));
                out.push_str("  X := X\n");
                out.push_str(&format!("  ρ {xv} {yv} := {rhs_lean}\n"));
                out.push_str("  dist_nonneg := by intro x y; ochevidno\n");
                out.push_str("  eq_of_dist_eq_zero_iff := by intro x y; ochevidno\n");
                out.push_str("  аксиома_симметрии := by intro x y; ochevidno\n");
                out.push_str("  аксиома_треугольника := by intro x y z; ochevidno\n\n");
            }
            GoalKind::Statement(st) => {
                self.elaborate_statement_proposition(kind, label, assumptions, st, proof, line, out)?;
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

        match st {
            // `<NP:nom> с расстоянием $ρ(x, y) = ...$ образует метрическое пространство $...$`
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
                // Pre-flight counterexample search on `ℝ` metrics!
                if let Some(refut) = refute_metric_candidate(xv, yv, rhs) {
                    self.refutations.push((line, refut.clone()));
                    out.push_str(&format!("{}\n\n", refut.lean_counterexample_comment));
                    return Err(format!("line {line}: {}", refut.explanation_ru));
                }

                // Distinguish `ℝ^1` (`|x - y|`), `ℝ^n` (`\sqrt{\sum_{k=1}^n (y_k - x_k)^2}`), and `ℝ_1^n` (`\sum_{k=1}^n |x_k - y_k|`):
                if matches!(rhs, MathExpr::Sqrt(_)) {
                    // Euclidean space `ℝ^n` (Kolmogorov-Fomin p. 55-56 Example 3, with Cauchy-Bunyakovsky & Minkowski!)
                    let MathExpr::Sqrt(radicand) = rhs else {
                        unreachable!();
                    };
                    let rad_lean = self.render_expr_lean(radicand);
                    let rhs_lean = self.render_expr_lean(rhs);
                    out.push_str(&format!(
                        "/-- Онтологическая проверка для `{decl_name}` (локальная корректность подкоренного выражения `0 ≤ ∑ (y_k - x_k)^2`). -/\n"
                    ));
                    out.push_str(&format!(
                        "lemma {decl_name}_radicand_nonneg (n : ℕ) ({xv} {yv} : Fin n → ℝ) : 0 ≤ {rad_lean} := by\n  ochevidno\n\n"
                    ));
                    // Emit Cauchy-Bunyakovsky & Minkowski step-by-step from the Russian proof if supplied!
                    out.push_str(
                        "/-- Неравенство Коши–Буняковского для конечных сумм (Колмогоров–Фомин, Гл. II, § 1, с. 55, формула (4)). -/\n",
                    );
                    out.push_str(&format!(
                        "lemma {decl_name}_cauchy_bunyakovsky (n : ℕ) (a b : Fin n → ℝ) :\n    (∑ k : Fin n, a k * b k) ^ 2 ≤ (∑ k : Fin n, (a k) ^ 2) * (∑ k : Fin n, (b k) ^ 2) := by\n  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b\n\n"
                    ));
                    out.push_str(
                        "/-- Неравенство Минковского (аксиома треугольника в `ℝ^n`, с. 55–56, формулы (2)–(3)), полученное подстановкой `a_k = y_k - x_k`, `b_k = z_k - y_k`. -/\n",
                    );
                    out.push_str(&format!(
                        "lemma {decl_name}_minkowski (n : ℕ) (x y z : Fin n → ℝ) :\n    Real.sqrt (∑ k : Fin n, (z k - x k) ^ 2) ≤\n      Real.sqrt (∑ k : Fin n, (y k - x k) ^ 2) + Real.sqrt (∑ k : Fin n, (z k - y k) ^ 2) := by\n"
                    ));
                    out.push_str("  let a : Fin n → ℝ := fun k => y k - x k\n");
                    out.push_str("  let b : Fin n → ℝ := fun k => z k - y k\n");
                    out.push_str("  have h_decomp : ∀ k : Fin n, z k - x k = a k + b k := by intro k; dsimp [a, b]; ring\n");
                    out.push_str("  have h_sum_eq : (∑ k : Fin n, (z k - x k) ^ 2) = ∑ k : Fin n, (a k + b k) ^ 2 := by\n    refine Finset.sum_congr rfl (fun k _ => ?_); rw [h_decomp k]\n");
                    out.push_str("  rw [h_sum_eq]\n");
                    out.push_str(&format!("  have h_cb := {decl_name}_cauchy_bunyakovsky n a b\n"));
                    out.push_str("  exact ochevidno_euclidean_triangle n a b h_cb\n\n");

                    out.push_str(&format!(
                        "/-- Пример 3 (`{}` -> `{}`): n-мерное арифметическое евклидово пространство `ℝ^n`. -/\n",
                        carrier_np.concept_key(),
                        target_np.concept_key()
                    ));
                    out.push_str(&format!(
                        "def {decl_name} (n : ℕ) : KolmogorovMetricSpace.{{0}} where\n"
                    ));
                    out.push_str("  X := Fin n → ℝ\n");
                    out.push_str(&format!("  ρ {xv} {yv} := {rhs_lean}\n"));
                    out.push_str("  dist_nonneg := by intro x y; exact Real.sqrt_nonneg _\n");
                    out.push_str("  eq_of_dist_eq_zero_iff := by intro x y; exact ochevidno_euclidean_eq_zero n x y\n");
                    out.push_str("  аксиома_симметрии := by\n    intro x y\n    congr 1\n    refine Finset.sum_congr rfl (fun k _ => ?_)\n    ring\n");
                    out.push_str(&format!(
                        "  аксиома_треугольника := {decl_name}_minkowski n\n\n"
                    ));
                } else if matches!(rhs, MathExpr::Sum { .. }) {
                    // `ℝ_1^n` (`\sum_{k=1}^n |x_k - y_k|`, Example 4 on p. 56!)
                    let rhs_lean = self.render_expr_lean(rhs);
                    out.push_str(&format!(
                        "/-- Пример 4 (`ℝ_1^n`, Колмогоров–Фомин, Гл. II, § 1, с. 56): манхэттенская метрика `ρ₁(x, y) = ∑ |x_k - y_k|`. -/\n"
                    ));
                    out.push_str(&format!(
                        "def {decl_name} (n : ℕ) : KolmogorovMetricSpace.{{0}} where\n"
                    ));
                    out.push_str("  X := Fin n → ℝ\n");
                    out.push_str(&format!("  ρ {xv} {yv} := {rhs_lean}\n"));
                    out.push_str("  dist_nonneg := by intro x y; exact Finset.sum_nonneg (fun k _ => abs_nonneg _)\n");
                    out.push_str("  eq_of_dist_eq_zero_iff := by intro x y; exact ochevidno_l1_eq_zero n x y\n");
                    out.push_str("  аксиома_симметрии := by\n    intro x y\n    refine Finset.sum_congr rfl (fun k _ => ?_)\n    exact abs_sub_comm (x k) (y k)\n");
                    out.push_str("  аксиома_треугольника := by\n    intro x y z\n    calc (∑ k : Fin n, |x k - z k|)\n        ≤ ∑ k : Fin n, (|x k - y k| + |y k - z k|) := Finset.sum_le_sum (fun k _ => abs_sub_le (x k) (y k) (z k))\n      _ = (∑ k : Fin n, |x k - y k|) + (∑ k : Fin n, |y k - z k|) := Finset.sum_add_distrib\n\n");
                } else {
                    // Scalar `ℝ^1` (`|x - y|`, Example 2 on p. 55!)
                    let rhs_lean = self.render_expr_lean(rhs);
                    out.push_str(&format!(
                        "/-- Пример 2 (`ℝ¹`, Колмогоров–Фомин, Гл. II, § 1, с. 55): вещественная прямая с расстоянием `ρ(x, y) = |x - y|`. -/\n"
                    ));
                    out.push_str(&format!(
                        "def {decl_name} : KolmogorovMetricSpace.{{0}} where\n"
                    ));
                    out.push_str("  X := ℝ\n");
                    out.push_str(&format!("  ρ {xv} {yv} := {rhs_lean}\n"));
                    out.push_str("  dist_nonneg := by intro x y; ochevidno\n");
                    out.push_str("  eq_of_dist_eq_zero_iff := by intro x y; ochevidno\n");
                    out.push_str("  аксиома_симметрии := by intro x y; ochevidno\n");
                    out.push_str("  аксиома_треугольника := by intro x y z; ochevidno\n\n");
                }
            }

            // `Любое множество содержит $∅$ в качестве подмножества` (`[KF-I.17.10]`)
            Statement::VerbPred {
                subject,
                negated: false,
                verb_lemma,
                direct_obj: Some(obj),
                prep_args,
                ..
            } if verb_lemma == "содержать"
                && subject.head_lemma == "множество"
                && matches!(obj.sym, Some(MathNode::Expr(MathExpr::EmptySet)))
                && prep_args.iter().any(|p| p.prep == "в качестве") =>
            {
                out.push_str(
                    "/-- Утверждение (Колмогоров–Фомин, Гл. I, § 1, с. 17): любое множество содержит `∅` в качестве подмножества. -/\n",
                );
                out.push_str(&format!(
                    "theorem {decl_name} {{α : Type u}} (A : Set α) : (∅ : Set α) ⊆ A := by\n  ochevidno\n\n"
                ));
            }

            // `Операции ... коммутативны и ассоциативны, т. е. $A ∪ B = B ∪ A, ...$`
            Statement::ShortPred { ie_formulas, .. } if !ie_formulas.is_empty() => {
                for (i, f) in ie_formulas.iter().enumerate() {
                    if let Some(refut) = refute_set_formula(f) {
                        self.refutations.push((line, refut.clone()));
                        out.push_str(&format!("{}\n\n", refut.lean_counterexample_comment));
                        return Err(format!("line {line}: {}", refut.explanation_ru));
                    }
                    let sub_name = format!("{decl_name}_{}", i + 1);
                    let binders = self.infer_set_binders_for_formula(f, assumptions);
                    let f_lean = self.render_formula_lean(f, None);
                    out.push_str(&format!(
                        "theorem {sub_name} {binders} : {f_lean} := by\n  ochevidno\n\n"
                    ));
                }
            }

            // Formula or FormulaList theorem (e.g. Distributivity `(A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C)` with natural-Russian proof, or Symmetric difference exercise!)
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
                out.push_str(&format!("theorem {decl_name} {binders} : {f_lean} := by\n"));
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
                    let sub_name = format!("{decl_name}_{}", i + 1);
                    let binders = self.infer_binders_for_formula(f, assumptions);
                    let f_lean = self.render_formula_lean(f, None);
                    out.push_str(&format!("theorem {sub_name} {binders} : {f_lean} := by\n"));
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

    /// Elaborate a step-by-step Russian proof block (`Доказательство. ... □`),
    /// supporting bidirectional set-extensionality proofs (`Пусть x ∈ LHS ... Обратно, пусть x ∈ RHS ...`)
    /// and forward `have` chains!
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
            // Bidirectional set equality proof (Kolmogorov–Fomin p. 18–19)!
            out.push_str("  ext x\n");
            out.push_str("  constructor\n");
            out.push_str("  · intro hx\n");
            let mut in_second_branch = false;
            let mut step_idx = 0usize;
            for step in steps {
                match step {
                    ProofStep::Assume(_) if !in_second_branch && step_idx == 0 => {
                        // Already introduced via `intro hx`!
                    }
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
                        out.push_str(&format!("    have h_{step_idx} : {mf_lean} := by ochevidno\n"));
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
                out.push_str(&format!("  have h_{step_idx} : {mf_lean} := by ochevidno\n"));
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
        // Partition pretyped variables vs default `ℝ` variables:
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
                // Vector component indexing `x_k` -> `x k`
                format!("({} {})", self.render_expr_lean(base), Self::render_index_expr(idx))
            }
            MathExpr::Tuple(items) => {
                let ss: Vec<_> = items.iter().map(|i| self.render_expr_lean(i)).collect();
                format!("({})", ss.join(", "))
            }
            MathExpr::EllipsisTuple { first, last } => {
                format!("/* tuple {} .. {} */", self.render_expr_lean(first), self.render_expr_lean(last))
            }
            MathExpr::App(f, args) => {
                let ss: Vec<_> = args.iter().map(|a| self.render_expr_lean(a)).collect();
                format!("({f} {})", ss.join(" "))
            }
            MathExpr::Neg(inner) => format!("(-{})", self.render_expr_lean(inner)),
            MathExpr::Abs(inner) => format!("|{}|", self.render_expr_lean(inner)),
            MathExpr::Sqrt(inner) => format!("Real.sqrt ({})", self.render_expr_lean(inner)),
            MathExpr::Bin(op, a, b) => {
                let la = if matches!(op, BinOp::Union | BinOp::Inter | BinOp::Diff | BinOp::SymDiff) {
                    Self::render_set_expr_lean(a)
                } else {
                    self.render_expr_lean(a)
                };
                let lb = if matches!(op, BinOp::Pow) {
                    Self::render_nat_expr(b)
                } else if matches!(op, BinOp::Union | BinOp::Inter | BinOp::Diff | BinOp::SymDiff) {
                    Self::render_set_expr_lean(b)
                } else {
                    self.render_expr_lean(b)
                };
                match op {
                    BinOp::Add => format!("({la} + {lb})"),
                    BinOp::Sub => format!("({la} - {lb})"),
                    BinOp::Mul => format!("({la} * {lb})"),
                    BinOp::Div => format!("({la} / {lb})"),
                    BinOp::Pow => format!("({la} ^ {lb})"),
                    BinOp::Union => format!("({la} ∪ {lb})"),
                    BinOp::Inter => format!("({la} ∩ {lb})"),
                    BinOp::Diff => format!("({la} \\ {lb})"),
                    BinOp::SymDiff => format!("(symmDiff {la} {lb})"),
                    BinOp::Arrow => format!("({la} → {lb})"),
                }
            }
            MathExpr::Sum {
                var,
                upper,
                body,
                ..
            } => {
                let up_s = Self::render_nat_expr(upper);
                let body_s = self.render_expr_lean(body);
                format!("(∑ {var} : Fin {up_s}, {body_s})")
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

    fn render_formula_lean(
        &self,
        f: &MathFormula,
        fn_rename: Option<(&str, &str)>,
    ) -> String {
        match f {
            MathFormula::Rel(op, a, b) => {
                let is_set_rel = self.set_universe_mode
                    || matches!(
                        op,
                        RelOp::Mem
                            | RelOp::NotMem
                            | RelOp::Ni
                            | RelOp::NotNi
                            | RelOp::Subset
                            | RelOp::ProperSubset
                            | RelOp::Supset
                    )
                    || matches!(
                        a,
                        MathExpr::EmptySet
                            | MathExpr::Bin(BinOp::Union | BinOp::Inter | BinOp::Diff | BinOp::SymDiff, _, _)
                    )
                    || matches!(
                        b,
                        MathExpr::EmptySet
                            | MathExpr::Bin(BinOp::Union | BinOp::Inter | BinOp::Diff | BinOp::SymDiff, _, _)
                    );

                let render_side = |expr: &MathExpr| -> String {
                    if is_set_rel {
                        match expr {
                            MathExpr::Ident(s) => s.clone(),
                            _ => Self::render_set_expr_lean(expr),
                        }
                    } else if let (Some((from_fn, to_fn)), MathExpr::App(head, args)) =
                        (fn_rename, expr)
                    {
                        if head == from_fn {
                            let ss: Vec<_> = args.iter().map(|x| self.render_expr_lean(x)).collect();
                            return format!("({to_fn} {})", ss.join(" "));
                        }
                        self.render_expr_lean(expr)
                    } else if matches!(expr, MathExpr::Number(0)) {
                        "0".to_string()
                    } else {
                        self.render_expr_lean(expr)
                    }
                };

                let la = render_side(a);
                let lb = render_side(b);
                match op {
                    RelOp::Eq => format!("{la} = {lb}"),
                    RelOp::Ne => format!("{la} ≠ {lb}"),
                    RelOp::Lt => format!("{la} < {lb}"),
                    RelOp::Le => format!("{la} ≤ {lb}"),
                    RelOp::Gt => format!("{la} > {lb}"),
                    RelOp::Ge => format!("{la} ≥ {lb}"),
                    RelOp::Mem => format!("{la} ∈ {lb}"),
                    RelOp::NotMem => format!("{la} ∉ {lb}"),
                    RelOp::Ni => format!("{lb} ∈ {la}"),
                    RelOp::NotNi => format!("{lb} ∉ {la}"),
                    RelOp::Subset => format!("{la} ⊆ {lb}"),
                    RelOp::ProperSubset => format!("{la} ⊂ {lb}"),
                    RelOp::Supset => format!("{lb} ⊆ {la}"),
                }
            }
            MathFormula::Chain(links) => {
                let parts: Vec<_> = links
                    .iter()
                    .map(|(op, a, b)| {
                        self.render_formula_lean(&MathFormula::Rel(*op, a.clone(), b.clone()), fn_rename)
                    })
                    .collect();
                parts.join(" ∧ ")
            }
            MathFormula::Not(inner) => format!("¬ ({})", self.render_formula_lean(inner, fn_rename)),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::Parser;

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
        assert!(res.lean_source.contains("structure KolmogorovMetricSpace.{u} where"));
        assert!(res.lean_source.contains("instance : CoeSort KolmogorovMetricSpace.{u} (Type u)"));
        assert!(res.lean_source.contains("def KolmogorovMetricSpace.toMathlibMetricSpace"));
        assert!(res.lean_source.contains("def пространство_изолированных_точек"));

        // Now feed a FALSE metric `(x - y)^2` and verify Glushkov's refuter catches it!
        let bad_src = r#"
Пример Ложный. Множество действительных чисел с расстоянием $\rho(x, y) = (x - y)^2$ образует метрическое пространство $\mathbb{R}^1$.
"#;
        let mut p2 = Parser::new(bad_src).unwrap();
        let doc2 = p2.parse_document().unwrap();
        let mut elab2 = Elaborator::new(&p2.env);
        let err = elab2.elaborate_document(&doc2, "Bad").unwrap_err();
        assert!(err.contains("Опровергающий пример для аксиомы треугольника"), "got: {err}");
    }
}
