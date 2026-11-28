import Ochevidnost.Engine
import Ochevidnost.InfoEnv.Analysis
import Ochevidnost.Refute

/-!
# Колмогоров–Фомин, глава II, § 1, с. 54–58

A proof companion to `texts/kolmogorov_fomin_ch2_s1_verbatim.och`. The printed
formulas have explicit Lean statements. Each probe retries the same goal in
the same local context at each of the four cumulative search depths.
-/

open Lean Meta Elab Tactic
open scoped BigOperators
-- A declaration can contain several independent four-depth readings.
set_option maxHeartbeats 2000000
noncomputable section
namespace Ochevidnost.KFFrontier

/-- Source of the quoted margins in the Lean diagnostics. -/
private def printedPages : String :=
  include_str ".."/".."/"texts"/"kolmogorov_fomin_ch2_s1_verbatim.och"

-- A change to the transcription calls for checking the line-to-statement alignment.
#guard hash printedPages == 18208114934577841307

/-- Keep the search and the textbook proof independent. Kernel-check successful
speculative proof terms before rolling back their metavariable assignments.
A four-character expectation pins changes in what the text requires. -/
syntax (name := frontierProbe) "frontier_probe " str ("[" "using" term,+ "]")? (" expect " str)? (" lines " num "-" num)? : tactic
elab_rules : tactic
  | `(tactic| frontier_probe $label:str $[[using $cites,*]]? $[expect $mask:str]? $[lines $lo:num - $hi:num]?) => withMainContext do
    let goal ← getMainGoal
    let citations := cites.map (·.getElems) |>.getD #[]
    let mut outcomes := ""
    let mut firstSolver := ""
    for depth in [:4] do
      let snapshot ← saveState
      setGoals [goal]
      let result ← withCurrHeartbeats <| withoutRecover <| Ochevidnost.Engine.search depth citations
      if let some (_, solver) := result then
        if firstSolver.isEmpty then firstSolver := solver
        let proof ← instantiateMVars (.mvar goal)
        unless (← getGoals).isEmpty && !proof.hasSorry && !proof.hasMVar do
          throwError "incomplete proof at {label.getString}, rung {depth}"
        -- Tactic-created hypotheses can retain assigned metavariables in their
        -- types even after the proof expression itself has been instantiated.
        let ctx ← instantiateLCtxMVars (← getLCtx)
        withLCtx ctx (← getLocalInstances) do
          checkWithKernel (← mkExpectedTypeHint proof (← instantiateMVars (← goal.getType)))
      snapshot.restore
      outcomes := outcomes ++ (if result.isSome then toString depth else "-")
    if let some expected := mask then
      unless outcomes == expected.getString do
        throwError "frontier changed at {label.getString}: expected {expected.getString}, observed {outcomes}\n{MessageData.ofGoal goal}"
    let mut margin := ""
    if let some start := lo then
      let stop := hi.get!.getNat
      let source := printedPages.splitOn "\n"
      unless 0 < start.getNat && start.getNat ≤ stop && stop ≤ source.length do
        throwError "invalid transcription span at {label.getString}"
      margin := String.intercalate "\n" <| (source.drop (start.getNat - 1)).take (stop - start.getNat + 1)
    logInfo m!"KF-PROBE {label.getString} {outcomes} | {firstSolver}\n{MessageData.ofGoal goal}\nKF-TEXT\n{margin}\nKF-END"

universe u

/-- Page 54. Nonnegativity comes from the adjective «неотрицательной». -/
structure KolmogorovMetricOn (X : Type u) where
  ρ : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ ρ x y
  eq_zero : ∀ x y, ρ x y = 0 ↔ x = y
  symm : ∀ x y, ρ x y = ρ y x
  triangle : ∀ x y z, ρ x z ≤ ρ x y + ρ y z

structure KolmogorovMetricSpace where
  X : Type u
  metric : KolmogorovMetricOn X

instance : CoeSort KolmogorovMetricSpace.{u} (Type u) := ⟨KolmogorovMetricSpace.X⟩

end Ochevidnost.KFFrontier

local allow_unused_tactic Ochevidnost.KFFrontier.frontierProbe
namespace Ochevidnost.KFFrontier

section Definition
variable {X : Type*}

-- The author stipulates these fields. These checks test exactly their types.
#check (KolmogorovMetricOn.nonneg (X := X) :
  ∀ (R : KolmogorovMetricOn X) x y, 0 ≤ R.ρ x y)
#check (KolmogorovMetricOn.eq_zero (X := X) :
  ∀ (R : KolmogorovMetricOn X) x y, R.ρ x y = 0 ↔ x = y)
#check (KolmogorovMetricOn.symm (X := X) :
  ∀ (R : KolmogorovMetricOn X) x y, R.ρ x y = R.ρ y x)
#check (KolmogorovMetricOn.triangle (X := X) :
  ∀ (R : KolmogorovMetricOn X) x y z, R.ρ x z ≤ R.ρ x y + R.ρ y z)

-- «тем же символом, что и сам „запас точек“ X».
example (R : KolmogorovMetricSpace) (x : R) : R.X := x

/-- Editorial consequence. Remove the nonnegativity field from the premises. -/
theorem nonneg_of_three_axioms (ρ : X → X → ℝ)
    (h₁ : ∀ x y, ρ x y = 0 ↔ x = y) (h₂ : ∀ x y, ρ x y = ρ y x)
    (h₃ : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) (x y : X) : 0 ≤ ρ x y := by
  frontier_probe "p54.nonneg.bare" expect "----" lines 14-17
  have hxx := (h₁ x x).mpr rfl
  have ht := h₃ x y x
  have hs := h₂ y x
  frontier_probe "p54.nonneg.expanded" expect "---3" lines 14-17
  linarith only [hxx, ht, hs]

/-- Editorial bridge. Both directions preserve the distance on the original carrier. -/
def KolmogorovMetricOn.equivMathlib (X : Type*) : KolmogorovMetricOn X ≃ MetricSpace X where
  toFun R := {
    dist := R.ρ
    dist_self := fun x => (R.eq_zero x x).mpr rfl
    dist_comm := R.symm
    dist_triangle := R.triangle
    eq_of_dist_eq_zero := fun {x y} h => (R.eq_zero x y).mp h }
  invFun M := by
    letI := M
    exact ⟨dist, fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero, dist_comm, dist_triangle⟩
  left_inv R := by cases R; rfl
  right_inv _ := MetricSpace.ext rfl

end Definition
end Ochevidnost.KFFrontier

namespace Ochevidnost.KFFrontier

/-- A presupposition can fail before a distance even has a type. Ask its
question in an empty proof state without adding an axiom to the environment. -/
elab "#frontier_question " question:tactic " for " prop:term : command =>
  Command.liftTermElabM do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let g ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars type)
    discard <| Tactic.run g.mvarId! (evalTactic question)

#frontier_question frontier_probe "p56.ex5.index" expect "----" lines 56-58 for
  ∀ n : ℕ, (Finset.univ : Finset (Fin n)).Nonempty
#frontier_question frontier_probe "p56.ex5.index.guarded" expect "--23" lines 56-58 for
  ∀ (n : ℕ) [NeZero n], (Finset.univ : Finset (Fin n)).Nonempty
#frontier_question frontier_probe "p56.ex6.domain" expect "----" lines 61-63 for
  ∀ a b : ℝ, (Set.Icc a b).Nonempty
#frontier_question frontier_probe "p56.ex6.domain.guarded" expect "----" lines 61-63 for
  ∀ a b : ℝ, a ≤ b → (Set.Icc a b).Nonempty

end Ochevidnost.KFFrontier
namespace Ochevidnost.KFFrontier

open Classical Finset
open scoped BigOperators
noncomputable section

/-- Example 1, p. 55. Its definition applies to any carrier, including the empty type. -/
def isolatedDistance {X : Type*} (x y : X) : ℝ := if x = y then 0 else 1

def isolatedPoints (X : Type*) : KolmogorovMetricOn X where
  ρ := isolatedDistance
  nonneg x y := by
    frontier_probe "p55.ex1.nonneg" expect "---3" lines 26-29
    unfold isolatedDistance
    split_ifs <;> norm_num
  eq_zero x y := by
    frontier_probe "p55.ex1.1" expect "----" lines 26-29
    unfold isolatedDistance
    split_ifs <;> simp_all
  symm x y := by
    frontier_probe "p55.ex1.2" expect "-123" lines 26-29
    by_cases h : x = y
    · subst y
      rfl
    · simp only [isolatedDistance, ite_eq_right h, ite_eq_right (Ne.symm h)]
  triangle x y z := by
    frontier_probe "p55.ex1.3" expect "---3" lines 26-29
    unfold isolatedDistance
    split_ifs <;> simp_all

/-- Example 2, p. 55. -/
def lineDistance (x y : ℝ) : ℝ := |x - y|

def realLine : KolmogorovMetricOn ℝ where
  ρ := lineDistance
  nonneg x y := by
    frontier_probe "p55.ex2.nonneg" expect "---3" lines 30-32
    exact abs_nonneg _
  eq_zero x y := by
    frontier_probe "p55.ex2.1" expect "---3" lines 30-32
    simp only [lineDistance, abs_eq_zero, sub_eq_zero]
  symm x y := by
    frontier_probe "p55.ex2.2" expect "---3" lines 30-32
    exact abs_sub_comm _ _
  triangle x y z := by
    frontier_probe "p55.ex2.3" expect "---3" lines 30-32
    exact abs_sub_le _ _ _


end
end Ochevidnost.KFFrontier
namespace Ochevidnost.KFFrontier

section Euclidean

variable {n : ℕ}

/-- Page 55, (1). Coordinates numbered 1 through n in print have type `Fin n`. -/
noncomputable def euclideanDist (x y : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ k, (y k - x k) ^ 2)

theorem euclidean_formula (x y : Fin n → ℝ) :
    euclideanDist x y = Real.sqrt (∑ k, (y k - x k) ^ 2) := by
  frontier_probe "55.3.formula" expect "0123" lines 33-35
  rfl

theorem euclidean_radicand (x y : Fin n → ℝ) : 0 ≤ ∑ k, (y k - x k) ^ 2 := by
  frontier_probe "55.3.radicand" expect "---3" lines 33-35
  positivity

theorem euclidean_nonneg (x y : Fin n → ℝ) : 0 ≤ euclideanDist x y := by
  frontier_probe "55.3.nonneg" expect "---3" lines 33-35
  exact Real.sqrt_nonneg _

theorem euclidean_eq_zero (x y : Fin n → ℝ) : euclideanDist x y = 0 ↔ x = y := by
  frontier_probe "55.3.zero" expect "---3" lines 35-35
  rw [euclideanDist, Real.sqrt_eq_zero (euclidean_radicand x y),
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (y k - x k))]
  constructor
  · intro h
    funext k
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k)))).symm
  · rintro rfl k _
    simp

theorem euclidean_symm (x y : Fin n → ℝ) : euclideanDist x y = euclideanDist y x := by
  frontier_probe "55.3.symm" expect "---3" lines 35-35
  unfold euclideanDist
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- The statement of the footnote is probed *before* its editorial proof.
GPT-6.2 Astra's double-sum strategy expands each determinant square, separates the
two finite sums, and collects the three products. These intermediate steps are
absent from the footnote. -/
theorem lagrange_identity (a b : Fin n → ℝ) :
    (∑ k, a k * b k) ^ 2 = (∑ k, a k ^ 2) * (∑ k, b k ^ 2) -
      (1 / 2 : ℝ) * ∑ i, ∑ j, (a i * b j - b i * a j) ^ 2 := by
  frontier_probe "55.fn.identity" expect "----" lines 45-47
  have separate (c d : Fin n → ℝ) :
      (∑ i, ∑ j, c i * d j) = (∑ i, c i) * (∑ j, d j) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have point (i j : Fin n) : (a i * b j - b i * a j) ^ 2 =
      a i ^ 2 * b j ^ 2 + b i ^ 2 * a j ^ 2 -
      ((a i * b i) * (a j * b j) + (a i * b i) * (a j * b j)) := by ring
  simp_rw [point]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [separate (fun i => a i ^ 2) (fun j => b j ^ 2),
      separate (fun i => b i ^ 2) (fun j => a j ^ 2),
      separate (fun i => a i * b i) (fun j => a j * b j)]
  ring

/-- Two readings of (4): the known inequality cited in the text and the
derivation from Lagrange's identity offered in the footnote. -/
theorem footnote_cauchy (a b : Fin n → ℝ) :
    (∑ k, a k * b k) ^ 2 ≤ (∑ k, a k ^ 2) * (∑ k, b k ^ 2) := by
  frontier_probe "55.4.bare" expect "----" lines 42-43
  frontier_probe "55.4.named" [using InfoEnv.cauchy_bunyakovsky] expect "-123" lines 42-43
  frontier_probe "55.4.cited" [using InfoEnv.cauchy_bunyakovsky a b] expect "0123" lines 42-43
  have identity := lagrange_identity a b
  frontier_probe "55.4.footnote" expect "----" lines 45-47
  have hn : 0 ≤ ∑ i, ∑ j, (a i * b j - b i * a j) ^ 2 := by positivity
  linarith

-- Use local syntax with explicit vector arguments so independent readings have
-- precisely the same proposition after elaboration.
local notation "S₂(" f ")" => (∑ k, f k ^ 2)
local notation "S₊(" f ", " g ")" => (∑ k, (f k + g k) ^ 2)
local notation "Sₓ(" f ", " g ")" => (∑ k, f k * g k)

/-- First equality in the display on p. 56. -/
theorem square_expansion (a b : Fin n → ℝ) :
    S₊(a, b) = S₂(a) + 2 * Sₓ(a, b) + S₂(b) := by
  frontier_probe "56.chain.expand.bare" expect "---3" lines 49-52
  frontier_probe "56.chain.expand.book" [using InfoEnv.cauchy_bunyakovsky a b] expect "---3" lines 49-52
  have point (k : Fin n) : (a k + b k) ^ 2 = a k ^ 2 + 2 * (a k * b k) + b k ^ 2 := by ring
  simp_rw [point, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The middle relation uses precisely the square root of the *product* in print. -/
theorem expand_le (a b : Fin n → ℝ) :
    S₂(a) + 2 * Sₓ(a, b) + S₂(b) ≤ S₂(a) + 2 * Real.sqrt (S₂(a) * S₂(b)) + S₂(b) := by
  frontier_probe "56.chain.bound.bare" expect "----" lines 49-52
  have expansion := square_expansion a b
  frontier_probe "56.chain.bound.book" [using InfoEnv.cauchy_bunyakovsky a b] expect "---3" lines 49-52
  have hb := Real.le_sqrt_of_sq_le (InfoEnv.cauchy_bunyakovsky a b)
  linarith

/-- Last equality in the display on p. 56. -/
theorem close_square (a b : Fin n → ℝ) :
    S₂(a) + 2 * Real.sqrt (S₂(a) * S₂(b)) + S₂(b) =
      (Real.sqrt S₂(a) + Real.sqrt S₂(b)) ^ 2 := by
  frontier_probe "56.chain.square.bare" expect "---3" lines 49-52
  have expansion := square_expansion a b
  have bound := expand_le a b
  frontier_probe "56.chain.square.book" [using InfoEnv.cauchy_bunyakovsky a b] expect "---3" lines 49-52
  have ha : 0 ≤ S₂(a) := by positivity
  have hb : 0 ≤ S₂(b) := by positivity
  rw [Real.sqrt_mul ha, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc]

/-- Formula (3). Each probe sees the same target. At the last probe the
hypothesis is the combined display on p. 56, prior to taking square roots. -/
theorem euclidean_sum_triangle (a b : Fin n → ℝ) :
    Real.sqrt S₊(a, b) ≤ Real.sqrt S₂(a) + Real.sqrt S₂(b) := by
  frontier_probe "55.3.sumTriangle.bare" expect "----" lines 40-43
  fail_if_success ochevidno
  frontier_probe "55.3.sumTriangle.named" [using InfoEnv.cauchy_bunyakovsky] expect "----" lines 40-43
  frontier_probe "55.3.sumTriangle.cited" [using InfoEnv.cauchy_bunyakovsky a b] expect "----" lines 40-43
  have square_chain : S₊(a, b) ≤ (Real.sqrt S₂(a) + Real.sqrt S₂(b)) ^ 2 := by
    frontier_probe "56.chain.total.bare" expect "----" lines 49-52
    frontier_probe "56.chain.total.cited" [using InfoEnv.cauchy_bunyakovsky a b] expect "----" lines 49-52
    have expansion := square_expansion a b
    have bound := expand_le a b
    have square := close_square a b
    frontier_probe "56.chain.total.book" [using InfoEnv.cauchy_bunyakovsky a b] expect "-123" lines 49-52
    exact expansion.le.trans (bound.trans_eq square)
  frontier_probe "55.3.sumTriangle.book" expect "---3" lines 40-43
  exact (Real.sqrt_le_sqrt square_chain).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- The assertion that (2) writes out the triangle inequality after «Пусть». -/
theorem triangle_formula (x y z : Fin n → ℝ) :
    (euclideanDist x z ≤ euclideanDist x y + euclideanDist y z) ↔
    (Real.sqrt (∑ k, (z k - x k) ^ 2) ≤
      Real.sqrt (∑ k, (y k - x k) ^ 2) + Real.sqrt (∑ k, (z k - y k) ^ 2)) := by
  frontier_probe "55.2.formula" expect "0123" lines 36-39
  rfl

/-- Formulas (2) and (3), using exactly the coordinate substitutions in print. -/
theorem euclidean_triangle (x y z : Fin n → ℝ) :
    euclideanDist x z ≤ euclideanDist x y + euclideanDist y z := by
  frontier_probe "55.2.triangle.bare" expect "----" lines 35-39
  fail_if_success ochevidno
  unfold euclideanDist
  frontier_probe "55.2.expanded.bare" expect "----" lines 36-39
  fail_if_success ochevidno
  let a : Fin n → ℝ := fun k => y k - x k
  let b : Fin n → ℝ := fun k => z k - y k
  have rewrite_triangle :
      (euclideanDist x z ≤ euclideanDist x y + euclideanDist y z) ↔
      (Real.sqrt S₊(a, b) ≤ Real.sqrt S₂(a) + Real.sqrt S₂(b)) := by
    frontier_probe "55.3.rewrite.bare" expect "----" lines 40-41
    have decompose : ∀ k, z k - x k = a k + b k := by
      frontier_probe "55.3.substitution" expect "---3" lines 40-40
      intro k
      dsimp [a, b]
      ring
    frontier_probe "55.3.rewrite.book" expect "-123" lines 40-41
    unfold euclideanDist
    simp_rw [decompose]
    rfl
  have h₃ := euclidean_sum_triangle a b
  frontier_probe "55.2.expanded.book" expect "-123" lines 36-39
  change euclideanDist x z ≤ euclideanDist x y + euclideanDist y z
  frontier_probe "55.2.triangle.book" expect "-123" lines 35-39
  exact rewrite_triangle.mpr h₃

/-- Example 3 uses the function introduced in (1) in every metric field. -/
noncomputable def euclideanMetric (n : ℕ) : KolmogorovMetricOn (Fin n → ℝ) where
  ρ := euclideanDist
  nonneg := euclidean_nonneg
  eq_zero := euclidean_eq_zero
  symm := euclidean_symm
  triangle := euclidean_triangle

end Euclidean
end Ochevidnost.KFFrontier
namespace Ochevidnost.KFFrontier

/-- Example 4, p. 56, formula (5). -/
def l1Distance {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ k, |x k - y k|

def taxicabSpace (n : ℕ) : KolmogorovMetricOn (Fin n → ℝ) where
  ρ := l1Distance
  nonneg x y := by
    frontier_probe "p56.ex4.nonneg" expect "---3" lines 53-55
    exact Finset.sum_nonneg fun k _ => abs_nonneg (x k - y k)
  eq_zero x y := by
    frontier_probe "p56.ex4.1" expect "---3" lines 53-55
    rw [l1Distance, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (x k - y k))]
    simp only [Finset.mem_univ, forall_const, abs_eq_zero, sub_eq_zero, funext_iff]
  symm x y := by
    frontier_probe "p56.ex4.2" expect "---3" lines 53-55
    exact Finset.sum_congr rfl fun k _ => abs_sub_comm (x k) (y k)
  triangle x y z := by
    frontier_probe "p56.ex4.3" expect "---3" lines 53-55
    unfold l1Distance
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => abs_sub_le (x k) (y k) (z k)

/-- Example 5, p. 56, formula (6). A maximum requires a coordinate. -/
def linfDistance {n : ℕ} [NeZero n] (x y : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => |y k - x k|)

def maximumSpace (n : ℕ) [NeZero n] : KolmogorovMetricOn (Fin n → ℝ) where
  ρ := linfDistance
  nonneg x y := by
    frontier_probe "p56.ex5.nonneg" expect "----" lines 56-58
    obtain ⟨k, hk⟩ := Finset.univ_nonempty (α := Fin n)
    exact (abs_nonneg _).trans (Finset.le_sup' (fun i => |y i - x i|) hk)
  eq_zero x y := by
    frontier_probe "p56.ex5.1" expect "----" lines 56-58
    constructor
    · intro h
      funext k
      have hk : |y k - x k| ≤ linfDistance x y :=
        Finset.le_sup' (fun i => |y i - x i|) (Finset.mem_univ k)
      rw [h] at hk
      exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hk (abs_nonneg _)))).symm
    · rintro rfl
      simp [linfDistance]
  symm x y := by
    frontier_probe "p56.ex5.2" expect "----" lines 56-58
    unfold linfDistance
    congr 1
    funext i
    exact abs_sub_comm _ _
  triangle x y z := by
    frontier_probe "p56.ex5.3" expect "----" lines 56-58
    unfold linfDistance
    rw [Finset.sup'_le_iff]
    intro k hk
    exact (abs_sub_le (z k) (y k) (x k)).trans (add_comm |z k - y k| |y k - x k| ▸
      add_le_add (Finset.le_sup' (fun i => |y i - x i|) hk)
        (Finset.le_sup' (fun i => |z i - y i|) hk))

/-- The paragraph after (6). The same pair of points has different distances
in the two metrics just defined. -/
theorem samePointsDifferentDistances :
    ∃ x y : Fin 2 → ℝ, l1Distance x y ≠ linfDistance x y := by
  frontier_probe "p56.metrizations" expect "----" lines 60-60
  refine ⟨fun _ => 0, fun _ => 1, ?_⟩
  norm_num [l1Distance, linfDistance]

end Ochevidnost.KFFrontier
namespace Ochevidnost.KFFrontier

/-! ### Example 6. The maximum on a closed interval (p. 56, (7)) -/

abbrev IntervalFunctions (a b : ℝ) := C(Set.Icc a b, ℝ)

/-- The printed abbreviation C for C[0,1]. -/
abbrev UnitIntervalFunctions := IntervalFunctions 0 1

theorem interval_nonempty_iff (a b : ℝ) : Nonempty (Set.Icc a b) ↔ a ≤ b := by
  frontier_probe "6.guard" expect "----" lines 61-63
  exact Set.nonempty_coe_sort.trans Set.nonempty_Icc

#frontier_question frontier_probe "6.attainment.unordered" expect "----" lines 61-63 for
  ∀ (a b : ℝ) (f g : IntervalFunctions a b),
    ∃ u : Set.Icc a b, ∀ t, |g t - f t| ≤ |g u - f u|

theorem interval_max_exists {a b : ℝ} (hab : a ≤ b) (f g : IntervalFunctions a b) :
    ∃ u : Set.Icc a b, ∀ t, |g t - f t| ≤ |g u - f u| := by
  frontier_probe "6.attainment" expect "----" lines 61-63
  have : Nonempty (Set.Icc a b) := (interval_nonempty_iff a b).2 hab
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (g.continuous.sub f.continuous).abs.continuousOn
  exact ⟨u, fun t => hu (Set.mem_univ t)⟩

/-- (7) evaluates the absolute difference at an actual maximizing point. -/
noncomputable def intervalMaxDist {a b : ℝ} (hab : a ≤ b) (f g : IntervalFunctions a b) : ℝ :=
  let u := (interval_max_exists hab f g).choose
  |g u - f u|

theorem intervalMaxDist_eq_dist {a b : ℝ} (hab : a ≤ b) (f g : IntervalFunctions a b) :
    intervalMaxDist hab f g = dist f g := by
  have : Nonempty (Set.Icc a b) := (interval_nonempty_iff a b).2 hab
  obtain h := (interval_max_exists hab f g).choose_spec
  rw [dist_comm, ContinuousMap.dist_eq_iSup]
  simp only [Real.dist_eq]
  exact le_antisymm
    (le_ciSup (show BddAbove (Set.range fun t => |g t - f t|) from
      ⟨_, by rintro _ ⟨t, rfl⟩; exact h t⟩) _)
    (ciSup_le h)

theorem reversed_interval_has_no_max {a b : ℝ} (h : b < a) (f g : IntervalFunctions a b) :
    ¬ ∃ u : Set.Icc a b, ∀ t, |g t - f t| ≤ |g u - f u| :=
  fun ⟨u, _⟩ => h.not_ge (u.property.1.trans u.property.2)

noncomputable def example6 (a b : ℝ) (hab : a ≤ b) : KolmogorovMetricOn (IntervalFunctions a b) where
  ρ := intervalMaxDist hab
  nonneg f g := by
    frontier_probe "6.nonneg" expect "----" lines 61-63
    rw [intervalMaxDist_eq_dist]; exact dist_nonneg
  eq_zero f g := by
    frontier_probe "6.1" expect "----" lines 61-63
    rw [intervalMaxDist_eq_dist, dist_eq_zero]
  symm f g := by
    frontier_probe "6.2" expect "----" lines 61-63
    simp only [intervalMaxDist_eq_dist, dist_comm]
  triangle f g h := by
    frontier_probe "6.3" expect "----" lines 61-63
    simpa only [intervalMaxDist_eq_dist] using dist_triangle f g h

end Ochevidnost.KFFrontier
namespace Ochevidnost.KFFrontier

open Filter MeasureTheory
open scoped Topology

/-! ### Example 7. Square-summable real sequences (pp. 56–57) -/

abbrev SquareSummableSeq := lp (fun _ : ℕ => ℝ) 2

/-- Printed coordinate 1 is coordinate 0 in ℕ. -/
theorem squareSummable_carrier (x : ℕ → ℝ) :
    Memℓp x 2 ↔ Summable fun k => (x k)^2 := by
  frontier_probe "7.carrier" expect "----" lines 64-67
  simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, sq_abs] using
    (memℓp_gen_iff (p := 2) (f := x) (by norm_num))

theorem sq_add_sub_bound (u v : ℝ) :
    (u + v)^2 ≤ 2 * (u^2 + v^2) ∧ (u - v)^2 ≤ 2 * (u^2 + v^2) := by
  frontier_probe "7.elementary" expect "----" lines 69-70
  constructor <;> nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]

theorem squareSummable_diff (x y : SquareSummableSeq) : Summable fun k => (y k - x k)^2 := by
  frontier_probe "7.domain.bare" expect "----" lines 68-70
  have hx := (squareSummable_carrier _).mp (lp.memℓp x)
  have hy := (squareSummable_carrier _).mp (lp.memℓp y)
  have bound (k : ℕ) := (sq_add_sub_bound (y k) (x k)).2
  frontier_probe "7.domain.book" expect "----" lines 68-70
  exact Summable.of_nonneg_of_le (fun k => sq_nonneg _) bound ((hy.add hx).mul_left 2)

noncomputable def sequenceTwoDist (x y : SquareSummableSeq) := Real.sqrt (∑' k, (y k - x k)^2)

theorem sequenceTwoDist_eq_dist (x y : SquareSummableSeq) : sequenceTwoDist x y = dist x y := by
  rw [dist_comm, dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [sequenceTwoDist, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, lp.coeFn_sub,
    Pi.sub_apply, Real.norm_eq_abs, Real.rpow_ofNat, sq_abs]

noncomputable def partialDistance (n : ℕ) (x y : SquareSummableSeq) :=
  Real.sqrt (∑ k ∈ Finset.range n, (y k - x k)^2)

/-- Formula (9), with the order of the two right-hand summands as printed. -/
theorem sequence_triangle (x y z : SquareSummableSeq) :
    sequenceTwoDist x z ≤ sequenceTwoDist y z + sequenceTwoDist x y := by
  frontier_probe "7.triangle.bare" expect "----" lines 71-75
  have bound (n : ℕ) : partialDistance n x z ≤ partialDistance n y z + partialDistance n x y := by
    frontier_probe "7.partial" expect "----" lines 73-75
    simpa only [euclideanDist, partialDistance, ← Fin.sum_univ_eq_sum_range, add_comm] using
      euclidean_triangle (fun k : Fin n => x k) (fun k => y k) (fun k => z k)
  have limit (u v : SquareSummableSeq) :
      Tendsto (fun n => partialDistance n u v) atTop (𝓝 (sequenceTwoDist u v)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (squareSummable_diff u v).hasSum.tendsto_sum_nat
  frontier_probe "7.triangle.book" expect "----" lines 71-75
  exact le_of_tendsto_of_tendsto' (limit x z) ((limit y z).add (limit x y)) bound

noncomputable def example7 : KolmogorovMetricOn SquareSummableSeq where
  ρ := sequenceTwoDist
  nonneg x y := by
    frontier_probe "7.nonneg" expect "----" lines 67-72
    exact Real.sqrt_nonneg _
  eq_zero x y := by
    frontier_probe "7.1" expect "----" lines 67-72
    rw [sequenceTwoDist_eq_dist, dist_eq_zero]
  symm x y := by
    frontier_probe "7.2" expect "----" lines 67-72
    simp only [sequenceTwoDist_eq_dist, dist_comm]
  triangle x y z := by simpa only [add_comm] using sequence_triangle x y z

/-! ### Example 8. Continuous functions with quadratic distance (p. 57) -/

section QuadraticMetric

variable {a b : ℝ}

/-- Extend continuously by endpoint values to write an interval integral.
On the closed interval this extension evaluates the original function. -/
private def liftIcc (hab : a ≤ b) (f : C(Set.Icc a b, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => f (Set.projIcc a b hab t), f.continuous.comp continuous_projIcc⟩

noncomputable def intervalTwoDist (hab : a ≤ b) (f g : C(Set.Icc a b, ℝ)) : ℝ :=
  Real.sqrt (∫ t in a..b, (liftIcc hab f t - liftIcc hab g t)^2)

/-- The integral footnote, in its printed order (first ds, then dt).
Expansion needs only linearity on the compact interval. -/
theorem integral_lagrange (a b : ℝ) (f g : C(ℝ, ℝ)) :
    (∫ t in a..b, f t * g t)^2 =
      (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2) -
      (1/2 : ℝ) * ∫ t in a..b, ∫ s in a..b, (f s * g t - g s * f t)^2 := by
  frontier_probe "8.footnote" expect "----" lines 81-82
  have inner (t : ℝ) : (∫ s in a..b, (f s * g t - g s * f t)^2) =
      (∫ s in a..b, f s^2) * g t^2 + (∫ s in a..b, g s^2) * f t^2 -
        (∫ s in a..b, f s * g s) * (2 * (f t * g t)) := by
    have point (s : ℝ) : (f s * g t - g s * f t)^2 =
        f s^2 * g t^2 + g s^2 * f t^2 - f s * g s * (2 * (f t * g t)) := by ring
    simp_rw [point]
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
      [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_mul_const]
  simp_rw [inner]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
  ring

theorem integral_cauchy (hab : a ≤ b) (f g : C(ℝ, ℝ)) :
    (∫ t in a..b, f t * g t)^2 ≤ (∫ t in a..b, f t^2) * (∫ t in a..b, g t^2) := by
  frontier_probe "8.cauchy.bare" expect "----" lines 78-82
  have identity := integral_lagrange a b f g
  frontier_probe "8.cauchy.footnote" expect "----" lines 78-82
  have h : 0 ≤ ∫ t in a..b, ∫ s in a..b, (f s * g t - g s * f t)^2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  linarith only [identity, h]

theorem intervalTwo_eq_zero (hab : a < b) (f g : C(Set.Icc a b, ℝ)) :
    intervalTwoDist hab.le f g = 0 ↔ f = g := by
  frontier_probe "8.1" expect "----" lines 76-79
  constructor
  · intro hz
    ext t
    by_contra h
    let d := fun s => (liftIcc hab.le f s - liftIcc hab.le g s)^2
    have ht : 0 < d t := by
      simpa only [d, liftIcc, ContinuousMap.coe_mk, Set.projIcc_val] using
        sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    have hpos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab (f := fun _ => (0 : ℝ)) (g := d) continuousOn_const (by dsimp [d]; fun_prop)
      (fun _ _ => sq_nonneg _) ⟨t.val, t.property, ht⟩
    have positive : 0 < ∫ s in a..b, d s := by simpa using hpos
    exact (Real.sqrt_pos.2 positive).ne' hz
  · rintro rfl
    simp [intervalTwoDist]

/-- At a=b, distinct constant functions have distance zero. -/
theorem point_interval_fails_separation (a : ℝ) :
    ¬ ∀ f g : C(Set.Icc a a, ℝ), intervalTwoDist le_rfl f g = 0 ↔ f = g := by
  intro h
  have e := (h 0 1).1 (by simp [intervalTwoDist])
  have := DFunLike.congr_fun e (⟨a, le_rfl, le_rfl⟩ : Set.Icc a a)
  simp at this

theorem intervalTwo_triangle (hab : a ≤ b) (x y z : C(Set.Icc a b, ℝ)) :
    intervalTwoDist hab x z ≤ intervalTwoDist hab x y + intervalTwoDist hab y z := by
  frontier_probe "8.3.bare" expect "----" lines 76-79
  let f := liftIcc hab x - liftIcc hab y
  let g := liftIcc hab y - liftIcc hab z
  frontier_probe "8.3.cited" [using integral_cauchy hab f g] expect "----" lines 76-79
  have expand (t : ℝ) : (liftIcc hab x t - liftIcc hab z t)^2 =
      f t ^ 2 + 2 * (f t * g t) + g t ^ 2 := by dsimp [f, g]; ring
  unfold intervalTwoDist
  simp_rw [expand]
  change Real.sqrt (∫ t in a..b, f t ^ 2 + 2 * (f t * g t) + g t ^ 2) ≤
    Real.sqrt (∫ t in a..b, f t ^ 2) + Real.sqrt (∫ t in a..b, g t ^ 2)
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
  have hf : 0 ≤ ∫ t in a..b, f t^2 := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hg : 0 ≤ ∫ t in a..b, g t^2 := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hcross := Real.le_sqrt_of_sq_le (integral_cauchy hab f g)
  rw [Real.sqrt_mul hf] at hcross
  apply Real.sqrt_le_iff.mpr
  exact ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    by rw [add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]; linarith⟩

noncomputable def example8 (hab : a < b) : KolmogorovMetricOn C(Set.Icc a b, ℝ) where
  ρ := intervalTwoDist hab.le
  nonneg _ _ := Real.sqrt_nonneg _
  eq_zero := intervalTwo_eq_zero hab
  symm f g := by
    frontier_probe "8.2" expect "----" lines 76-79
    unfold intervalTwoDist
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    ring
  triangle := intervalTwo_triangle hab.le

end QuadraticMetric
end Ochevidnost.KFFrontier
namespace Ochevidnost.KFFrontier

/-! ### Example 9. The supremum over all coordinates (p. 58, (11)) -/

abbrev BoundedSeq := lp (fun _ : ℕ => ℝ) ⊤

theorem boundedSeq_carrier (x : ℕ → ℝ) :
    Memℓp x ⊤ ↔ ∃ C : ℝ, ∀ k, |x k| ≤ C := by
  simp only [memℓp_infty_iff, Real.norm_eq_abs, bddAbove_def, Set.forall_mem_range]

noncomputable def sequenceSupDist (x y : BoundedSeq) : ℝ := ⨆ k, |y k - x k|

theorem sequenceSupDist_eq_dist (x y : BoundedSeq) : sequenceSupDist x y = dist x y := by
  rw [dist_comm, dist_eq_norm, lp.norm_eq_ciSup]
  simp only [sequenceSupDist, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]

noncomputable def example9 : KolmogorovMetricOn BoundedSeq where
  ρ := sequenceSupDist
  nonneg x y := by
    frontier_probe "9.nonneg" expect "----" lines 84-86
    rw [sequenceSupDist_eq_dist]; exact dist_nonneg
  eq_zero x y := by
    frontier_probe "9.1" expect "----" lines 84-86
    rw [sequenceSupDist_eq_dist, dist_eq_zero]
  symm x y := by
    frontier_probe "9.2" expect "---3" lines 84-86
    simp only [sequenceSupDist_eq_dist, dist_comm]
  triangle x y z := by
    frontier_probe "9.3" expect "----" lines 84-86
    simpa only [sequenceSupDist_eq_dist] using dist_triangle x y z

/-! ### Example 10. Finite real exponents (p. 58, (12)–(15)) -/

noncomputable def finitePowerDist {n : ℕ} (p : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (∑ k, |y k - x k| ^ p) ^ (1 / p)

/-- (13) at the endpoint. The book invokes the scalar absolute-value inequality here. -/
theorem power_one_triangle {n : ℕ} (a b : Fin n → ℝ) :
    (∑ k, |a k + b k| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤
      (∑ k, |a k| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) + (∑ k, |b k| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) := by
  frontier_probe "10.13.p1" expect "----" lines 92-93
  have hab (k : Fin n) := abs_add_le (a k) (b k)
  frontier_probe "10.13.p1.book" expect "----" lines 92-93
  simp only [div_one, Real.rpow_one, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun k _ => hab k)

theorem conjugate_exponent {p q : ℝ} (hp : 1 < p) :
    (1 / p + 1 / q = 1) ↔ q = p / (p - 1) := by
  frontier_probe "10.15" expect "----" lines 96-97
  rw [← Real.holderConjugate_iff_eq_conjExponent hp, Real.holderConjugate_iff]
  simp [hp, one_div]

theorem book_holder {n : ℕ} (a b : Fin n → ℝ) {p q : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) :
    (∑ k, |a k * b k|) ≤
      (∑ k, |a k| ^ p) ^ (1 / p) * (∑ k, |b k| ^ q) ^ (1 / q) := by
  have hpq := (Real.holderConjugate_iff_eq_conjExponent hp).2 hq
  frontier_probe "10.14.bare" expect "----" lines 94-97
  frontier_probe "10.14.book" [using Ochevidnost.InfoEnv.holder n a b hpq] expect "0123" lines 94-97
  exact Ochevidnost.InfoEnv.holder n a b hpq


/-- The last sentence on p. 58 breaks off after the scalar λ. The homogeneity
claim itself holds for all real scalars, including zero and negative scalars. -/
theorem holder_homogeneous {n : ℕ} (a b : Fin n → ℝ) {p q : ℝ} (hpq : p.HolderConjugate q)
    (c d : ℝ) :
    ((∑ k, |(c * a k) * (d * b k)|) = (|c| * |d|) * ∑ k, |a k * b k|) ∧
      ((∑ k, |c * a k| ^ p) ^ (1 / p) * (∑ k, |d * b k| ^ q) ^ (1 / q) =
        (|c| * |d|) * ((∑ k, |a k| ^ p) ^ (1 / p) * (∑ k, |b k| ^ q) ^ (1 / q))) := by
  frontier_probe "10.homogeneous" expect "----" lines 98-98
  have scale (u : Fin n → ℝ) (s r : ℝ) (hr : r ≠ 0) :
      (∑ k, |s * u k| ^ r) ^ (1 / r) = |s| * (∑ k, |u k| ^ r) ^ (1 / r) := by
    simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr, Real.rpow_one]
  have prod (k) : |(c * a k) * (d * b k)| = (|c| * |d|) * |a k * b k| := by
    simp only [abs_mul]
    ring
  constructor
  · simp only [prod, ← Finset.mul_sum]
  · rw [scale a c p hpq.ne_zero, scale b d q hpq.symm.ne_zero]
    ring

theorem power_triangle {n : ℕ} (a b : Fin n → ℝ) {p : ℝ} (hp : 1 < p) :
    (∑ k, |a k + b k| ^ p) ^ (1 / p) ≤
      (∑ k, |a k| ^ p) ^ (1 / p) + (∑ k, |b k| ^ p) ^ (1 / p) := by
  frontier_probe "10.13.bare" expect "----" lines 92-95
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  frontier_probe "10.13.book" [using fun (u v : Fin n → ℝ) => Ochevidnost.InfoEnv.holder n u v hpq] expect "----" lines 92-95
  have holder := fun (u v : Fin n → ℝ) => Ochevidnost.InfoEnv.holder n u v hpq
  -- Independent completion beyond the cropped page: test Hölder against
  -- the same dual weight for both vectors. Record these steps as ours.
  let w := fun k => |a k + b k| ^ (p - 1)
  let S := ∑ k, |a k + b k| ^ p
  have hw (k) : 0 ≤ w k := Real.rpow_nonneg (abs_nonneg _) _
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have H (v : Fin n → ℝ) :
      (∑ k, |v k| * w k) ≤ (∑ k, |v k| ^ p) ^ (1 / p) * S ^ (1 / q) := by
    have key (k) : w k ^ q = |a k + b k| ^ p := by
      dsimp [w]
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      dsimp [q]
      field_simp [sub_ne_zero.mpr hp.ne']
    simpa only [S, abs_mul, abs_of_nonneg (hw _), key] using holder v w
  have hprod : S ≤ ((∑ k, |a k| ^ p) ^ (1 / p) +
      (∑ k, |b k| ^ p) ^ (1 / p)) * S ^ (1 / q) := calc
    S = ∑ k, |a k + b k| * w k := by
      apply Finset.sum_congr rfl
      intro k _
      change |a k + b k| ^ p = |a k + b k| * |a k + b k| ^ (p - 1)
      rw [mul_comm,
        ← Real.rpow_add_one' (abs_nonneg _) (by linarith : p - 1 + 1 ≠ 0)]
      congr 1
      ring
    _ ≤ ∑ k, (|a k| + |b k|) * w k :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw k))
    _ = (∑ k, |a k| * w k) + ∑ k, |b k| * w k := by simp only [add_mul, Finset.sum_add_distrib]
    _ ≤ _ := by rw [add_mul]; exact add_le_add (H a) (H b)
  rcases hS.eq_or_lt with hz | hpos
  · change S ^ (1 / p) ≤ _
    rw [← hz, Real.zero_rpow (by positivity : 1 / p ≠ 0)]
    positivity
  · change S ^ (1 / p) ≤ _
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hpos (1 / q))).mp
    rw [← Real.rpow_add hpos, show 1 / p + 1 / q = 1 by simpa [one_div] using hpq.inv_add_inv_eq_one,
      Real.rpow_one]
    exact hprod


noncomputable def example10 (n : ℕ) (p : ℝ) (hp : 1 ≤ p) : KolmogorovMetricOn (Fin n → ℝ) where
  ρ := finitePowerDist p
  nonneg x y := by
    frontier_probe "10.nonneg" expect "---3" lines 87-93
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
  eq_zero x y := by
    frontier_probe "10.1" expect "----" lines 87-93
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rw [finitePowerDist, Real.rpow_eq_zero (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (abs_nonneg _) _) (one_div_ne_zero hp0),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
    simp only [Finset.mem_univ, forall_const, Real.rpow_eq_zero (abs_nonneg _) hp0,
      abs_eq_zero, sub_eq_zero, funext_iff, eq_comm]
  symm x y := by
    frontier_probe "10.2" expect "---3" lines 87-93
    simp only [finitePowerDist, abs_sub_comm]
  triangle x y z := by
    frontier_probe "10.3" expect "----" lines 87-93
    let a := fun k => y k - x k
    let b := fun k => z k - y k
    have decompose (k : Fin n) : z k - x k = a k + b k := by dsimp [a, b]; ring
    have minkowski : (∑ k, |a k + b k| ^ p) ^ (1 / p) ≤
        (∑ k, |a k| ^ p) ^ (1 / p) + (∑ k, |b k| ^ p) ^ (1 / p) := by
      rcases hp.eq_or_lt with rfl | hp'
      · exact power_one_triangle a b
      · exact power_triangle a b hp'
    frontier_probe "10.3.book" expect "-123" lines 87-93
    simpa only [finitePowerDist, decompose] using minkowski

/-- The p. 58 footnote refutes (12) on its own carrier at p = 1/2. -/
theorem finitePowerDist_half_fails :
    ¬ ∀ x y z : Fin 2 → ℝ, finitePowerDist (1 / 2) x z ≤
      finitePowerDist (1 / 2) x y + finitePowerDist (1 / 2) y z := by
  simpa only [Ochevidnost.Refute.halfDistance_eq_formula, finitePowerDist] using
    Ochevidnost.Refute.half_not_triangle


/-- The footnote gives an obstruction to extending the family of metrics.
A single coordinate still carries the usual metric for every positive exponent. -/
theorem finitePowerDist_one_coordinate (p : ℝ) (hp : 0 < p) (x y : Fin 1 → ℝ) :
    finitePowerDist p x y = |y 0 - x 0| := by
  simp only [finitePowerDist, Fin.sum_univ_one, ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel hp.ne', Real.rpow_one]

end Ochevidnost.KFFrontier
namespace Ochevidnost.KFFrontier

/-- An unprinted test of the evidence engine. No intermediate facts are supplied. -/
def snowflake (x y : ℝ) : ℝ := Real.sqrt |x - y|

def snowflakeLine : KolmogorovMetricOn ℝ where
  ρ := snowflake
  nonneg x y := by
    frontier_probe "fresh.sqrt_abs.nonneg" expect "---3"
    ochevidno
  eq_zero x y := by
    frontier_probe "fresh.sqrt_abs.1" expect "---3"
    ochevidno
  symm x y := by
    frontier_probe "fresh.sqrt_abs.2" expect "---3"
    ochevidno
  triangle x y z := by
    frontier_probe "fresh.sqrt_abs.3" expect "---3"
    ochevidno

end Ochevidnost.KFFrontier
section CitationControl

-- A locally registered copy of formula (4) gives ordinary simp the conclusion.
attribute [local simp] Ochevidnost.InfoEnv.cauchy_bunyakovsky

example {n : ℕ} (a b : Fin n → ℝ) :
    (∑ k, a k * b k) ^ 2 ≤ (∑ k, a k ^ 2) * (∑ k, b k ^ 2) := by simp

example {n : ℕ} (a b : Fin n → ℝ) :
    (∑ k, a k * b k) ^ 2 ≤ (∑ k, a k ^ 2) * (∑ k, b k ^ 2) := by
  fail_if_success ochevidno
  ochevidno [using Ochevidnost.InfoEnv.cauchy_bunyakovsky]

end CitationControl

end
