module

public import Mathlib

@[expose] public section

/-!
# Опровергающие примеры

A search result stores the exact evaluations and a proof of the failed comparison.
An evaluator may return `none`, e.g. for an irrational square root. Only successful
evaluations can enter a certificate. `Failure.refutes` interprets the certificate
in a real-valued model when the caller proves that the evaluator agrees with it.
-/

set_option autoImplicit false

namespace Ochevidnost.Refute

inductive Law where
  | nonnegative | identity | symmetry | triangle
  deriving Repr, DecidableEq

def Law.Holds {α : Type*} (law : Law) (ρ : α → α → ℝ) : Prop :=
  match law with
  | .nonnegative => ∀ x y, 0 ≤ ρ x y
  | .identity => ∀ x y, ρ x y = 0 ↔ x = y
  | .symmetry => ∀ x y, ρ x y = ρ y x
  | .triangle => ∀ x y z, ρ x z ≤ ρ x y + ρ y z

/-- A failed universal law needs at most three points. Each constructor keeps the equations
that link its displayed rational values to the candidate supplied by the reader. -/
inductive Failure {α : Type*} (eval : α → α → Option ℚ) : Law → Type _ where
  | negative (x y : α) (r : ℚ) : eval x y = some r → r < 0 → Failure eval .nonnegative
  | identity (x y : α) (r : ℚ) : eval x y = some r → ¬ (r = 0 ↔ x = y) → Failure eval .identity
  | symmetry (x y : α) (r s : ℚ) : eval x y = some r → eval y x = some s →
      r ≠ s → Failure eval .symmetry
  | triangle (x y z : α) (r s t : ℚ) : eval x z = some r → eval x y = some s →
      eval y z = some t → r > s + t → Failure eval .triangle

theorem Failure.refutes {α β : Type*} {eval : α → α → Option ℚ} {law : Law}
    (failure : Failure eval law) (embed : α → β) (hinj : Function.Injective embed)
    (ρ : β → β → ℝ) (agrees : ∀ x y q, eval x y = some q → ρ (embed x) (embed y) = q) :
    ¬ law.Holds ρ := by
  intro holds
  cases failure with
  | negative x y r hr hlt =>
    have h := holds (embed x) (embed y)
    rw [agrees x y r hr] at h
    exact hlt.not_ge (by exact_mod_cast h)
  | identity x y r hr hne =>
    have h := holds (embed x) (embed y)
    rw [agrees x y r hr, hinj.eq_iff] at h
    exact hne (by exact_mod_cast h)
  | symmetry x y r s hr hs hne =>
    have h := holds (embed x) (embed y)
    rw [agrees x y r hr, agrees y x s hs] at h
    exact hne (by exact_mod_cast h)
  | triangle x y z r s t hr hs ht hgt =>
    have h := holds (embed x) (embed y) (embed z)
    rw [agrees x z r hr, agrees x y s hs, agrees y z t ht] at h
    exact hgt.not_ge (by exact_mod_cast h)

/-- Cartesian power of a finite rational alphabet, including the unique empty tuple.
The first coordinate varies fastest. -/
def grid (coords : List ℚ) : (d : ℕ) → List (Fin d → ℚ)
  | 0 => [Fin.elim0]
  | d + 1 => (grid coords d).flatMap fun tail => coords.map fun head => Fin.cons head tail

def search {α : Type*} [DecidableEq α] (law : Law) (points : List α)
    (eval : α → α → Option ℚ) : Option (Failure eval law) :=
  points.findSome? fun x => points.findSome? fun y =>
    match hr : eval x y with
    | none => none
    | some r =>
      match law with
      | .nonnegative =>
        if h : r < 0 then some (.negative x y r hr h) else none
      | .identity =>
        if h : ¬ (r = 0 ↔ x = y) then some (.identity x y r hr h) else none
      | .symmetry =>
        match hs : eval y x with
        | none => none
        | some s => if h : r ≠ s then some (.symmetry x y r s hr hs h) else none
      | .triangle =>
        points.findSome? fun z =>
          match hs : eval y z, ht : eval x z with
          | some s, some t =>
            if h : t > r + s then some (.triangle x y z t r s ht hr hs h) else none
          | _, _ => none

def Failure.russian {α : Type*} [Repr α] {eval : α → α → Option ℚ} {law : Law} :
    Failure eval law → String
  | .negative x y r _ _ =>
    s!"Нарушена неотрицательность: x = {repr x}, y = {repr y}, ρ(x,y) = {r} < 0."
  | .identity x y r _ _ =>
    s!"Нарушена аксиома тождества: x = {repr x}, y = {repr y}, ρ(x,y) = {r}."
  | .symmetry x y r s _ _ _ =>
    s!"Нарушена симметрия: x = {repr x}, y = {repr y}, ρ(x,y) = {r} ≠ {s} = ρ(y,x)."
  | .triangle x y z r s t _ _ _ _ =>
    s!"Нарушена аксиома треугольника: x = {repr x}, y = {repr y}, z = {repr z}, " ++
    s!"ρ(x,z) = {r} > {s} + {t} = {s + t}."

def report {α : Type*} [Repr α] [DecidableEq α] (law : Law) (points : List α)
    (eval : α → α → Option ℚ) : String :=
  match search law points eval with
  | some w => w.russian
  | none => "Среди точно вычисленных значений на заданной сетке контрпример не найден."

/-- Supply a finite list of points, one of the four laws, and a partial exact evaluator.
For a total rational formula `f`, use `fun x y => some (f x y)`. -/
macro "#refute_metric " law:term " on " points:term " using " eval:term : command =>
  `(#eval IO.println (Ochevidnost.Refute.report $law $points $eval))

def squaredQ (x y : ℚ) : Option ℚ := some ((x - y) ^ 2)
def directedQ (x y : ℚ) : Option ℚ := some (|x - y| + x - y)

/-- info: Нарушена аксиома треугольника: x = 0, y = 1, z = 2, ρ(x,z) = 4 > 1 + 1 = 2. -/
#guard_msgs in
#refute_metric .triangle on ([0, 1, 2] : List ℚ) using squaredQ
/-- info: Нарушена симметрия: x = 0, y = 1, ρ(x,y) = 0 ≠ 2 = ρ(y,x). -/
#guard_msgs in
#refute_metric .symmetry on ([0, 1, 2] : List ℚ) using directedQ

theorem squared_not_triangle :
    ¬ ∀ x y z : ℝ, (x - z) ^ 2 ≤ (x - y) ^ 2 + (y - z) ^ 2 := by
  let witness := (search .triangle [0, 1, 2] squaredQ).get (by decide +kernel)
  apply witness.refutes (fun q : ℚ => (q : ℝ)) Rat.cast_injective (fun x y => (x - y) ^ 2)
  intro x y q h
  simp only [squaredQ, Option.some.injEq] at h
  exact_mod_cast h

theorem directed_not_symmetric :
    ¬ ∀ x y : ℝ, |x - y| + x - y = |y - x| + y - x := by
  let witness := (search .symmetry [0, 1, 2] directedQ).get (by decide +kernel)
  apply witness.refutes (fun q : ℚ => (q : ℝ)) Rat.cast_injective (fun x y => |x - y| + x - y)
  intro x y q h
  simp only [directedQ, Option.some.injEq] at h
  exact_mod_cast h

/-- The candidate root is rational. Its sign and square are both checked before use. -/
def sqrtExact? (q : ℚ) : Option ℚ :=
  let r : ℚ := (q.num.natAbs.sqrt : ℚ) / q.den.sqrt
  if 0 ≤ r ∧ r ^ 2 = q then some r else none

theorem sqrtExact_agrees {q r : ℚ} (h : sqrtExact? q = some r) :
    Real.sqrt (q : ℝ) = r := by
  simp only [sqrtExact?] at h
  split at h
  · rename_i valid
    rw [Option.some.inj h] at valid
    obtain ⟨hpos, hsq⟩ := valid
    have hsq' : (r : ℝ) ^ 2 = (q : ℝ) := by exact_mod_cast hsq
    rw [← hsq', Real.sqrt_sq (by exact_mod_cast hpos)]
  · contradiction

def halfQ (x y : Fin 2 → ℚ) : Option ℚ := do
  let a ← sqrtExact? |y 0 - x 0|
  let b ← sqrtExact? |y 1 - x 1|
  return (a + b) ^ 2

noncomputable def halfDistance (x y : Fin 2 → ℝ) : ℝ :=
  (Real.sqrt |y 0 - x 0| + Real.sqrt |y 1 - x 1|) ^ 2

theorem halfDistance_eq_formula (x y : Fin 2 → ℝ) :
    halfDistance x y =
      (∑ k, |y k - x k| ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) := by
  rw [halfDistance, Fin.sum_univ_two, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  norm_num

/-- The `p = 1/2` specialization of p. 58, including non-integral coordinates. -/
theorem halfQ_agrees (x y : Fin 2 → ℚ) (q : ℚ) (h : halfQ x y = some q) :
    halfDistance (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) = q := by
  cases ha : sqrtExact? |y 0 - x 0| with
  | none => simp [halfQ, ha] at h
  | some a =>
    cases hb : sqrtExact? |y 1 - x 1| with
    | none => simp [halfQ, ha, hb] at h
    | some b =>
      simp [halfQ, ha, hb] at h
      have ha' := sqrtExact_agrees ha
      have hb' := sqrtExact_agrees hb
      push_cast at ha' hb'
      unfold halfDistance
      rw [ha', hb']
      exact_mod_cast h

/-- info: Нарушена аксиома треугольника: x = ![0, 0], y = ![1, 0], z = ![1, 1], ρ(x,z) = 4 > 1 + 1 = 2. -/
#guard_msgs in
#refute_metric .triangle on (grid [0, 1] 2) using halfQ

theorem half_not_triangle :
    ¬ ∀ x y z, halfDistance x z ≤ halfDistance x y + halfDistance y z := by
  let witness := (search .triangle (grid [0, 1] 2) halfQ).get (by decide +kernel)
  apply witness.refutes (fun (x : Fin 2 → ℚ) i => (x i : ℝ)) _ halfDistance halfQ_agrees
  intro x y h
  funext i
  exact Rat.cast_injective (congrFun h i)

/-- Irrational evaluations stay outside the comparison; rational fractional roots survive. -/
example : sqrtExact? 2 = none ∧ sqrtExact? (1 / 4) = some (1 / 2) := by decide +kernel

/-- In one dimension the scalar witness can be rescaled to fractional coordinates. -/
example : (search .triangle (grid [0, 1 / 2, 1] 1) (fun x y => squaredQ (x 0) (y 0))).isSome := by
  decide +kernel

/-- A projection misses distinct three-dimensional points sharing their first coordinate. -/
example : (search .identity (grid [0, 1] 3) (fun x y => some |x 0 - y 0|)).isSome := by
  decide +kernel

/-! ### С. 56. При какой размерности существует максимум? -/

theorem empty_index : ¬ (Finset.univ : Finset (Fin 0)).Nonempty := by simp

/--
error: failed to synthesize instance of type class
  Nonempty (Fin 0)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (x y : Fin 0 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 0 => |y k - x k|)

theorem empty_index_has_no_maximum (x y : Fin 0 → ℝ) :
    ¬ ∃ m : ℝ, IsGreatest (Set.range fun k => |y k - x k|) m := by
  rintro ⟨m, ⟨⟨k, _⟩, _⟩⟩
  exact Fin.elim0 k

/-- An explicit choice at the missing index. On every nonempty index set this uses `sup'`. -/
noncomputable def maxWithFallback {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin d)).Nonempty then
    Finset.univ.sup' h (fun k => |y k - x k|)
  else c

/-- There is one empty tuple. Defaulting to zero gives its correct self-distance,
but still supplies no index attaining that value. Every other default violates axiom 1. -/
theorem empty_fallback_identity_iff (c : ℝ) :
    (∀ x y : Fin 0 → ℝ, maxWithFallback c x y = 0 ↔ x = y) ↔ c = 0 := by
  simp [maxWithFallback]

/-- Zero extends the distance to the unique empty tuple, agreeing with the product metric. -/
theorem empty_zero_fallback_dist (x y : Fin 0 → ℝ) : maxWithFallback 0 x y = dist x y := by
  rw [Subsingleton.elim x y, dist_self]
  simp [maxWithFallback]

/-- The zero-dimensional grid contains a point even when the alphabet is empty. -/
example : (search .identity (grid [] 0) (fun _ _ => some 1)).isSome := by decide +kernel

end Ochevidnost.Refute
