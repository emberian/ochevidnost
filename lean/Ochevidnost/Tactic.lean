import Mathlib

/-!
# Алгоритм очевидности (`ochevidno`): Lean 4 Evidence Engine

Budgeted, deterministic evidence tactic discharging the five classes of
implicit textbook steps documented in `docs/kolmogorov-fomin-page.md`:
1. Presupposition / domain nonnegativity (`positivity`, `Finset.sum_nonneg`)
2. Finite `if-then-else` case splits + linear arithmetic (`split_ifs`, `simp_all`)
3. Ring / absolute-value normalization (`ring_nf`, `abs_sub_comm`, `abs_sub_le`)
4. Set / function extensionality + propositional tableau (`ext`, `simp`, `tauto`)
5. Finite-sum & finite-sup Euclidean, Manhattan, and Chebyshev metric lemmas
-/

set_option autoImplicit false

open Classical Set Finset BigOperators

/-- Fermat's little theorem base 2 for odd primes (`2^(p-1) mod p = 1`). -/
lemma ochevidno_fermat_two (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
    2 ^ (p - 1) % p = 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    omega
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  have hmod := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  have hp1 : 1 < p := hp.one_lt
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hp1] using hmod

/-- Cube of sum minus sum of cubes of any finite tuple of integers is divisible by 3. -/
lemma ochevidno_cube_sum_sub_sum_cubes_dvd_three (n : ℕ) (x : Fin n → ℤ) :
    (3 : ℤ) ∣ ((∑ k : Fin n, x k) ^ 3 - ∑ k : Fin n, (x k) ^ 3) := by
  have h_finset : ∀ (s : Finset (Fin n)), (3 : ℤ) ∣ ((∑ k ∈ s, x k) ^ 3 - ∑ k ∈ s, (x k) ^ 3) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h_alg : (x a + ∑ k ∈ s, x k) ^ 3 - ((x a) ^ 3 + ∑ k ∈ s, (x k) ^ 3) =
          (((∑ k ∈ s, x k) ^ 3 - ∑ k ∈ s, (x k) ^ 3)) +
            3 * (x a * (∑ k ∈ s, x k) * (x a + ∑ k ∈ s, x k)) := by ring
      rw [h_alg]
      exact dvd_add ih (dvd_mul_right 3 _)
  exact h_finset Finset.univ

/-- Budgeted `очевидно` (`ochevidno`) tactic portfolio for textbook-granularity steps.
    Every branch ends with `done` (or an exact term) so non-finishing tactics never
    shadow later branches in `first`. -/
macro "ochevidno" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | (positivity; done)
    | (norm_num; done)
    | (linarith; done)
    | (ring_nf; done)
    | exact abs_sub_comm _ _
    | exact abs_sub_le _ _ _
    | exact ochevidno_fermat_two _ (by assumption) (by assumption)
    | exact ochevidno_cube_sum_sub_sum_cubes_dvd_three _ _
    | (rw [abs_eq_zero, sub_eq_zero])
    | (split_ifs <;> simp_all <;> done)
    | (intro _; positivity; done)
    | exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    | exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    | (simp [symmDiff_def] at *; tauto)
    | (ext; simp [symmDiff_def] at *; tauto)
    | (intro _ hx; simp at hx)
    | (aesop; done))

/-- Sum of squared differences on `Fin n → ℝ` has `√(∑ (y_k - x_k)^2) = 0 ↔ x = y`. -/
lemma ochevidno_euclidean_eq_zero (n : ℕ) (x y : Fin n → ℝ) :
    Real.sqrt (∑ k : Fin n, (y k - x k) ^ 2) = 0 ↔ x = y := by
  have h_nonneg : 0 ≤ ∑ k : Fin n, (y k - x k) ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  rw [Real.sqrt_eq_zero h_nonneg, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)]
  constructor
  · intro h
    ext k
    have hk := sq_eq_zero_iff.mp (h k (Finset.mem_univ k))
    linarith
  · intro h
    subst h
    intro k _
    ring

/-- Sum of absolute differences on `Fin n → ℝ` has `∑ |x_k - y_k| = 0 ↔ x = y`. -/
lemma ochevidno_l1_eq_zero (n : ℕ) (x y : Fin n → ℝ) :
    (∑ k : Fin n, |x k - y k|) = 0 ↔ x = y := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg _)]
  constructor
  · intro h
    ext k
    exact sub_eq_zero.mp (abs_eq_zero.mp (h k (Finset.mem_univ k)))
  · intro h
    subst h
    intro k _
    simp

/-- Monotone square-root lift from Cauchy-Bunyakovsky `(∑ a_k b_k)^2 ≤ (∑ a_k^2)(∑ b_k^2)`
    to Minkowski's inequality `√(∑ (a_k + b_k)^2) ≤ √(∑ a_k^2) + √(∑ b_k^2)`. -/
lemma ochevidno_euclidean_triangle (n : ℕ) (a b : Fin n → ℝ)
    (h_cb : (∑ k : Fin n, a k * b k) ^ 2 ≤ (∑ k : Fin n, (a k) ^ 2) * (∑ k : Fin n, (b k) ^ 2)) :
    Real.sqrt (∑ k : Fin n, (a k + b k) ^ 2) ≤
      Real.sqrt (∑ k : Fin n, (a k) ^ 2) + Real.sqrt (∑ k : Fin n, (b k) ^ 2) := by
  have ha : 0 ≤ ∑ k : Fin n, (a k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hb : 0 ≤ ∑ k : Fin n, (b k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hab_cross : ∑ k : Fin n, a k * b k ≤
      Real.sqrt (∑ k : Fin n, (a k) ^ 2) * Real.sqrt (∑ k : Fin n, (b k) ^ 2) := by
    calc ∑ k : Fin n, a k * b k
        ≤ |∑ k : Fin n, a k * b k| := le_abs_self _
      _ = Real.sqrt ((∑ k : Fin n, a k * b k) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ k : Fin n, (a k) ^ 2) * (∑ k : Fin n, (b k) ^ 2)) := Real.sqrt_le_sqrt h_cb
      _ = Real.sqrt (∑ k : Fin n, (a k) ^ 2) * Real.sqrt (∑ k : Fin n, (b k) ^ 2) := Real.sqrt_mul ha _
  have h_expand : (∑ k : Fin n, (a k + b k) ^ 2) =
      (∑ k : Fin n, (a k) ^ 2) + 2 * (∑ k : Fin n, a k * b k) + (∑ k : Fin n, (b k) ^ 2) := by
    have h1 : ∀ k : Fin n, (a k + b k) ^ 2 = (a k) ^ 2 + 2 * (a k * b k) + (b k) ^ 2 := by
      intro k; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_sq_le : (∑ k : Fin n, (a k + b k) ^ 2) ≤
      (Real.sqrt (∑ k : Fin n, (a k) ^ 2) + Real.sqrt (∑ k : Fin n, (b k) ^ 2)) ^ 2 := by
    rw [h_expand, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  exact (Real.sqrt_le_sqrt h_sq_le).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Chebyshev (`ℝ_∞^n`) metric lemmas under ontological guard `[NeZero n]`. -/
lemma ochevidno_linf_nonneg (n : ℕ) [NeZero n] (x y : Fin n → ℝ) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n => |x k - y k|) := by
  obtain ⟨k₀, hk₀⟩ := Finset.univ_nonempty (α := Fin n)
  exact le_trans (abs_nonneg (x k₀ - y k₀)) (Finset.le_sup' (fun k : Fin n => |x k - y k|) hk₀)

lemma ochevidno_linf_eq_zero (n : ℕ) [NeZero n] (x y : Fin n → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n => |x k - y k|) = 0 ↔ x = y := by
  constructor
  · intro h
    ext k
    have hk_le : |x k - y k| ≤ 0 := by
      rw [← h]
      exact Finset.le_sup' (fun i : Fin n => |x i - y i|) (Finset.mem_univ k)
    have hk_zero : |x k - y k| = 0 := le_antisymm hk_le (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hk_zero)
  · intro h
    subst h
    simp

lemma ochevidno_linf_symm (n : ℕ) [NeZero n] (x y : Fin n → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n => |x k - y k|) =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n => |y k - x k|) := by
  congr 1
  ext k
  exact abs_sub_comm (x k) (y k)

lemma ochevidno_linf_triangle (n : ℕ) [NeZero n] (x y z : Fin n → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n => |x k - z k|) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n => |x k - y k|) +
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n => |y k - z k|) := by
  rw [Finset.sup'_le_iff]
  intro k hk
  calc |x k - z k|
      ≤ |x k - y k| + |y k - z k| := abs_sub_le (x k) (y k) (z k)
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |x i - y i|) +
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |y i - z i|) :=
        add_le_add
          (Finset.le_sup' (fun i : Fin n => |x i - y i|) hk)
          (Finset.le_sup' (fun i : Fin n => |y i - z i|) hk)

lemma ochevidno_linf_eq_pi_dist (n : ℕ) [NeZero n] (x y : Fin n → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n => |x k - y k|) = dist x y := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro k _
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y k
  · rw [dist_pi_le_iff (ochevidno_linf_nonneg n x y)]
    intro k
    rw [Real.dist_eq]
    exact Finset.le_sup' (fun i : Fin n => |x i - y i|) (Finset.mem_univ k)
