module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.MeanInequalities

/-!
# Именованные ссылки из анализа

Формула (4) на с. 55 дана здесь в той форме, в какой её цитирует книга.
Для применения к конкретным векторам служит явная ссылка
`ochevidno [using Ochevidnost.InfoEnv.cauchy_bunyakovsky a b]`.
-/

public section

namespace Ochevidnost.InfoEnv

open scoped BigOperators

/-- Неравенство Коши–Буняковского, формула (4). -/
theorem cauchy_bunyakovsky {n : ℕ} (a b : Fin n → ℝ) :
    (∑ k, a k * b k) ^ 2 ≤ (∑ k, a k ^ 2) * (∑ k, b k ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

/-- Неравенство Гёльдера для сопряжённых показателей, пример 10. -/
theorem holder (n : ℕ) (a b : Fin n → ℝ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    (∑ k, |a k * b k|) ≤
      (∑ k, |a k| ^ p) ^ (1 / p) * (∑ k, |b k| ^ q) ^ (1 / q) := by
  simpa only [abs_abs, abs_mul] using
    Real.inner_le_Lp_mul_Lq Finset.univ (fun k => |a k|) (fun k => |b k|) hpq

end Ochevidnost.InfoEnv
