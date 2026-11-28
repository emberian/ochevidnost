import Ochevidnost.Probe
import Ochevidnost.InfoEnv.Analysis
import Ochevidnost.KolmogorovFominCh2S1Frontier

/-!
# Колмогоров–Фомин, глава II, § 1, с. 59–61: страницы, которых движок не видел

The rest of item 1 of the section: the proof of Hölder's inequality from the
picture, the proof of Minkowski's inequality, the remarks after it, example 11
and the subspace construction. The evidence engine was frozen (tag
`engine-v1-frozen`) before these pages were transcribed.

Each printed step is a Lean statement. A probe named `….bare` sees only the
standing assumptions of the step. A probe named `….book` sees in addition the
earlier facts the text itself points to at that step, as local hypotheses. The
proof that follows the probes is editorial: it keeps the file free of `sorry`
and may use Mathlib where the book's route was refused; it is never visible to
a probe.
-/

open scoped BigOperators
open Finset (range)
set_option maxHeartbeats 2000000

frontier_source "../../texts/kolmogorov_fomin_ch2_s1_pp59_61_verbatim.och" fingerprint 7805691477089974881

local allow_unused_tactic Ochevidnost.Probe.frontierProbe

noncomputable section
namespace Ochevidnost.KFHeldout
open Ochevidnost.KFFrontier

variable {n : ℕ}

/-- Formula (14), p. 58, as a statement about two vectors: the text speaks of it
being «выполнено для каких-либо двух векторов». -/
def Holder14 (p q : ℝ) (a b : Fin n → ℝ) : Prop :=
  ∑ k, |a k * b k| ≤ (∑ k, |a k| ^ p) ^ (1 / p) * (∑ k, |b k| ^ q) ^ (1 / q)

/-! ### Editorial arithmetic of the exponents (15) -/

private theorem conjugate {p q : ℝ} (hp : 1 < p) (h15 : 1 / p + 1 / q = 1) :
    p.HolderConjugate q :=
  Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using h15⟩

private theorem sum_eq_prod {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1) :
    q + p = p * q := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  field_simp at h15
  linarith

/-! ### Hölder's inequality (pp. 58–59) -/

/-- «Это значит, что если оно выполнено для каких-либо двух векторов a и b, то
оно выполнено и для векторов λa и μb, где λ и μ — произвольные числа.» -/
theorem holder_homogeneous {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1)
    (a b : Fin n → ℝ) (lam mu : ℝ) (h : Holder14 p q a b) :
    Holder14 p q (fun k => lam * a k) (fun k => mu * b k) := by
  frontier_probe "59.homogeneous" expect "----" "-----" lines 1-1
  have e := KFFrontier.holder_homogeneous a b (conjugate hp h15) lam mu
  unfold Holder14 at h ⊢
  change (∑ k, |(lam * a k) * (mu * b k)|) ≤
    (∑ k, |lam * a k| ^ p) ^ (1 / p) * (∑ k, |mu * b k| ^ q) ^ (1 / q)
  rw [e.1, e.2]
  exact mul_le_mul_of_nonneg_left h (by positivity)

text_fact holder_homogeneous

/-- «Поэтому неравенство (14) достаточно доказать для случая, когда … (16).»
The editorial proof does not perform the normalisation (which divides by a sum
that may vanish); it takes the conclusion from Mathlib. -/
theorem holder_of_normalized {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1)
    (h17 : ∀ a b : Fin n → ℝ, ∑ k, |a k| ^ p = 1 → ∑ k, |b k| ^ q = 1 →
      ∑ k, |a k * b k| ≤ 1) :
    ∀ a b : Fin n → ℝ, Holder14 p q a b := by
  frontier_probe "59.reduce.bare" expect "----" "-----" lines 1-2
  have homogeneous := fun (a b : Fin n → ℝ) (lam mu : ℝ) =>
    holder_homogeneous hp hq h15 a b lam mu
  frontier_probe "59.reduce.book" expect "----" "-----" lines 1-2
  intro a b
  exact Ochevidnost.InfoEnv.holder n a b (conjugate hp h15)

text_fact holder_of_normalized

/-- «…кривую, определяемую уравнением η = ξ^(p−1) (ξ > 0), или, что то же самое,
уравнением ξ = η^(q−1)». -/
theorem curve {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1)
    (ξ η : ℝ) (hξ : 0 < ξ) (hη : 0 < η) : η = ξ ^ (p - 1) ↔ ξ = η ^ (q - 1) := by
  frontier_probe "59.curve" expect "----" "-----" lines 5-5
  have h := sum_eq_prod hp hq h15
  have key : (p - 1) * (q - 1) = 1 := by linear_combination (-1 : ℝ) * h
  constructor
  · rintro rfl
    rw [← Real.rpow_mul hξ.le, key, Real.rpow_one]
  · rintro rfl
    rw [← Real.rpow_mul hη.le, mul_comm, key, Real.rpow_one]

text_fact curve

/-- «Вычислим площади S₁ и S₂». One statement serves both lines. -/
theorem area {r : ℝ} (hr : 1 < r) (a : ℝ) (ha : 0 < a) :
    ∫ ξ in (0 : ℝ)..a, ξ ^ (r - 1) = a ^ r / r := by
  frontier_probe "59.area" expect "----" "-----" lines 7-9
  rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel,
    Real.zero_rpow (by linarith), sub_zero]

/-- «Из рисунка ясно, что при любом выборе положительных значений a и b будет
S₁ + S₂ ⩾ ab.» The two areas are the integrals of the next two lines. The
editorial proof computes them and takes the numerical inequality from Mathlib:
it does not read the picture. -/
theorem picture {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * b ≤ (∫ ξ in (0 : ℝ)..a, ξ ^ (p - 1)) + ∫ η in (0 : ℝ)..b, η ^ (q - 1) := by
  frontier_probe "59.picture.bare" expect "----" "-----" lines 6-6
  have same_curve := curve hp hq h15
  frontier_probe "59.picture.book" expect "----" "-----" lines 5-6
  rw [area hp a ha, area hq b hb]
  exact Real.young_inequality_of_nonneg ha.le hb.le (conjugate hp h15)

text_fact picture

text_fact area

/-- «Таким образом, справедливо числовое неравенство ab ⩽ a^p/p + b^q/q.» -/
theorem young {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b ≤ a ^ p / p + b ^ q / q := by
  frontier_probe "59.young.bare" expect "----" "-----" lines 10-11
  have areas := picture hp hq h15 a b ha hb
  have s₁ := area hp a ha
  have s₂ := area hq b hb
  frontier_probe "59.young.book" expect "-123" "-1234" lines 6-11
  linarith

text_fact young

/-- «Заменив здесь a на |a_k| и b на |b_k| и суммируя по k от 1 до n, получим,
учитывая (15) и (16), …» The numerical inequality was obtained for positive a
and b; |a_k| and |b_k| may vanish. The third probe is given the termwise
inequality for all k. -/
theorem normalized_sum {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1)
    (a b : Fin n → ℝ) (h16a : ∑ k, |a k| ^ p = 1) (h16b : ∑ k, |b k| ^ q = 1) :
    ∑ k, |a k * b k| ≤ 1 := by
  frontier_probe "59.sum.bare" expect "----" "-----" lines 12-13
  have numerical := fun (u v : ℝ) (hu : 0 < u) (hv : 0 < v) => young hp hq h15 u v hu hv
  frontier_probe "59.sum.book" expect "----" "-----" lines 10-13
  have termwise : ∀ k, |a k * b k| ≤ |a k| ^ p / p + |b k| ^ q / q := fun k => by
    rw [abs_mul]
    exact Real.young_inequality_of_nonneg (abs_nonneg _) (abs_nonneg _) (conjugate hp h15)
  frontier_probe "59.sum.termwise" expect "----" "-----" lines 10-13
  calc ∑ k, |a k * b k| ≤ ∑ k, (|a k| ^ p / p + |b k| ^ q / q) :=
        Finset.sum_le_sum fun k _ => termwise k
    _ = (∑ k, |a k| ^ p) / p + (∑ k, |b k| ^ q) / q := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    _ = 1 := by rw [h16a, h16b]; exact h15

text_fact normalized_sum

/-- «Неравенство (17), а следовательно, и общее неравенство (14) доказаны.» -/
theorem holder {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1) :
    ∀ a b : Fin n → ℝ, Holder14 p q a b := by
  frontier_probe "59.holder.bare" expect "----" "-----" lines 14-14
  have reduction := holder_of_normalized (n := n) hp hq h15
  have normalized := fun (a b : Fin n → ℝ) => normalized_sum hp hq h15 a b
  frontier_probe "59.holder.book" expect "--23" "01234" lines 1-14
  exact reduction normalized

text_fact holder

/-- «При p = 2 неравенство Гёльдера (14) переходит в неравенство
Коши–Буняковского (4).» The editorial proof takes (4) from Mathlib and does not
use the hypothesis. -/
theorem holder_two_gives_cauchy (H : ∀ a b : Fin n → ℝ, Holder14 2 2 a b)
    (a b : Fin n → ℝ) : (∑ k, a k * b k) ^ 2 ≤ (∑ k, a k ^ 2) * (∑ k, b k ^ 2) := by
  frontier_probe "59.p2" expect "----" "----4" lines 15-15
  exact Ochevidnost.InfoEnv.cauchy_bunyakovsky a b

text_fact holder_two_gives_cauchy

/-! ### Minkowski's inequality (pp. 59–60) -/

/-- «Для этого рассмотрим тождество …» -/
theorem split_power {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    (|a| + |b|) ^ p = (|a| + |b|) ^ (p - 1) * |a| + (|a| + |b|) ^ (p - 1) * |b| := by
  frontier_probe "59.identity" expect "----" "-----" lines 17-18
  rw [← mul_add, ← Real.rpow_add_one' (by positivity) (by linarith), sub_add_cancel]

text_fact split_power

/-- «Заменяя в написанном тождестве a на a_k и b на b_k и суммируя по k от 1 до
n, получим …» -/
theorem split_power_sum {p : ℝ} (hp : 1 < p) (a b : Fin n → ℝ) :
    ∑ k, (|a k| + |b k|) ^ p =
      ∑ k, (|a k| + |b k|) ^ (p - 1) * |a k| + ∑ k, (|a k| + |b k|) ^ (p - 1) * |b k| := by
  frontier_probe "59.identity.sum.bare" expect "----" "-----" lines 19-20
  have identity := split_power hp
  frontier_probe "59.identity.sum.book" expect "--23" "-----" lines 17-20
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => identity (a k) (b k)

text_fact split_power_sum

/-- «…учитывая, что (p − 1)q = p». -/
theorem exponent {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1) :
    (p - 1) * q = p := by
  frontier_probe "60.exponent" expect "----" "---34" lines 22-22
  linear_combination (-1 : ℝ) * sum_eq_prod hp hq h15

text_fact exponent

/-- «Применяя теперь к каждой из двух сумм, стоящих справа, неравенство Гёльдера
и учитывая, что (p − 1)q = p, получим …» -/
theorem holder_twice {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1)
    (a b : Fin n → ℝ) :
    ∑ k, (|a k| + |b k|) ^ p ≤ (∑ k, (|a k| + |b k|) ^ p) ^ (1 / q) *
      ((∑ k, |a k| ^ p) ^ (1 / p) + (∑ k, |b k| ^ p) ^ (1 / p)) := by
  frontier_probe "60.holderTwice.bare" expect "----" "-----" lines 22-23
  have identity := split_power_sum hp a b
  have holder14 := holder (n := n) hp hq h15
  have exponent := exponent hp hq h15
  frontier_probe "60.holderTwice.book" expect "----" "-----" lines 19-23
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, ∀ k, w k = (|a k| + |b k|) ^ (p - 1) := ⟨_, fun _ => rfl⟩
  have w0 (k) : 0 ≤ w k := by rw [hw]; positivity
  have key (k) : |w k| ^ q = (|a k| + |b k|) ^ p := by
    rw [abs_of_nonneg (w0 k), hw, ← Real.rpow_mul (by positivity), exponent]
  have H (v : Fin n → ℝ) : ∑ k, (|a k| + |b k|) ^ (p - 1) * |v k| ≤
      (∑ k, (|a k| + |b k|) ^ p) ^ (1 / q) * (∑ k, |v k| ^ p) ^ (1 / p) := by
    have h := holder14 v w
    unfold Holder14 at h
    have e (k) : |v k * w k| = (|a k| + |b k|) ^ (p - 1) * |v k| := by
      rw [abs_mul, abs_of_nonneg (w0 k), hw, mul_comm]
    simp only [e, key] at h
    exact h.trans_eq (mul_comm _ _)
  calc ∑ k, (|a k| + |b k|) ^ p = _ := identity
    _ ≤ _ := add_le_add (H a) (H b)
    _ = _ := (mul_add _ _ _).symm

text_fact holder_twice

/-- The display after «получим» on p. 60 exactly as printed in the 7th edition
(2009): its left side carries no exponent. -/
def PrintedDivision (p : ℝ) (a b : Fin n → ℝ) : Prop :=
  ∑ k, (|a k| + |b k|) ^ p ≤ (∑ k, |a k| ^ p) ^ (1 / p) + (∑ k, |b k| ^ p) ^ (1 / p)

/-- The printed display is false at n = 1, p = q = 2, a = (2), b = (0): 4 ⩽ 2. -/
theorem printed_division_false : ¬ ∀ a b : Fin 1 → ℝ, PrintedDivision 2 a b := by
  intro h
  have h := h (fun _ => 2) (fun _ => 0)
  unfold PrintedDivision at h
  simp only [Finset.univ_unique, Finset.sum_singleton, abs_zero, add_zero] at h
  have e1 : |(2 : ℝ)| ^ (2 : ℝ) = 4 := by
    rw [abs_of_pos (by norm_num), Real.rpow_two]; norm_num
  have e2 : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have e3 : ((0 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = 0 := by
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  rw [e1, e2, e3] at h
  norm_num at h

#frontier_question frontier_probe "60.divide.printed" expect "----" "-----" lines 22-27 for
  ∀ (n : ℕ) (p q : ℝ) (a b : Fin n → ℝ), 1 < p → 1 < q → 1 / p + 1 / q = 1 →
    (∑ k, (|a k| + |b k|) ^ p ≤ (∑ k, (|a k| + |b k|) ^ p) ^ (1 / q) *
      ((∑ k, |a k| ^ p) ^ (1 / p) + (∑ k, |b k| ^ p) ^ (1 / p))) →
    PrintedDivision p a b

/-- «Деля обе части этого неравенства на … получим …», with the exponent 1/p
restored on the left. The division needs the divisor to be nonzero; the
editorial proof treats the zero case separately. -/
theorem division {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1)
    (a b : Fin n → ℝ) :
    (∑ k, (|a k| + |b k|) ^ p) ^ (1 / p) ≤
      (∑ k, |a k| ^ p) ^ (1 / p) + (∑ k, |b k| ^ p) ^ (1 / p) := by
  frontier_probe "60.divide.bare" expect "----" "-----" lines 24-27
  have before := holder_twice hp hq h15 a b
  frontier_probe "60.divide.book" expect "----" "-----" lines 22-27
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have hS : 0 ≤ ∑ k, (|a k| + |b k|) ^ p := Finset.sum_nonneg fun k _ => by positivity
  have hA : 0 ≤ (∑ k, |a k| ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun k _ => by positivity) _
  have hB : 0 ≤ (∑ k, |b k| ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun k _ => by positivity) _
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ k, (|a k| + |b k|) ^ p := ⟨_, rfl⟩
  rw [← hSdef] at before hS ⊢
  rcases hS.eq_or_lt with hz | hpos
  · rw [← hz, Real.zero_rpow (by positivity)]
    exact add_nonneg hA hB
  · apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hpos (1 / q))).mp
    rw [← Real.rpow_add hpos, h15, Real.rpow_one, mul_comm _ (S ^ (1 / q))]
    exact before

text_fact division

/-- «…откуда сразу следует неравенство (13).» -/
theorem minkowski {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1)
    (a b : Fin n → ℝ) :
    (∑ k, |a k + b k| ^ p) ^ (1 / p) ≤
      (∑ k, |a k| ^ p) ^ (1 / p) + (∑ k, |b k| ^ p) ^ (1 / p) := by
  frontier_probe "60.minkowski.bare" expect "----" "-----" lines 28-28
  have divided := division hp hq h15 a b
  frontier_probe "60.minkowski.book" expect "----" "---34" lines 24-28
  have p0 : 0 < p := by linarith
  refine le_trans ?_ divided
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => by positivity) _ (by positivity)
  exact Finset.sum_le_sum fun k _ =>
    Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) p0.le

text_fact minkowski

/-- «Тем самым установлена аксиома треугольника в пространстве ℝ_pⁿ.» The
substitution y_k − x_k = a_k, z_k − y_k = b_k is the one printed on p. 58. -/
theorem power_metric_triangle {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (h15 : 1 / p + 1 / q = 1)
    (x y z : Fin n → ℝ) :
    finitePowerDist p x z ≤ finitePowerDist p x y + finitePowerDist p y z := by
  frontier_probe "60.triangle.bare" expect "----" "-----" lines 29-29
  have minkowski13 := fun (a b : Fin n → ℝ) => minkowski hp hq h15 a b
  frontier_probe "60.triangle.book" expect "----" "---34" lines 28-29
  have e (k : Fin n) : z k - x k = (y k - x k) + (z k - y k) := by ring
  simpa only [finitePowerDist, e] using minkowski13 (fun k => y k - x k) (fun k => z k - y k)

text_fact power_metric_triangle

/-! ### Remarks after the proof (p. 60) -/

/-- «…превращается в евклидову метрику (пример 3) при p = 2…» -/
theorem power_two_is_euclidean (x y : Fin n → ℝ) :
    finitePowerDist 2 x y = euclideanDist x y := by
  frontier_probe "60.p2" expect "----" "-----" lines 30-30
  simp only [finitePowerDist, euclideanDist, Real.sqrt_eq_rpow, Real.rpow_two, sq_abs]

text_fact power_two_is_euclidean

/-- «…и в метрику примера 4 при p = 1.» Formula (5) is printed with
x_k − y_k, formula (12) with y_k − x_k. -/
theorem power_one_is_example4 (x y : Fin n → ℝ) :
    finitePowerDist 1 x y = l1Distance x y := by
  frontier_probe "60.p1" expect "----" "---34" lines 30-30
  simp only [finitePowerDist, l1Distance, Real.rpow_one, div_one, abs_sub_comm]

text_fact power_one_is_example4

-- «Можно показать, что … является предельным случаем …»: stated without proof
-- in the text and without proof here.
#frontier_question frontier_probe "60.limit" expect "----" "-----" lines 31-34 for
  ∀ (n : ℕ) [NeZero n] (x y : Fin n → ℝ),
    Filter.Tendsto (fun p : ℝ => finitePowerDist p x y) Filter.atTop
      (nhds (linfDistance x y))

-- «Из неравенства … легко выводится и интегральное неравенство Гёльдера …,
-- справедливое для любых функций x(t) и y(t), для которых стоящие справа
-- интегралы имеют смысл.» Asked for continuous functions on a ⩽ b; stated
-- without proof in the text and without proof here.
#frontier_question frontier_probe "60.integralHolder.bare" expect "----" "-----" lines 35-39 for
  ∀ (p q a b : ℝ) (x y : C(ℝ, ℝ)), 1 < p → 1 < q → 1 / p + 1 / q = 1 → a ≤ b →
    ∫ t in a..b, |x t * y t| ≤
      (∫ t in a..b, |x t| ^ p) ^ (1 / p) * (∫ t in a..b, |y t| ^ q) ^ (1 / q)

#frontier_question frontier_probe "60.integralHolder.book" expect "----" "-----" lines 35-39 for
  ∀ (p q a b : ℝ) (x y : C(ℝ, ℝ)), 1 < p → 1 < q → 1 / p + 1 / q = 1 → a ≤ b →
    (∀ u v : ℝ, 0 < u → 0 < v → u * v ≤ u ^ p / p + v ^ q / q) →
    ∫ t in a..b, |x t * y t| ≤
      (∫ t in a..b, |x t| ^ p) ^ (1 / p) * (∫ t in a..b, |y t| ^ q) ^ (1 / q)

-- «Отсюда в свою очередь получается интегральное неравенство Минковского …»
#frontier_question frontier_probe "60.integralMinkowski.book" expect "----" "-----" lines 40-41 for
  ∀ (p q a b : ℝ) (x y : C(ℝ, ℝ)), 1 < p → 1 < q → 1 / p + 1 / q = 1 → a ≤ b →
    (∀ u v : C(ℝ, ℝ), ∫ t in a..b, |u t * v t| ≤
      (∫ t in a..b, |u t| ^ p) ^ (1 / p) * (∫ t in a..b, |v t| ^ q) ^ (1 / q)) →
    (∫ t in a..b, |x t + y t| ^ p) ^ (1 / p) ≤
      (∫ t in a..b, |x t| ^ p) ^ (1 / p) + (∫ t in a..b, |y t| ^ p) ^ (1 / p)

/-! ### Example 11: the space l_p (p. 61) -/

/-- Formula (18). Printed coordinate 1 is coordinate 0 in ℕ. -/
def lpDist (p : ℝ) (x y : ℕ → ℝ) : ℝ := (∑' k, |y k - x k| ^ p) ^ (1 / p)

/-- Inequality (13) for every p ⩾ 1 (p. 58 for p = 1, p. 60 for p > 1), written
with the first m coordinates of two sequences. Editorial transposition. -/
theorem minkowski_all {p : ℝ} (hp : 1 ≤ p) (m : ℕ) (a b : ℕ → ℝ) :
    (∑ k ∈ range m, |a k + b k| ^ p) ^ (1 / p) ≤
      (∑ k ∈ range m, |a k| ^ p) ^ (1 / p) + (∑ k ∈ range m, |b k| ^ p) ^ (1 / p) := by
  have fin : ∀ a b : Fin m → ℝ, (∑ k, |a k + b k| ^ p) ^ (1 / p) ≤
      (∑ k, |a k| ^ p) ^ (1 / p) + (∑ k, |b k| ^ p) ^ (1 / p) := by
    rcases hp.eq_or_lt with rfl | hp'
    · exact power_one_triangle
    · have hq : 1 < p / (p - 1) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      have h15 : 1 / p + 1 / (p / (p - 1)) = 1 := by
        have : p ≠ 0 := by linarith
        field_simp
        ring
      exact minkowski hp' hq h15
  simpa only [← Fin.sum_univ_eq_sum_range] using fin (fun k => a k) (fun k => b k)

text_fact minkowski_all

/-- «В силу неравенства Минковского (13) имеем при любом n …» -/
theorem lp_partial {p : ℝ} (hp : 1 ≤ p) (x y : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range m, |y k - x k| ^ p) ^ (1 / p) ≤
      (∑ k ∈ range m, |x k| ^ p) ^ (1 / p) + (∑ k ∈ range m, |y k| ^ p) ^ (1 / p) := by
  frontier_probe "61.partial.bare" expect "----" "-----" lines 48-49
  have minkowski13 := minkowski_all hp
  frontier_probe "61.partial.book" expect "----" "-----" lines 48-49
  have h := minkowski13 m (fun k => -x k) y
  simpa only [abs_neg, neg_add_eq_sub] using h

text_fact lp_partial

/-- «Так как, по предположению, ряды … сходятся, то, переходя к пределу при
n → ∞, получим … (19).» The final «< ∞» is the convergence of the series on
the left. -/
theorem lp_limit {p : ℝ} (hp : 1 ≤ p) (x y : ℕ → ℝ)
    (hx : Summable fun k => |x k| ^ p) (hy : Summable fun k => |y k| ^ p) :
    Summable (fun k => |y k - x k| ^ p) ∧
      (∑' k, |y k - x k| ^ p) ^ (1 / p) ≤
        (∑' k, |x k| ^ p) ^ (1 / p) + (∑' k, |y k| ^ p) ^ (1 / p) := by
  frontier_probe "61.limit.bare" expect "----" "-----" lines 50-53
  have finite := fun m => lp_partial hp x y m
  frontier_probe "61.limit.book" expect "----" "-----" lines 48-53
  have p0 : 0 < p := by linarith
  have nx : ∀ k, 0 ≤ |x k| ^ p := fun k => by positivity
  have ny : ∀ k, 0 ≤ |y k| ^ p := fun k => by positivity
  have nd : ∀ k, 0 ≤ |y k - x k| ^ p := fun k => by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = (∑' k, |x k| ^ p) ^ (1 / p) + (∑' k, |y k| ^ p) ^ (1 / p) :=
    ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact add_nonneg (Real.rpow_nonneg (tsum_nonneg nx) _) (Real.rpow_nonneg (tsum_nonneg ny) _)
  rw [← hC]
  have bound (m : ℕ) : ∑ k ∈ range m, |y k - x k| ^ p ≤ C ^ p := by
    have h1 : (∑ k ∈ range m, |y k - x k| ^ p) ^ (1 / p) ≤ C := by
      rw [hC]
      refine (finite m).trans (add_le_add ?_ ?_)
      · exact Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => nx k)
          (hx.sum_le_tsum _ fun k _ => nx k) (by positivity)
      · exact Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => ny k)
          (hy.sum_le_tsum _ fun k _ => ny k) (by positivity)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun k _ => nd k) _) h1 p0.le
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun k _ => nd k), one_div,
      inv_mul_cancel₀ p0.ne', Real.rpow_one] at h2
  have hs : Summable fun k => |y k - x k| ^ p := summable_of_sum_range_le nd bound
  refine ⟨hs, ?_⟩
  have h3 : ∑' k, |y k - x k| ^ p ≤ C ^ p := hs.tsum_le_of_sum_range_le bound
  have h4 := Real.rpow_le_rpow (tsum_nonneg nd) h3 (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul hC0, mul_one_div_cancel p0.ne', Real.rpow_one] at h4

text_fact lp_limit

/-- «Одновременно неравенство (19) показывает, что в l_p выполнена аксиома
треугольника.» -/
theorem lp_triangle {p : ℝ} (hp : 1 ≤ p) (x y z : ℕ → ℝ)
    (hx : Summable fun k => |x k| ^ p) (hy : Summable fun k => |y k| ^ p)
    (hz : Summable fun k => |z k| ^ p) :
    lpDist p x z ≤ lpDist p x y + lpDist p y z := by
  frontier_probe "61.triangle.bare" expect "----" "-----" lines 55-55
  have h19 := fun (u v : ℕ → ℝ) (hu : Summable fun k => |u k| ^ p)
    (hv : Summable fun k => |v k| ^ p) => lp_limit hp u v hu hv
  frontier_probe "61.triangle.book" expect "----" "-----" lines 53-55
  have sxy : Summable fun k => |x k - y k| ^ p := (h19 y x hy hx).1
  have syz : Summable fun k => |z k - y k| ^ p := (h19 y z hy hz).1
  have h := (h19 (fun k => x k - y k) (fun k => z k - y k) sxy syz).2
  have e (k : ℕ) : z k - y k - (x k - y k) = z k - x k := by ring
  have e2 (k : ℕ) : |x k - y k| = |y k - x k| := abs_sub_comm _ _
  simp only [e, e2] at h
  simpa only [lpDist] using h

text_fact lp_triangle

/-- «Остальные аксиомы очевидны»: symmetry. -/
theorem lp_symm (p : ℝ) (x y : ℕ → ℝ) : lpDist p x y = lpDist p y x := by
  frontier_probe "61.symm" expect "---3" "---34" lines 56-56
  simp only [lpDist, abs_sub_comm]

text_fact lp_symm

/-- «Остальные аксиомы очевидны»: ρ(x, y) = 0 exactly when x = y. -/
theorem lp_eq_zero {p : ℝ} (hp : 1 ≤ p) (x y : ℕ → ℝ)
    (hx : Summable fun k => |x k| ^ p) (hy : Summable fun k => |y k| ^ p) :
    lpDist p x y = 0 ↔ x = y := by
  frontier_probe "61.zero.bare" expect "----" "-----" lines 56-56
  have hs := (lp_limit hp x y hx hy).1
  frontier_probe "61.zero.book" expect "----" "-----" lines 54-56
  have p0 : 0 < p := by linarith
  have nd : ∀ k, 0 ≤ |y k - x k| ^ p := fun k => by positivity
  rw [lpDist, Real.rpow_eq_zero (tsum_nonneg nd) (by positivity), ← hs.hasSum_iff,
    hasSum_zero_iff_of_nonneg nd]
  constructor
  · intro h
    funext k
    have hk := congrFun h k
    simp only [Pi.zero_apply] at hk
    rw [Real.rpow_eq_zero (abs_nonneg _) p0.ne', abs_eq_zero, sub_eq_zero] at hk
    exact hk.symm
  · rintro rfl
    funext k
    simp only [sub_self, abs_zero, Pi.zero_apply]
    exact Real.zero_rpow p0.ne'

text_fact lp_eq_zero

/-! ### Subspaces (p. 61) -/

/-- «Тогда M с той же функцией ρ(x, y), которую мы считаем теперь определенной
для x и y из M, тоже представляет собой метрическое пространство». -/
def subspace {X : Type*} (R : KolmogorovMetricOn X) (M : Set X) : KolmogorovMetricOn M where
  ρ x y := R.ρ x y
  nonneg x y := by
    frontier_probe "61.sub.nonneg" expect "----" "-----" lines 58-59
    exact R.nonneg x y
  eq_zero x y := by
    frontier_probe "61.sub.1" expect "----" "-----" lines 58-59
    exact (R.eq_zero x y).trans Subtype.ext_iff.symm
  symm x y := by
    frontier_probe "61.sub.2" expect "----" "-----" lines 58-59
    exact R.symm x y
  triangle x y z := by
    frontier_probe "61.sub.3" expect "----" "-----" lines 58-59
    exact R.triangle x y z

end Ochevidnost.KFHeldout
