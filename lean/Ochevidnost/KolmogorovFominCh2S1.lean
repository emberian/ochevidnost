import Mathlib
import Ochevidnost.Tactic

set_option autoImplicit false

/-! Elaborated from `texts/kolmogorov_fomin_ch2_s1.och` by ochevidnost -/
noncomputable section
open Classical Set Finset BigOperators

/-!
Формализация понятия метрического пространства и основных примеров метрических пространств .
-/

/-- Определение (`метрический пространство`): пара `(X, ρ)`, состоящая из носителя `X` и функции `ρ`. -/
structure KolmogorovMetricSpace.{u} where
  X : Type u
  ρ : X → X → ℝ
  dist_nonneg : ∀ (x y : X), 0 ≤ ρ x y
  eq_of_dist_eq_zero_iff : ∀ (x y : X), ((ρ x y) = 0) ↔ (x = y)
  «аксиома_симметрии» : ∀ (x y : X), (ρ x y) = (ρ y x)
  «аксиома_треугольника» : ∀ (x y z : X), (ρ x z) ≤ ((ρ x y) + (ρ y z))

/-- Замечание о полноте аксиом 1)–3): неотрицательность расстояния вытекает из аксиом тождества, симметрии и треугольника. -/
theorem dist_nonneg_of_axioms_1_2_3.{u} {X : Type u} (ρ : X → X → ℝ)
    (h1 : ∀ x y : X, ρ x y = 0 ↔ x = y)
    (h2 : ∀ x y : X, ρ x y = ρ y x)
    (h3 : ∀ x y z : X, ρ x z ≤ ρ x y + ρ y z)
    (x y : X) : 0 ≤ ρ x y := by
  have hxx : ρ x x = 0 := (h1 x x).mpr rfl
  have htri : ρ x x ≤ ρ x y + ρ y x := h3 x y x
  have hsym : ρ y x = ρ x y := h2 y x
  ochevidno

-- Обозначение метрического пространства одной буквой: Rel(Eq, Ident("R"), Tuple([Ident("X"), Ident("ρ")]))

/-- Коэрсия носителя (`метрический пространство` -> `запас точка`): обозначаем метрическое пространство тем же символом, что и запас точек `X`. -/
instance KolmogorovMetricSpace.instCoeSort.{u} : CoeSort KolmogorovMetricSpace.{u} (Type u) := ⟨KolmogorovMetricSpace.X⟩

/-- Метрика в смысле Колмогорова–Фомина на фиксированном носителе `X` и точная двусторонняя эквивалентность (`≃`) со структурой `MetricSpace X` в Mathlib. -/
structure KolmogorovMetricOn.{u} (X : Type u) where
  ρ : X → X → ℝ
  dist_nonneg : ∀ (x y : X), 0 ≤ ρ x y
  eq_of_dist_eq_zero_iff : ∀ (x y : X), ρ x y = 0 ↔ x = y
  «аксиома_симметрии» : ∀ (x y : X), ρ x y = ρ y x
  «аксиома_треугольника» : ∀ (x y z : X), ρ x z ≤ ρ x y + ρ y z

def KolmogorovMetricOn.equivMathlib.{u} (X : Type u) : KolmogorovMetricOn.{u} X ≃ MetricSpace X where
  toFun M := {
    dist := M.ρ
    dist_self := fun x => (M.eq_of_dist_eq_zero_iff x x).mpr rfl
    dist_comm := M.«аксиома_симметрии»
    dist_triangle := M.«аксиома_треугольника»
    eq_of_dist_eq_zero := fun {x y} h => (M.eq_of_dist_eq_zero_iff x y).mp h
  }
  invFun MS := by
    letI : MetricSpace X := MS
    exact {
      ρ := dist
      dist_nonneg := fun _ _ => _root_.dist_nonneg
      eq_of_dist_eq_zero_iff := fun x y => _root_.dist_eq_zero
      «аксиома_симметрии» := _root_.dist_comm
      «аксиома_треугольника» := _root_.dist_triangle
    }
  left_inv M := by cases M; rfl
  right_inv MS := MetricSpace.ext rfl

abbrev KolmogorovMetricSpace.toMathlibMetricSpace.{u} (R : KolmogorovMetricSpace.{u}) : MetricSpace R.X :=
  (KolmogorovMetricOn.equivMathlib R.X).toFun {
    ρ := R.ρ
    dist_nonneg := R.dist_nonneg
    eq_of_dist_eq_zero_iff := R.eq_of_dist_eq_zero_iff
    «аксиома_симметрии» := R.«аксиома_симметрии»
    «аксиома_треугольника» := R.«аксиома_треугольника»
  }

def KolmogorovMetricSpace.ofMathlibMetricSpace.{u} (X : Type u) [MS : MetricSpace X] : KolmogorovMetricSpace.{u} :=
  let M := (KolmogorovMetricOn.equivMathlib X).invFun MS
  { X := X, ρ := M.ρ, dist_nonneg := M.dist_nonneg,
    eq_of_dist_eq_zero_iff := M.eq_of_dist_eq_zero_iff,
    «аксиома_симметрии» := M.«аксиома_симметрии»,
    «аксиома_треугольника» := M.«аксиома_треугольника» }

/-- Пример 1 (Колмогоров–Фомин, Гл. II, § 1, с. 55): метрическое пространство изолированных точек. -/
def «пространство_изолированных_точек».{u} (X : Type u) : KolmogorovMetricSpace.{u} where
  X := X
  ρ x y := (if x = y then (0 : ℝ) else (1 : ℝ))
  dist_nonneg := by intro x y; ochevidno
  eq_of_dist_eq_zero_iff := by intro x y; ochevidno
  «аксиома_симметрии» := by intro x y; ochevidno
  «аксиома_треугольника» := by intro x y z; ochevidno

/-- Пример 2 (`ℝ¹`, Колмогоров–Фомин, Гл. II, § 1, с. 55): вещественная прямая с расстоянием `ρ(x, y) = |x - y|`. -/
def «пример_Прямая» : KolmogorovMetricSpace.{0} where
  X := ℝ
  ρ x y := |(x - y)|
  dist_nonneg := by intro x y; ochevidno
  eq_of_dist_eq_zero_iff := by intro x y; ochevidno
  «аксиома_симметрии» := by intro x y; ochevidno
  «аксиома_треугольника» := by intro x y z; ochevidno

/-- Онтологическая проверка для `пример_Евклидово` (`FM4`: неотрицательность подкоренного выражения `0 ≤ ∑ (y_k - x_k)^2`). -/
lemma «пример_Евклидово_radicand_nonneg» (n : ℕ) (x y : Fin n → ℝ) : 0 ≤ (∑ k : Fin n, (((y k) - (x k)) ^ 2)) := by
  ochevidno

/-- Тождество Лагранжа (Колмогоров–Фомин, Гл. II, § 1, с. 55, сноска 1):
    `(∑ a_k b_k)^2 = (∑ a_k^2)(∑ b_k^2) - (1/2) ∑_i ∑_j (a_i b_j - b_i a_j)^2`. -/
theorem «пример_Евклидово_lagrange_identity» (n : ℕ) (a b : Fin n → ℝ) :
    (∑ k : Fin n, a k * b k) ^ 2 =
      (∑ k : Fin n, (a k) ^ 2) * (∑ k : Fin n, (b k) ^ 2) -
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (a i * b j - b i * a j) ^ 2 := by
  have sep (c d : Fin n → ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, c i * d j) = (∑ i : Fin n, c i) * (∑ j : Fin n, d j) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have point (i j : Fin n) : (a i * b j - b i * a j) ^ 2 =
      (a i) ^ 2 * (b j) ^ 2 + (b i) ^ 2 * (a j) ^ 2 -
      ((a i * b i) * (a j * b j) + (a i * b i) * (a j * b j)) := by ring
  simp_rw [point]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sep (fun i => (a i) ^ 2) (fun j => (b j) ^ 2),
      sep (fun i => (b i) ^ 2) (fun j => (a j) ^ 2),
      sep (fun i => a i * b i) (fun j => a j * b j)]
  ring

/-- Неравенство Коши–Буняковского (с. 55, формула (4)), доказанное непосредственно из тождества Лагранжа (сноска 1). -/
theorem «пример_Евклидово_cauchy_bunyakovsky» (n : ℕ) (a b : Fin n → ℝ) :
    (∑ k : Fin n, a k * b k) ^ 2 ≤ (∑ k : Fin n, (a k) ^ 2) * (∑ k : Fin n, (b k) ^ 2) := by
  rw [«пример_Евклидово_lagrange_identity»]
  have h_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i * b j - b i * a j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  linarith

/-- Неравенство Минковского (аксиома треугольника в `ℝ^n`, с. 55–56, формулы (2)–(3)), полученное подстановкой `a_k = y_k - x_k`, `b_k = z_k - y_k`. -/
theorem «пример_Евклидово_minkowski» (n : ℕ) (x y z : Fin n → ℝ) :
    Real.sqrt (∑ k : Fin n, (z k - x k) ^ 2) ≤
      Real.sqrt (∑ k : Fin n, (y k - x k) ^ 2) + Real.sqrt (∑ k : Fin n, (z k - y k) ^ 2) := by
  let a : Fin n → ℝ := fun k => y k - x k
  let b : Fin n → ℝ := fun k => z k - y k
  have h_decomp : ∀ k : Fin n, z k - x k = a k + b k := by intro k; dsimp [a, b]; ring
  have h_sum_eq : (∑ k : Fin n, (z k - x k) ^ 2) = ∑ k : Fin n, (a k + b k) ^ 2 := by
    refine Finset.sum_congr rfl (fun k _ => ?_); rw [h_decomp k]
  rw [h_sum_eq]
  have h_cb := «пример_Евклидово_cauchy_bunyakovsky» n a b
  exact ochevidno_euclidean_triangle n a b h_cb

/-- Пример 3 (`множество упорядоченный группа` -> `метрический пространство`): n-мерное арифметическое евклидово пространство `ℝ^n`. -/
def «пример_Евклидово» (n : ℕ) : KolmogorovMetricSpace.{0} where
  X := Fin n → ℝ
  ρ x y := Real.sqrt ((∑ k : Fin n, (((y k) - (x k)) ^ 2)))
  dist_nonneg := by intro x y; exact Real.sqrt_nonneg _
  eq_of_dist_eq_zero_iff := by intro x y; exact ochevidno_euclidean_eq_zero n x y
  «аксиома_симметрии» := by
    intro x y
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  «аксиома_треугольника» := «пример_Евклидово_minkowski» n

/-- Согласованность расстояния `пример_Евклидово` с метрикой `EuclideanSpace ℝ (Fin n)` (`PiLp 2`) в Mathlib. -/
theorem «пример_Евклидово_eq_mathlib_euclideanSpace» (n : ℕ) (x y : Fin n → ℝ) :
    («пример_Евклидово» n).ρ x y = @dist (EuclideanSpace ℝ (Fin n)) _ (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  rw [PiLp.dist_eq_of_L2]
  dsimp [«пример_Евклидово»]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Real.dist_eq, sq_abs]
  ring

/-- Пример 4 (`ℝ_1^n`, Колмогоров–Фомин, Гл. II, § 1, с. 56): манхэттенская метрика `ρ₁(x, y) = ∑ |x_k - y_k|`. -/
def «пример_Манхэттенское» (n : ℕ) : KolmogorovMetricSpace.{0} where
  X := Fin n → ℝ
  ρ x y := (∑ k : Fin n, |((x k) - (y k))|)
  dist_nonneg := by intro x y; exact Finset.sum_nonneg (fun k _ => abs_nonneg _)
  eq_of_dist_eq_zero_iff := by intro x y; exact ochevidno_l1_eq_zero n x y
  «аксиома_симметрии» := by
    intro x y
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact abs_sub_comm (x k) (y k)
  «аксиома_треугольника» := by
    intro x y z
    calc (∑ k : Fin n, |x k - z k|)
        ≤ ∑ k : Fin n, (|x k - y k| + |y k - z k|) := Finset.sum_le_sum (fun k _ => abs_sub_le (x k) (y k) (z k))
      _ = (∑ k : Fin n, |x k - y k|) + (∑ k : Fin n, |y k - z k|) := Finset.sum_add_distrib

/-- Согласованность расстояния `пример_Манхэттенское` с метрикой `PiLp 1 (fun _ : Fin n => ℝ)` в Mathlib. -/
theorem «пример_Манхэттенское_eq_mathlib_piLp_one» (n : ℕ) (x y : Fin n → ℝ) :
    («пример_Манхэттенское» n).ρ x y = @dist (PiLp 1 (fun _ : Fin n => ℝ)) _ (WithLp.toLp 1 x) (WithLp.toLp 1 y) := by
  rw [PiLp.dist_eq_of_L1]
  dsimp [«пример_Манхэттенское»]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Real.dist_eq]

/-- Пример 5 (`ℝ_∞^n`, Колмогоров–Фомин, Гл. II, § 1, с. 56): чебышевская метрика `ρ_∞(x, y) = max_{1 ≤ k ≤ n} |x_k - y_k|`.
    Онтологическое условие (`FM4`): максимум по `1 ≤ k ≤ n` требует непустоты индексного множества `[NeZero n]` (`n ≥ 1`). -/
def «пример_Чебышевское» (n : ℕ) [NeZero n] : KolmogorovMetricSpace.{0} where
  X := Fin n → ℝ
  ρ x y := (Finset.univ.sup' Finset.univ_nonempty (fun (k : Fin n) => |((x k) - (y k))|))
  dist_nonneg := by intro x y; exact ochevidno_linf_nonneg n x y
  eq_of_dist_eq_zero_iff := by intro x y; exact ochevidno_linf_eq_zero n x y
  «аксиома_симметрии» := by intro x y; exact ochevidno_linf_symm n x y
  «аксиома_треугольника» := by intro x y z; exact ochevidno_linf_triangle n x y z

/-- Согласованность расстояния `пример_Чебышевское` со стандартной sup-метрикой на `Fin n → ℝ` в Mathlib. -/
theorem «пример_Чебышевское_eq_mathlib_pi_dist» (n : ℕ) [NeZero n] (x y : Fin n → ℝ) :
    («пример_Чебышевское» n).ρ x y = dist x y := by
  exact ochevidno_linf_eq_pi_dist n x y

end
