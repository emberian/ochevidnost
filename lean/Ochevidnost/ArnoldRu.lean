module
public import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Формулировки по русскому тексту Арнольда. -/
set_option autoImplicit false
noncomputable section

namespace ArnoldRu
open Set Function Filter MeasureTheory
open scoped Topology Real

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Tetrahedron := Affine.Simplex ℝ Space 3

def face (s : Tetrahedron) (i : Fin 4) : Set Space := (s.faceOpposite i).closedInterior

def EqualAreas (s : Tetrahedron) : Prop :=
  ∀ i j, Measure.hausdorffMeasure 2 (face s i) = Measure.hausdorffMeasure 2 (face s j)

def OppositeEdges (s : Tetrahedron) : Prop :=
  ∀ σ : Equiv.Perm (Fin 4), dist (s.points (σ 0)) (s.points (σ 1)) =
    dist (s.points (σ 2)) (s.points (σ 3))

def CongruentFaces (s : Tetrahedron) : Prop :=
  ∀ i j, ∃ e : Space ≃ᵢ Space, e '' face s i = face s j

/-- Многочлен Герона от квадратов длин сторон равен шестнадцати квадратам площади. -/
def heron (p u t : ℝ) := 2*(p*u + p*t + u*t) - (p^2 + u^2 + t^2)

/-- p,q — квадраты противоположных рёбер AB, CD; u,v — AC,BD; w,t — AD,BC.
Определитель системы ненулевой для непараллельных AB, CD. -/
theorem equal_opposite_of_heron {p q u v w t : ℝ}
    (h₁ : heron p u t = heron p w v) (h₂ : heron q u w = heron q t v)
    (hskew : 4*p*q - (w+t-u-v)^2 ≠ 0) : u = v ∧ w = t := by
  unfold heron at h₁ h₂
  set k := w+t-u-v
  have ha : 2*p*((u-v)-(w-t)) + k*((u-v)+(w-t)) = 0 := by
    dsimp [k]; linear_combination h₁
  have hb : k*((u-v)-(w-t)) + 2*q*((u-v)+(w-t)) = 0 := by
    dsimp [k]; linear_combination h₂
  have hd : (4*p*q-k^2)*((u-v)-(w-t)) = 0 := by linear_combination 2*q*ha-k*hb
  have hs : (4*p*q-k^2)*((u-v)+(w-t)) = 0 := by linear_combination 2*p*hb-k*ha
  have := (mul_eq_zero.mp hd).resolve_left hskew
  have := (mul_eq_zero.mp hs).resolve_left hskew
  constructor <;> linarith

private abbrev Frame := AffineBasis (Fin 4) ℝ Space

private def changeFrame (b c : Frame) (x : Space) : Space :=
  Finset.univ.affineCombination ℝ c (fun i => b.coord i x)

private theorem changeFrame_inverse (b c : Frame) (x : Space) :
    changeFrame c b (changeFrame b c x) = x := by
  simp only [changeFrame, c.coord_apply_combination_of_mem (Finset.mem_univ _)
    (b.sum_coord_apply_eq_one _), b.affineCombination_coord_eq_self]

/-- Равные попарные расстояния в двух аффинных базисах дают изометрию всего пространства. -/
private theorem frame_isometry (b c : Frame)
    (h : ∀ i j, dist (b i) (b j) = dist (c i) (c j)) :
    ∃ e : Space ≃ᵢ Space, ∀ i, e (b i) = c i := by
  let e : Space ≃ Space := ⟨changeFrame b c, changeFrame c b,
    changeFrame_inverse b c, changeFrame_inverse c b⟩
  have he : Isometry e := by
    apply Isometry.of_dist_eq
    intro x y
    have hb := EuclideanGeometry.dist_affineCombination (⇑b) (b.sum_coord_apply_eq_one x)
      (b.sum_coord_apply_eq_one y)
    have hc := EuclideanGeometry.dist_affineCombination (⇑c) (b.sum_coord_apply_eq_one x)
      (b.sum_coord_apply_eq_one y)
    simp only [b.affineCombination_coord_eq_self] at hb
    simp_rw [← h] at hc
    change dist (changeFrame b c x) (changeFrame b c y) = dist x y
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simpa only [sq, changeFrame] using hc.trans hb.symm)
  refine ⟨⟨e, he⟩, fun i => ?_⟩
  change Finset.univ.affineCombination ℝ c (fun j => b.coord j (b i)) = c i
  have hw : (fun j => b.coord j (b i)) = fun j => c.coord j (c i) := by
    ext j; rw [b.coord_apply, c.coord_apply]
  rw [hw, c.affineCombination_coord_eq_self]

private def frame (s : Tetrahedron) : Frame :=
  ⟨s.points, s.independent, s.affineSpan_eq_top (by simp)⟩

private theorem perm_isometry (s : Tetrahedron) (σ : Equiv.Perm (Fin 4))
    (h : ∀ i j, dist (s.points i) (s.points j) = dist (s.points (σ i)) (s.points (σ j))) :
    ∃ e : Space ≃ᵢ Space, ∀ i, e (s.points i) = s.points (σ i) :=
  frame_isometry (frame s) ((frame s).reindex σ.symm) h

private theorem image_face (s : Tetrahedron) (σ : Equiv.Perm (Fin 4)) (e : Space ≃ᵢ Space)
    (h : ∀ i, e (s.points i) = s.points (σ i)) (i : Fin 4) :
    e '' face s i = face s (σ i) := by
  have hset : e '' (s.points '' {i}ᶜ) = s.points '' {σ i}ᶜ := by
    ext x
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨σ j, σ.injective.ne hj, (h j).symm⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨s.points (σ.symm j), ⟨_, ?_, rfl⟩, by simp [h]⟩
      exact fun he => hj (σ.symm_apply_eq.mp he)
  unfold face
  rw [← Affine.Simplex.convexHull_eq_closedInterior, ← Affine.Simplex.convexHull_eq_closedInterior,
    Affine.Simplex.range_faceOpposite_points, Affine.Simplex.range_faceOpposite_points]
  exact (e.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _).trans
    (congrArg (convexHull ℝ) hset)

private def corners (i : Fin 4) : Space :=
  WithLp.toLp 2 (![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]] i)

private def regularTetrahedron : Tetrahedron where
  points := corners
  independent := by
    apply (affineIndependent_iff_of_fintype ℝ corners).2
    intro w hw hv i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
    simp only [Fin.sum_univ_four] at hw hv
    have coords (j : Fin 3) := congrArg (fun v : Space => v j) hv
    have h₀ := coords 0
    have h₁ := coords 1
    have h₂ := coords 2
    simp [corners, PiLp.add_apply, PiLp.smul_apply] at h₀ h₁ h₂
    fin_cases i
    · change w 0 = 0; linarith
    · change w 1 = 0; linarith
    · change w 2 = 0; linarith
    · change w 3 = 0; linarith

private theorem regular_edges : regularTetrahedron.Equilateral := by
  refine ⟨Real.sqrt 8, fun i j hij => ?_⟩
  rw [EuclideanSpace.dist_eq]
  congr 1
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
    norm_num [regularTetrahedron, corners, Fin.sum_univ_three, Real.dist_eq]

theorem Arnold_1958_2_hypotheses_satisfiable :
    ∃ s : Tetrahedron, s.Regular ∧ EqualAreas s := by
  have hr : regularTetrahedron.Regular := by
    intro σ
    obtain ⟨e, he⟩ := perm_isometry regularTetrahedron σ (fun i j => by
      by_cases h : i = j
      · simp [h]
      · exact regular_edges.dist_eq h (σ.injective.ne h))
    exact ⟨e, funext fun i => (he i).symm⟩
  refine ⟨_, hr, fun i j => ?_⟩
  obtain ⟨e, he⟩ := hr (Equiv.swap i j)
  have hm := image_face regularTetrahedron (Equiv.swap i j) e
    (fun k => (congrFun he k).symm) i
  rw [Equiv.swap_apply_left] at hm
  rw [← hm, e.hausdorffMeasure_image]

private def edge (s : Tetrahedron) (i j : Fin 4) := dist (s.points i) (s.points j)^2

private theorem heron_triangle (t : Affine.Triangle ℝ Space) :
    heron (dist (t.points 0) (t.points 1)^2) (dist (t.points 0) (t.points 2)^2)
      (dist (t.points 1) (t.points 2)^2) = 16*t.volume^2 := by
  unfold heron
  linear_combination -16 * t.volume_sq_eq_mul_sub_mul_sub_mul_sub
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)

private theorem volumes_eq (s : Tetrahedron) (h : EqualAreas s) (i j : Fin 4) :
    (s.faceOpposite i).volume = (s.faceOpposite j).volume := by
  simp only [Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
    Measure.real, Measure.euclideanHausdorffMeasure_def, smul_apply]
  exact congrArg (fun z : ENNReal => (_ • z : ENNReal).toReal) (h i j)

open scoped RealInnerProductSpace in
private theorem skew_edges (s : Tetrahedron) :
    4 * edge s 0 1 * edge s 2 3 -
      (edge s 0 3 + edge s 1 2 - edge s 0 2 - edge s 1 3)^2 ≠ 0 := by
  let a := s.points 0
  let b := s.points 1
  let c := s.points 2
  let d := s.points 3
  have hi : LinearIndependent ℝ ![b-a, d-c] := by
    apply linearIndependent_fin2.mpr
    refine ⟨sub_ne_zero.mpr (s.independent.injective.ne (by decide)), fun r hr => ?_⟩
    change r • (d-c) = b-a at hr
    let w : Fin 4 → ℝ := ![1,-1,-r,r]
    have hw : ∑ i, w i = 0 := by simp [w, Fin.sum_univ_four]
    have hv : ∑ i, w i • s.points i = 0 := by
      rw [Fin.sum_univ_four]
      change (1 : ℝ) • a + (-1 : ℝ) • b + (-r) • c + r • d = 0
      simp only [one_smul, neg_smul]
      rw [smul_sub] at hr
      linear_combination (norm := abel) hr
    exact one_ne_zero (s.independent.eq_zero_of_sum_eq_zero hw hv 0 (Finset.mem_univ _))
  have hg := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hi
  rw [Matrix.det_fin_two] at hg
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    real_inner_self_eq_norm_sq, real_inner_comm (d-c) (b-a)] at hg
  have hk : edge s 0 3 + edge s 1 2 - edge s 0 2 - edge s 1 3 = 2*⟪b-a,d-c⟫ := by
    simp only [edge, dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      a,b,c,d]
    simp only [real_inner_comm (s.points 2) (s.points 0),
      real_inner_comm (s.points 3) (s.points 0), real_inner_comm (s.points 2) (s.points 1),
      real_inner_comm (s.points 3) (s.points 1)]
    ring
  rw [hk]
  change 4 * dist a b ^ 2 * dist c d ^ 2 - _ ≠ 0
  rw [dist_comm a b, dist_comm c d, dist_eq_norm, dist_eq_norm]
  intro hz
  apply hg
  have hcomm : ⟪d-c, b-a⟫ = ⟪b-a, d-c⟫ := real_inner_comm _ _
  rw [hcomm]
  linear_combination hz / 4

private theorem opposite02 (s : Tetrahedron) (h : EqualAreas s) :
    dist (s.points 0) (s.points 2) = dist (s.points 1) (s.points 3) := by
  have F (i : Fin 4) := heron_triangle (s.faceOpposite i)
  simp_rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove] at F
  have h₁ : heron (edge s 0 1) (edge s 0 2) (edge s 1 2) =
      heron (edge s 0 1) (edge s 0 3) (edge s 1 3) := by
    exact (F 3).trans ((congrArg (fun v : ℝ => 16*v^2) (volumes_eq s h 3 2)).trans (F 2).symm)
  have h₂ : heron (edge s 2 3) (edge s 0 2) (edge s 0 3) =
      heron (edge s 2 3) (edge s 1 2) (edge s 1 3) := by
    have hf := (F 1).trans ((congrArg (fun v : ℝ => 16*v^2) (volumes_eq s h 1 0)).trans (F 0).symm)
    change heron (edge s 0 2) (edge s 0 3) (edge s 2 3) =
      heron (edge s 1 2) (edge s 1 3) (edge s 2 3) at hf
    unfold heron at hf ⊢
    linear_combination hf
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((equal_opposite_of_heron h₁ h₂ (skew_edges s)).1)

private theorem areas_reindex (s : Tetrahedron) (h : EqualAreas s) (σ : Equiv.Perm (Fin 4)) :
    EqualAreas (s.reindex σ) := by
  intro i j
  simpa only [face, ← Affine.Simplex.convexHull_eq_closedInterior,
    Affine.Simplex.range_faceOpposite_reindex] using h (σ.symm i) (σ.symm j)

theorem oppositeEdges_of_equalAreas (s : Tetrahedron) (h : EqualAreas s) : OppositeEdges s := by
  intro σ
  let τ := (Equiv.swap (1 : Fin 4) 2).trans σ
  exact opposite02 (s.reindex τ.symm) (areas_reindex s h τ.symm)

/-- На четырёх метках сложение поразрядно по модулю два переставляет
противоположные рёбра попарно. -/
private def color (i j : Fin 4) : Fin 4 := ⟨(i.val ^^^ j.val) % 4, Nat.mod_lt _ (by decide)⟩

private theorem congruentFaces_of_oppositeEdges (s : Tetrahedron) (h : OppositeEdges s) :
    CongruentFaces s := by
  let len (i : Fin 4) := dist (s.points 0) (s.points i)
  have h₁ := h (Equiv.refl _)
  have h₂ := h (Equiv.swap 1 2)
  have h₃ := h (Equiv.swap 1 3)
  change len 1 = dist (s.points 2) (s.points 3) at h₁
  change len 2 = dist (s.points 1) (s.points 3) at h₂
  change len 3 = dist (s.points 2) (s.points 1) at h₃
  have lengths (i j : Fin 4) : dist (s.points i) (s.points j) = len (color i j) := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact h₁.symm | exact h₂.symm | exact h₃.symm |
      exact (dist_comm _ _).trans h₁.symm | exact (dist_comm _ _).trans h₂.symm |
      exact (dist_comm _ _).trans h₃.symm | exact dist_comm _ _ | exact (dist_self _).trans (dist_self _).symm
  intro i j
  let k := color i j
  have inv : ∀ k i, color k (color k i) = i := by decide
  let σ : Equiv.Perm (Fin 4) := (show Involutive (color k) from inv k).toPerm
  have hσ : σ i = j := (by decide : ∀ i j, color (color i j) i = j) i j
  obtain ⟨e, he⟩ := perm_isometry s σ (fun a b => by
    rw [lengths, lengths (σ a)]
    congr 1
    change color a b = color (color k a) (color k b)
    exact (by decide : ∀ k a b, color a b = color (color k a) (color k b)) k a b)
  exact ⟨e, hσ ▸ image_face s σ e he i⟩

theorem Arnold_1958_2 (s : Tetrahedron) (h : EqualAreas s) : OppositeEdges s ∧ CongruentFaces s := by
  have he := oppositeEdges_of_equalAreas s h
  exact ⟨he, congruentFaces_of_oppositeEdges s he⟩

abbrev Cylinder := ℂ ⧸ AddSubgroup.zmultiples (2 * (Real.pi : ℂ))
abbrev RealCircle := AddCircle (2 * Real.pi)

def liftMap (a b : ℂ) (z : ℂ) := z + a + b * Complex.sin z

theorem liftMap_add_period (a b : ℂ) (z : ℂ) :
    liftMap a b (z + 2 * Real.pi) = liftMap a b z + 2 * Real.pi := by
  unfold liftMap
  rw [Complex.sin_periodic z]
  ring

theorem class_periodic (a b : ℂ) :
    Periodic (fun z : ℂ => (liftMap a b z : Cylinder)) (2 * Real.pi) := by
  intro z
  change ((liftMap a b (z + 2 * Real.pi) : ℂ) : Cylinder) = _
  rw [liftMap_add_period]
  exact AddCircle.coe_add_period _ _

def circleMap (a b : ℂ) : Cylinder → Cylinder := (class_periodic a b).lift

@[simp] theorem circleMap_class (a b : ℂ) (z : ℂ) :
    circleMap a b (z : Cylinder) = (liftMap a b z : Cylinder) := rfl

def realCircleInCylinder : Set Cylinder := range (fun t : ℝ => ((t : ℂ) : Cylinder))
def realLift (a b x : ℝ) : ℝ := x + a + b * Real.sin x

@[simp] theorem circleMap_real (a b x : ℝ) :
    circleMap a b ((x : ℂ) : Cylinder) = ((realLift a b x : ℂ) : Cylinder) := by
  rw [circleMap_class]
  congr 1
  simp [liftMap, realLift, Complex.ofReal_sin]

/-- Мнимая часть не зависит от представителя класса. -/
def cylinderIm : Cylinder → ℝ :=
  (show Periodic Complex.im (2 * (Real.pi : ℂ)) from fun z => by simp).lift

private theorem im_zero_of_real {z : ℂ} (hz : (z : Cylinder) ∈ realCircleInCylinder) : z.im = 0 := by
  obtain ⟨x, hx⟩ := hz
  exact (congrArg cylinderIm hx).symm

theorem parameters_real {a b : ℂ} (h : MapsTo (circleMap a b) realCircleInCylinder realCircleInCylinder) :
    a.im = 0 ∧ b.im = 0 := by
  have real_at (x : ℝ) : (liftMap a b x).im = 0 :=
    im_zero_of_real (h (show ((x : ℂ) : Cylinder) ∈ realCircleInCylinder from ⟨x,rfl⟩))
  have ha : a.im = 0 := by simpa [liftMap] using real_at 0
  refine ⟨ha, ?_⟩
  simpa [liftMap, ← Complex.ofReal_sin, Real.sin_pi_div_two, ha] using real_at (Real.pi / 2)

/-- Подъём аналитического диффеоморфизма окружности и его аналитическая обратная. -/
def AnalyticCircleChange (h : ℝ ≃ ℝ) : Prop :=
  AnalyticOnNhd ℝ h univ ∧ AnalyticOnNhd ℝ h.symm univ ∧
    ((∀ x, h (x + 2*Real.pi) = h x + 2*Real.pi) ∨
     (∀ x, h (x + 2*Real.pi) = h x - 2*Real.pi))

def Arnold_1959_1 : Prop :=
  ∀ a b : ℝ,
    (∃ h : ℝ ≃ ℝ, (⇑h = realLift a b) ∧ AnalyticCircleChange h) →
    (¬ ∃ (h : ℝ ≃ ℝ) (θ : ℝ), AnalyticCircleChange h ∧
      ∀ x, (h (realLift a b x) : RealCircle) = ((h x + θ : ℝ) : RealCircle)) →
    (∃ ρ : ℝ, Irrational ρ ∧
      Tendsto (fun n : ℕ => (realLift a b)^[n] 0 / (2*Real.pi*n)) atTop (𝓝 ρ)) →
    ∀ U ∈ 𝓝ˢ realCircleInCylinder, ∃ (z : Cylinder) (n : ℕ), 0 < n ∧
      (circleMap a b)^[n] z = z ∧ ∀ k < n, (circleMap a b)^[k] z ∈ U

theorem «Арнольд_27» (p : ℕ) (hp : p.Prime) (ho : Odd p) : 2^(p-1) % p = 1 := by
  -- Двойка взаимно проста с нечётным числом.
  have «взаимно_просты» : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat
  -- В группе обратимых вычетов порядок элемента делит порядок группы.
  let : NeZero p := ⟨hp.ne_zero⟩
  let a := ZMod.unitOfCoprime 2 «взаимно_просты»
  have «степень» : a ^ Fintype.card (ZMod p)ˣ = 1 := pow_card_eq_one
  -- Мощность группы равна φ(p) = p − 1. Переходим от единиц к вычетам.
  have «порядок» : Fintype.card (ZMod p)ˣ = p-1 := (ZMod.card_units_eq_totient p).trans (Nat.totient_prime hp)
  have «вычет» := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) «степень»
  have «сравнение» : 2^(p-1) ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa [«порядок», a] using «вычет»
  exact Nat.mod_eq_of_modEq «сравнение» hp.one_lt

def cubeDifference (xs : List ℤ) : ℤ := xs.sum^3 - (xs.map (· ^ 3)).sum

theorem «Арнольд_36» (xs : List ℤ) : 3 ∣ cubeDifference xs := by
  induction xs with
  | nil => simp [cubeDifference]
  | cons x xs «предположение» =>
    -- Для прежнего списка разность равна 3k.
    obtain ⟨k, hk⟩ := «предположение»
    -- При добавлении x приращение равно 3xS(x+S), где S — прежняя сумма.
    refine ⟨k + x*xs.sum*(x+xs.sum), ?_⟩
    simp only [cubeDifference, List.sum_cons, List.map_cons] at hk ⊢
    linear_combination hk

/-- Возврат в любую окрестность при конечной мере, положительной на открытых множествах. -/
theorem «Арнольд_73» {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {g : M → M} (hg : MeasurePreserving g μ μ) {p : M} {U : Set M} (hU : U ∈ 𝓝 p) (N : ℤ) :
    ∃ x ∈ U, ∃ T : ℕ, N < T ∧ g^[T] x ∈ U := by
  obtain ⟨V, hVU, hV, hp⟩ := mem_nhds_iff.mp hU
  obtain ⟨x, hx, hr⟩ := (hg.conservative.frequently_ae_mem_and_frequently_image_mem
    hV.measurableSet.nullMeasurableSet (hV.measure_ne_zero μ ⟨p,hp⟩)).exists
  obtain ⟨n, hn, hxn⟩ := frequently_atTop.1 hr (N.toNat+1)
  exact ⟨x, hVU hx, n, by omega, hVU hxn⟩

/-- Формулировка на области: мера на подтипе есть объём, перенесённый вложением.
Гладкость требуется лишь внутри области. -/
theorem «Арнольд_73_область» {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (hD : IsOpen D) (hB : Bornology.IsBounded D) (g : D → D)
    (_smooth : ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ⊤ f D ∧ ∀ x : D, f x = g x) (_bij : Bijective g)
    (hg : MeasurePreserving g (volume.comap ((↑) : D → EuclideanSpace ℝ (Fin n)))
      (volume.comap ((↑) : D → EuclideanSpace ℝ (Fin n))))
    {p : D} {U : Set D} (hU : U ∈ 𝓝 p) (N : ℤ) :
    ∃ x ∈ U, ∃ T : ℕ, N < T ∧ g^[T] x ∈ U := by
  let μ := volume.comap ((↑) : D → EuclideanSpace ℝ (Fin n))
  have : μ.IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap volume hD.isOpenEmbedding_subtypeVal
  have : IsFiniteMeasure μ := ⟨by
    change volume.comap _ univ < ⊤
    rw [hD.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply]
    simpa using (hB.measure_lt_top (μ := volume))⟩
  exact «Арнольд_73» (μ := μ) hg hU N

end ArnoldRu

end
