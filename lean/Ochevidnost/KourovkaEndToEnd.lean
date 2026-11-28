import Ochevidnost.KourovkaElab
import Ochevidnost.KourovkaInterlingua
import Ochevidnost.ArnoldRu
import Ochevidnost.Tooth

/-!
# End-to-End Russian Prose ↔ Blinded English Interlingua & Kernel `#tooth` Suite

1. Connects the machine-elaborated Russian propositions read directly from
   `texts/kourovka_sharp_ru.och` (`KourovkaElab.«Задача_*»`) to Devin's blinded
   English propositions (`KourovkaEn.Kourovka_*_en`), including the one-word
   Russian perturbation `«СредиНормальных» ↔ Kourovka_11_115_en`.
2. Exercises `Ochevidnost.Tooth` (`#tooth`) on V. I. Arnold's proved theorems in
   `Ochevidnost.ArnoldRu` (`1958-2` equifacial tetrahedron and `36` cube-sum).
3. Runs the Kourovka `#tooth` on `KourovkaRu.power_mem` (the witness chain of 11.115).
-/

set_option autoImplicit false

namespace Ochevidnost.EndToEnd

universe u v w

theorem endToEnd_5_39 :
    KourovkaElab.«Задача_5_39».{u} ↔ KourovkaEn.Kourovka_5_39_en.{u} :=
  KourovkaElab.«действие_iff».trans KourovkaInterlingua.interlingua_5_39

theorem endToEnd_5_39_solvable :
    KourovkaElab.«Следствие_5_39».{u} ↔ KourovkaEn.Kourovka_5_39_solvable_en.{u} :=
  KourovkaElab.«следствие_iff».trans KourovkaInterlingua.interlingua_5_39_solvable

theorem endToEnd_8_52 :
    KourovkaElab.«Задача_8_52».{u} ↔ KourovkaEn.Kourovka_8_52_en.{u} :=
  KourovkaElab.«периодические_iff».trans KourovkaInterlingua.interlingua_8_52

theorem endToEnd_16_30 :
    KourovkaElab.«Задача_16_30».{u} ↔
      (KourovkaEn.Kourovka_16_30_en_comp.{u} ∧ KourovkaEn.Kourovka_16_30_en_chief.{u}) :=
  KourovkaElab.«ряды_iff».trans KourovkaInterlingua.interlingua_16_30

theorem endToEnd_16_63 :
    KourovkaElab.«Задача_16_63».{u} ↔ KourovkaEn.Kourovka_16_63_en.{u} :=
  KourovkaElab.«порядки_iff».trans KourovkaInterlingua.interlingua_16_63

theorem endToEnd_16_78_universes :
    KourovkaElab.«Задача_16_78».{u, v} ↔ KourovkaEn.Kourovka_16_78_en.{w} :=
  KourovkaElab.«линейные_iff».trans KourovkaInterlingua.interlingua_16_78_universes

/-- Shaptala `11.115`: verbatim Russian `.och` elaboration implies Devin's English statement. -/
theorem endToEnd_11_115_ru_imp_en :
    KourovkaElab.«Задача_11_115».{u} → KourovkaEn.Kourovka_11_115_en.{u} :=
  fun h => KourovkaInterlingua.interlingua_11_115_ru_imp_en (KourovkaElab.«коммутаторы_iff».mp h)

/-- One-word Russian perturbation (`максимальной` → `максимальной нормальной`) elaborates
    inside Lean 4 to a `Prop` logically equivalent to Devin's blinded English reading! -/
theorem endToEnd_11_115_normal_variant_iff_en :
    KourovkaElab.«СредиНормальных».{u} ↔ KourovkaEn.Kourovka_11_115_en.{u} := by
  rw [KourovkaElab.«нормальная_iff»]
  unfold KourovkaEn.Kourovka_11_115_en KourovkaEn.IsMaximalNormalSubgroup
  constructor
  · intro h X instX hfree N T hN hNne hTN hT hNmax
    obtain ⟨hf, hc⟩ := (KourovkaInterlingua.free_noncyclic_iff X).mpr hfree
    apply h X N T
    refine ⟨hf, hc, hN, hNne, hT, hTN, ?_⟩
    rintro ⟨_, hNtop, hall⟩
    apply hNmax
    refine ⟨hN, hNtop, fun M hM hNM => ?_⟩
    exact hNM.eq_or_lt.elim (fun he => Or.inl he.symm) (fun hlt => Or.inr (hall M hM hlt))
  · intro h X instX N T ⟨hf, hc, hN, hNne, hT, hTN, hnotmax⟩
    have hfree := (KourovkaInterlingua.free_noncyclic_iff X).mp ⟨hf, hc⟩
    apply h X instX hfree N T hN hNne hTN hT
    rintro ⟨_, hNtop, hall⟩
    apply hnotmax
    refine ⟨hN, hNtop, fun M hM hlt => ?_⟩
    exact (hall M hM hlt.le).resolve_left hlt.ne'

section ArnoldTeeth
open ArnoldRu

/-- Editorial: corners of a tetrahedron whose opposite edges `01` and `23` have lengths 1 and 5. -/
private def unevenCorners (i : Fin 4) : Space :=
  WithLp.toLp 2 (![![0,0,0], ![1,0,0], ![0,3,0], ![0,0,4]] i)

private def unevenTetrahedron : Tetrahedron where
  points := unevenCorners
  independent := by
    apply (affineIndependent_iff_of_fintype ℝ unevenCorners).2
    intro w hw hv i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
    simp only [Fin.sum_univ_four] at hw hv
    have coords (j : Fin 3) := congrArg (fun v : Space => v j) hv
    have h₀ := coords 0
    have h₁ := coords 1
    have h₂ := coords 2
    simp [unevenCorners, PiLp.add_apply, PiLp.smul_apply] at h₀ h₁ h₂
    fin_cases i
    · change w 0 = 0; linarith
    · change w 1 = 0; linarith
    · change w 2 = 0; linarith
    · change w 3 = 0; linarith

private theorem uneven_not_opposite : ¬ OppositeEdges unevenTetrahedron := by
  intro h
  have e := congrArg (fun r : ℝ => r ^ 2) (h 1)
  simp only [Equiv.Perm.coe_one, id_eq, EuclideanSpace.dist_eq] at e
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at e
  norm_num [unevenTetrahedron, unevenCorners, Fin.sum_univ_three] at e

-- Without the hypothesis the theorem would hold of every tetrahedron, and it fails for this one.
#tooth Arnold_1958_2 by mutation EqualAreas := fun _ => True
  refuted by
    intro h
    exact uneven_not_opposite (h unevenTetrahedron trivial).1

-- The regular tetrahedron has equal face areas, so the hypothesis is satisfiable and the
-- mutated conclusion is false of it.
#tooth Arnold_1958_2 by mutation OppositeEdges := fun _ => False
  refuted by
    intro h
    obtain ⟨s, _, areas⟩ := Arnold_1958_2_hypotheses_satisfiable
    exact (h s areas).1

#tooth equal_opposite_of_heron by mutation heron := fun _ _ _ => 0
  refuted by
    intro h
    have e := (h (p := 1) (q := 1) (u := 1) (v := 0) (w := 0) (t := 0) rfl rfl (by norm_num)).1
    norm_num at e

-- For the list [1, 1] the mutated difference is 2.
#tooth «Арнольд_36» by mutation cubeDifference := fun xs => xs.sum ^ 2 - (xs.map (· ^ 2)).sum
  refuted by
    intro h
    exact absurd (h [1, 1]) (by decide)

end ArnoldTeeth

section KourovkaTeeth
open KourovkaRu

/- With the exponent-sum homomorphism made trivial, a letter to the first power
would lie in the preimage of 2ℤ although 2 does not divide 1. -/
#tooth power_mem by mutation degree := fun {_} => 1
  refuted by
    intro h
    have m : FreeGroup.of PUnit.unit ^ 1 ∈ Subgroup.comap
        (1 : FreeGroup PUnit.{u_1 + 1} →* Multiplicative ℤ)
        (AddSubgroup.zmultiples (2 : ℤ)).toSubgroup := by simp
    exact absurd ((h PUnit.unit 1 2).mp m) (by decide)

end KourovkaTeeth

end Ochevidnost.EndToEnd
