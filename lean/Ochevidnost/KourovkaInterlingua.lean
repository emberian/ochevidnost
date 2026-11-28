module
public import Ochevidnost.KourovkaRu
public import Ochevidnost.KourovkaEn

/-! Witness and domain comparisons for the independently elaborated Kourovka problems. -/
@[expose] public section

set_option autoImplicit false
universe u v
open scoped Pointwise

namespace KourovkaInterlingua

/-! ### 5.39. Acting by automorphisms -/

theorem faithfulAutomorphisms_iff (G : Type u) (H : Type v) [Group G] [Group H] :
    KourovkaRu.FaithfulAutomorphisms G H ↔
      ∃ (_ : MulDistribMulAction G H), FaithfulSMul G H := by
  constructor
  · rintro ⟨f, hf⟩
    let := MulDistribMulAction.compHom H f
    exact ⟨this, ⟨fun h => hf (MulEquiv.ext h)⟩⟩
  · rintro ⟨act, hfaith⟩
    exact ⟨MulDistribMulAction.toMulAut G H, fun _ _ h =>
      eq_of_smul_eq_smul fun x => DFunLike.congr_fun h x⟩

theorem derivedSeries_four_iff (H : Type u) [Group H] :
    Subgroup.derivedSeries H 4 = ⊥ ↔
      Group.IsSolvable H ∧ Subgroup.derivedSeries H 4 = ⊥ :=
  ⟨fun h => ⟨⟨4, h⟩, h⟩, And.right⟩

theorem interlingua_5_39 : KourovkaRu.«Коуровка_5_39».{u} ↔ KourovkaEn.Kourovka_5_39_en.{u} := by
  constructor <;> intro h G _ hc
  · obtain ⟨H, instH, fg, ds, act⟩ := h G hc
    exact ⟨H, instH, fg, ((derivedSeries_four_iff H).mp ds).1, ds,
      (faithfulAutomorphisms_iff G H).mp act⟩
  · obtain ⟨H, instH, fg, _, ds, act⟩ := h G
    exact ⟨H, instH, fg, ds, (faithfulAutomorphisms_iff G H).mpr act⟩

theorem interlingua_5_39_solvable : KourovkaRu.«Коуровка_5_39_разрешимая».{u} ↔
    KourovkaEn.Kourovka_5_39_solvable_en.{u} := by
  constructor <;> intro h G _ hc
  · obtain ⟨H, instH, fg, sol, act⟩ := h G hc
    exact ⟨H, instH, fg, sol, (faithfulAutomorphisms_iff G H).mp act⟩
  · obtain ⟨H, instH, fg, sol, act⟩ := h G
    exact ⟨H, instH, fg, sol, (faithfulAutomorphisms_iff G H).mpr act⟩

/-! ### 8.52. Finite presentations -/

theorem torsion_iff (G : Type u) [Group G] :
    IsMulTorsion G ↔ ∀ g : G, IsOfFinOrder g := Iff.rfl

theorem finitelyPresented_iff (G : Type u) [Group G] :
    Group.IsFinitelyPresented G ↔ KourovkaEn.IsFinitelyPresented G := by
  constructor
  · intro h
    obtain ⟨n, s, hs, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
    let liftGen : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    exact ⟨_, inferInstanceAs (Finite (ULift.{u} (Fin n))), _, hs.image _,
      ⟨e.trans (PresentedGroup.equivPresentedGroup s liftGen)⟩⟩
  · rintro ⟨α, hα, s, hs, ⟨e⟩⟩
    let : Finite s := hs
    exact Group.IsFinitelyPresented.equiv e.symm

theorem interlingua_8_52 : KourovkaRu.«Коуровка_8_52».{u} ↔ KourovkaEn.Kourovka_8_52_en.{u} := by
  constructor
  · rintro ⟨G, instG, inf, fp, tor⟩
    exact ⟨G, instG, (finitelyPresented_iff G).mp fp, inf, (torsion_iff G).mp tor⟩
  · rintro ⟨G, instG, fp, inf, tor⟩
    exact ⟨G, instG, inf, (finitelyPresented_iff G).mpr fp, (torsion_iff G).mpr tor⟩

/-! ### 11.115. The two maximality conditions -/

theorem free_noncyclic_iff (X : Type u) [Group X] :
    (IsFreeGroup X ∧ ¬ IsCyclic X) ↔
      ∃ ι : Type u, Nonempty (X ≃* FreeGroup ι) ∧ 1 < Cardinal.mk ι := by
  constructor
  · rintro ⟨hf, hc⟩
    obtain ⟨ι, ⟨b⟩⟩ := hf.nonempty_basis
    refine ⟨ι, ⟨b.repr⟩, Cardinal.one_lt_iff_nontrivial.mpr ?_⟩
    exact not_subsingleton_iff_nontrivial.mp fun hs =>
      hc (b.repr.isCyclic.mpr (FreeGroup.isCyclic_iff_subsingleton.mpr hs))
  · rintro ⟨ι, ⟨e⟩, hi⟩
    exact ⟨(FreeGroupBasis.ofRepr e).isFreeGroup, fun hc =>
      (not_subsingleton_iff_nontrivial.mpr (Cardinal.one_lt_iff_nontrivial.mp hi))
        (FreeGroup.isCyclic_iff_subsingleton.mp (e.isCyclic.mp hc))⟩

theorem isMaximalNormalSubgroup_of_isCoatom {X : Type u} [Group X] {N : Subgroup X}
    (hn : N.Normal) (h : IsCoatom N) : KourovkaEn.IsMaximalNormalSubgroup N :=
  ⟨hn, h.1, fun M _ hNM => hNM.eq_or_lt.elim (fun he => Or.inl he.symm)
    (fun hlt => Or.inr (h.2 M hlt))⟩

/-- On a fixed triple, the sole extra restriction in the English arm is its
exclusion of maximal normal subgroups. -/
theorem shaptala_domain_iff {X : Type u} [Group X] (N T : Subgroup X) :
    ((∃ ι : Type u, Nonempty (X ≃* FreeGroup ι) ∧ 1 < Cardinal.mk ι) ∧
      N.Normal ∧ N ≠ ⊥ ∧ N ≤ T ∧ T ≠ ⊤ ∧ ¬ KourovkaEn.IsMaximalNormalSubgroup N) ↔
    KourovkaRu.ShaptalaHypotheses N T ∧ ¬ KourovkaEn.IsMaximalNormalSubgroup N := by
  rw [← free_noncyclic_iff]
  constructor
  · rintro ⟨⟨hf, hc⟩, hn, hb, hNT, ht, hmax⟩
    exact ⟨⟨hf, hc, hn, hb, ht, hNT, fun h => hmax (isMaximalNormalSubgroup_of_isCoatom hn h)⟩, hmax⟩
  · rintro ⟨⟨hf, hc, hn, hb, ht, hNT, _⟩, hmax⟩
    exact ⟨⟨hf, hc⟩, hn, hb, hNT, ht, hmax⟩

theorem interlingua_11_115_ru_imp_en : KourovkaRu.«Коуровка_11_115».{u} →
    KourovkaEn.Kourovka_11_115_en.{u} := by
  intro h X _ hf N T hn hb hNT ht hmax
  exact h X N T ((shaptala_domain_iff N T).mp ⟨hf, hn, hb, hNT, ht, hmax⟩).1

/-- The subgroup correspondence above a surjective map's kernel restricts to normal subgroups. -/
theorem maximalNormal_ker {X : Type u} {Q : Type v} [Group X] [Group Q] [IsSimpleGroup Q]
    (f : X →* Q) (hf : Function.Surjective f) : KourovkaEn.IsMaximalNormalSubgroup f.ker := by
  have hinj := Subgroup.comap_injective hf
  refine ⟨inferInstance, fun h => bot_ne_top (hinj (h : (⊥ : Subgroup Q).comap f = ⊤)), ?_⟩
  intro M hm hker
  let := hm.map f hf
  have hM := Subgroup.comap_map_eq_self hker
  rcases Subgroup.Normal.eq_bot_or_eq_top (M.map f) with h | h
  · exact Or.inl (by simpa [h] using hM.symm)
  · exact Or.inr (by simpa [h] using hM.symm)

section FiveLetters

open Equiv Equiv.Perm
local notation "A₅" => alternatingGroup (Fin 5)

/-- (0 1)(2 3) and (0 2 4). Their product is a five-cycle. -/
def x₅ : A₅ := ⟨swap 0 1 * swap 2 3, by
  simp [mem_alternatingGroup, sign_swap', show (0 : Fin 5) ≠ 1 by decide,
    show (2 : Fin 5) ≠ 3 by decide]⟩

def y₅ : A₅ := ⟨swap 0 2 * swap 2 4, by
  simp [mem_alternatingGroup, sign_swap', show (0 : Fin 5) ≠ 2 by decide,
    show (2 : Fin 5) ≠ 4 by decide]⟩

private theorem card_A₅ : Nat.card A₅ = 60 := by
  rw [Nat.card_eq_fintype_card, card_alternatingGroup]
  decide

def shaptalaMap : FreeGroup (Fin 2) →* alternatingGroup (Fin 5) :=
  FreeGroup.lift ![x₅, y₅]

private theorem order_x₅ : orderOf x₅ = 2 := orderOf_eq_prime (by decide) (by decide)

theorem shaptalaMap_surjective : Function.Surjective shaptalaMap := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let R := shaptalaMap.range
  have hx : x₅ ∈ R := ⟨FreeGroup.of 0, FreeGroup.lift_apply_of⟩
  have hy : y₅ ∈ R := ⟨FreeGroup.of 1, FreeGroup.lift_apply_of⟩
  have h₂ := R.orderOf_dvd_natCard hx
  have h₃ := R.orderOf_dvd_natCard hy
  have h₅ := R.orderOf_dvd_natCard (R.mul_mem hx hy)
  rw [order_x₅] at h₂
  rw [show orderOf y₅ = 3 from orderOf_eq_prime (by decide) (by decide)] at h₃
  rw [show orderOf (x₅ * y₅) = 5 from orderOf_eq_prime (by decide) (by decide)] at h₅
  have h₆ : 6 ∣ Nat.card R := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h₂ h₃
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 6 5) h₆ h₅
  have hcard := R.card_mul_index
  rw [card_A₅, hk, Nat.mul_assoc] at hcard
  have hi : R.index ∣ 2 := ⟨k, by rw [Nat.mul_comm]; omega⟩
  apply MonoidHom.range_eq_top.mp
  rcases (Nat.dvd_prime Nat.prime_two).mp hi with hi | hi
  · exact Subgroup.index_eq_one.mp hi
  · let := Subgroup.normal_of_index_eq_two hi
    let := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
    refine (Subgroup.Normal.eq_bot_or_eq_top R).resolve_left ?_
    intro hr
    simp [hr] at h₂

/-- A concrete admissible Russian triple. Its kernel is maximal normal and sits strictly
below the inverse image of the subgroup generated by the double transposition. -/
theorem shaptala_domain_diverges_on_A5 :
    KourovkaRu.ShaptalaHypotheses shaptalaMap.ker ((Subgroup.zpowers x₅).comap shaptalaMap) ∧
      KourovkaEn.IsMaximalNormalSubgroup shaptalaMap.ker := by
  let := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  let D := Subgroup.zpowers x₅
  have hD : Nat.card D = 2 := (Nat.card_zpowers x₅).trans order_x₅
  have hDb : D ≠ ⊥ := by intro h; simp [h] at hD
  have hDt : D ≠ ⊤ := by intro h; rw [h, Subgroup.card_top, card_A₅] at hD; contradiction
  have hinj := Subgroup.comap_injective shaptalaMap_surjective
  have ht : D.comap shaptalaMap ≠ ⊤ :=
    fun h => hDt (hinj (h.trans (Subgroup.comap_top _).symm))
  have hlt : shaptalaMap.ker < D.comap shaptalaMap :=
    lt_of_le_of_ne (Subgroup.comap_mono (bot_le : (⊥ : Subgroup A₅) ≤ D))
      (fun h => hDb (hinj h.symm))
  have hker : shaptalaMap.ker ≠ ⊥ := by
    intro h
    have hx : FreeGroup.of (0 : Fin 2) ^ 2 ∈ shaptalaMap.ker := by
      change shaptalaMap _ = 1
      rw [map_pow]
      change x₅ ^ 2 = 1
      exact order_x₅ ▸ pow_orderOf_eq_one x₅
    rw [h, Subgroup.mem_bot] at hx
    have := congrArg (fun z => (KourovkaRu.degree z).toAdd) hx
    simp [KourovkaRu.degree] at this
  refine ⟨⟨inferInstance, ?_, inferInstance, hker, ht, hlt.le, fun hm => ht (hm.2 _ hlt)⟩,
    maximalNormal_ker _ shaptalaMap_surjective⟩
  exact fun hc => (by decide : (0 : Fin 2) ≠ 1)
    ((FreeGroup.isCyclic_iff_subsingleton.mp hc).elim 0 1)

end FiveLetters

/-! ### 16.30. Finite series on arbitrary groups -/

/-- The list consists of exactly the same terms in exactly the same order. -/
theorem hasSeries_iff {G : Type u} [Group G] (step : Subgroup G → Subgroup G → Prop) :
    KourovkaRu.HasSeries step ↔ ∃ L : List (Subgroup G),
      L.IsChain step ∧ L.head? = some ⊥ ∧ L.getLast? = some ⊤ := by
  constructor
  · rintro ⟨n, s, hb, ht, hs⟩
    refine ⟨List.ofFn s, List.isChain_ofFn.mpr (fun i hi => hs ⟨i, by omega⟩), ?_, ?_⟩
    · simpa [List.head?_eq_getElem?] using hb
    · rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn_succ, ht]
  · rintro ⟨L, hs, hb, ht⟩
    cases L with
    | nil => simp at hb
    | cons a l =>
      refine ⟨l.length, (a :: l).get, Option.some.inj hb, ?_, fun i =>
        List.isChain_iff_getElem.mp hs i (by simp)⟩
      simpa [List.getLast?_eq_getElem?] using ht

private theorem noMiddle_iff {G : Type u} [Group G] {A B : Subgroup G} (P : Subgroup G → Prop) :
    (∀ C, A < C → C < B → ¬ P C) ↔
      ∀ C, A ≤ C → C ≤ B → P C → C = A ∨ C = B := by
  constructor
  · intro h C hAC hCB hp
    exact hAC.eq_or_lt.elim (fun he => Or.inl he.symm) fun ha =>
      hCB.eq_or_lt.elim Or.inr fun hb => (h C ha hb hp).elim
  · intro h C ha hb hp
    exact (h C ha.le hb.le hp).elim ha.ne' hb.ne

theorem hasCompositionSeries_iff (G : Type u) [Group G] :
    KourovkaRu.HasCompositionSeries G ↔ KourovkaEn.HasCompositionSeries G := by
  unfold KourovkaRu.HasCompositionSeries KourovkaEn.HasCompositionSeries
    KourovkaEn.IsCompositionChain KourovkaEn.FactorSimple
  simp_rw [hasSeries_iff, noMiddle_iff]

/-- Once the first term is normal, normality of each right endpoint covers the entire list,
including the singleton list for the trivial group. -/
private theorem normal_of_chain {G : Type u} [Group G] {A : Subgroup G} {l : List (Subgroup G)}
    (ha : A.Normal) (h : (A :: l).IsChain fun _ B => B.Normal) :
    ∀ B ∈ A :: l, B.Normal := by
  induction l generalizing A with
  | nil => simpa using ha
  | cons B l ih =>
    obtain ⟨hb, hs⟩ := List.isChain_cons_cons.mp h
    exact List.forall_mem_cons.mpr ⟨ha, ih hb hs⟩

theorem hasPrincipalSeries_iff_chief (G : Type u) [Group G] :
    KourovkaRu.HasPrincipalSeries G ↔ KourovkaEn.HasChiefSeries G := by
  unfold KourovkaRu.HasPrincipalSeries KourovkaEn.HasChiefSeries KourovkaEn.IsChiefChain
  rw [hasSeries_iff]
  constructor
  · rintro ⟨L, hs, hb, ht⟩
    refine ⟨L, ⟨?_, hs.imp fun A B h => ⟨h.1, fun C hc hAC hCB =>
      (noMiddle_iff (·.Normal)).mp h.2.2.2 C hAC hCB hc⟩⟩, hb, ht⟩
    cases L with
    | nil => simp
    | cons A l =>
      have he : A = ⊥ := Option.some.inj hb
      exact normal_of_chain (he ▸ inferInstanceAs (⊥ : Subgroup G).Normal)
        (hs.imp fun _ _ h => h.2.2.1)
  · rintro ⟨L, ⟨hn, hs⟩, hb, ht⟩
    refine ⟨L, hs.imp_of_mem_imp ?_, hb, ht⟩
    intro A B hA hB h
    exact ⟨h.1, hn A hA, hn B hB, (noMiddle_iff (·.Normal)).mpr fun C hAC hCB hc =>
      h.2 C hc hAC hCB⟩

theorem factors_iff {G : Type u} [Group G] (A B : Subgroup G) :
    KourovkaRu.Factors A B ↔ KourovkaEn.IsProductOf A B := Iff.rfl

theorem interlingua_16_30 : KourovkaRu.«Коуровка_16_30».{u} ↔
    (KourovkaEn.Kourovka_16_30_en_comp.{u} ∧ KourovkaEn.Kourovka_16_30_en_chief.{u}) := by
  unfold KourovkaRu.«Коуровка_16_30» KourovkaEn.Kourovka_16_30_en_comp KourovkaEn.Kourovka_16_30_en_chief
  simp_rw [hasCompositionSeries_iff, hasPrincipalSeries_iff_chief, factors_iff]
  exact ⟨fun h => ⟨fun G _ A B hf => (h G A B hf).1, fun G _ A B hf => (h G A B hf).2⟩,
    fun ⟨hc, hp⟩ G _ A B hf => ⟨hc G A B hf, hp G A B hf⟩⟩

/-! ### 16.63. Cardinalities of a finite group and its automorphisms -/

theorem automorphism_orders_iff (G : Type u) [Group G] [Fintype G] :
    (Odd (Nat.card G) ∧ Nat.card (MulAut G) = Nat.card G) ↔
      (Odd (Fintype.card G) ∧ Nat.card (G ≃* G) = Fintype.card G) := by
  rw [Nat.card_eq_fintype_card (α := G)]

theorem interlingua_16_63 : KourovkaRu.«Коуровка_16_63».{u} ↔ KourovkaEn.Kourovka_16_63_en.{u} := by
  constructor
  · rintro ⟨p, G, instG, hp, hpg, hf, hnt, hc⟩
    let := Fintype.ofFinite G
    exact ⟨p, G, instG, this, hp, hpg, hnt, (automorphism_orders_iff G).mp hc⟩
  · rintro ⟨p, G, instG, instF, hp, hpg, hnt, hc⟩
    exact ⟨p, G, instG, hp, hpg, inferInstance, hnt, (automorphism_orders_iff G).mpr hc⟩

/-! ### 16.78. Passage to the image of a faithful representation -/

theorem noncommutative_iff (G : Type u) [Group G] :
    ¬ IsMulCommutative G ↔ ∃ a b : G, a * b ≠ b * a := by
  simp [isMulCommutative_iff, not_forall]

theorem poizat_witness_iff {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    (¬ IsMulCommutative G ∧ IsSimpleGroup G ∧ ∀ x : G, orderOf x ≠ 2) ↔
      (IsSimpleGroup H ∧ (∃ a b : H, a * b ≠ b * a) ∧ ∀ x : H, orderOf x ≠ 2) := by
  rw [noncommutative_iff, ← e.isSimpleGroup_congr]
  constructor
  · rintro ⟨⟨a, b, hab⟩, hs, ho⟩
    refine ⟨hs, ⟨e a, e b, by simpa [← map_mul] using hab⟩, ?_⟩
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    simpa [e.orderOf_eq] using ho y
  · rintro ⟨hs, ⟨a, b, hab⟩, ho⟩
    exact ⟨⟨e.symm a, e.symm b, by simpa [← map_mul] using hab⟩, hs,
      fun x => by simpa [e.orderOf_eq] using ho (e x)⟩

theorem interlingua_16_78_to_field : KourovkaRu.«Коуровка_16_78».{u,v} →
    KourovkaEn.Kourovka_16_78_en.{v} := by
  rintro ⟨G, _, ⟨K, instK, n, f, hf⟩, h⟩
  exact ⟨K, instK, n, f.range, (poizat_witness_iff (MonoidHom.ofInjective hf)).mp h⟩

theorem interlingua_16_78 : KourovkaRu.«Коуровка_16_78».{u,u} ↔ KourovkaEn.Kourovka_16_78_en.{u} := by
  refine ⟨interlingua_16_78_to_field, ?_⟩
  rintro ⟨K, _, n, S, h⟩
  exact ⟨S, inferInstance, ⟨K, inferInstance, n, S.subtype, Subtype.val_injective⟩,
    (poizat_witness_iff (MulEquiv.refl S)).mpr h⟩


/-! An arbitrary image has the field's universe. To move down to *any* universe,
first find a countable simple subgroup and then restrict its coefficient field. -/

private theorem normalClosure_support {G : Type*} [Group G] [IsSimpleGroup G] (x y : G)
    (hx : x ≠ 1) : ∃ l : List G, ∀ M : Subgroup G, (∀ c ∈ l, c * x * c⁻¹ ∈ M) → y ∈ M := by
  have htop : Subgroup.normalClosure {x} = ⊤ :=
    (Subgroup.Normal.eq_bot_or_eq_top _).resolve_left fun hb =>
      hx (Subgroup.mem_bot.mp (hb ▸ Subgroup.subset_normalClosure (Set.mem_singleton x)))
  have hy : y ∈ Subgroup.closure (Group.conjugatesOfSet {x}) := by
    change y ∈ Subgroup.normalClosure {x}
    rw [htop]
    exact Subgroup.mem_top y
  induction hy using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨_, rfl, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
    exact ⟨[c], fun M h => h c (by simp)⟩
  | one => exact ⟨[], fun M _ => M.one_mem⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨s ++ t, fun M h => M.mul_mem (hs M fun c hc => h c (List.mem_append_left _ hc))
      (ht M fun c hc => h c (List.mem_append_right _ hc))⟩
  | inv a _ ha =>
    obtain ⟨s, hs⟩ := ha
    exact ⟨s, fun M h => M.inv_mem (hs M h)⟩

/-- Terms for the subgroup generated by two points, closed also under the selected
conjugators witnessing membership in every nonidentity element's normal closure. -/
private inductive HullTerm
  | one | left | right
  | mul (x y : HullTerm) | inv (x : HullTerm)
  | witness (x y : HullTerm) (i : ℕ)
  deriving Countable

private def HullTerm.eval {G : Type*} [Group G] (a b : G) (w : G → G → List G) : HullTerm → G
  | .one => 1
  | .left => a
  | .right => b
  | .mul x y => x.eval a b w * y.eval a b w
  | .inv x => (x.eval a b w)⁻¹
  | .witness x y i => ((w (x.eval a b w) (y.eval a b w))[i]?).getD 1

theorem countable_simple_subgroup {G : Type u} [Group G] [IsSimpleGroup G] (a b : G)
    (hab : a * b ≠ b * a) :
    ∃ S : Subgroup G, Countable S ∧ IsSimpleGroup S ∧ (∃ x y : S, x * y ≠ y * x) := by
  classical
  let w (x y : G) := if h : x ≠ 1 then (normalClosure_support x y h).choose else []
  let ev := HullTerm.eval a b w
  let S : Subgroup G := {
    carrier := Set.range ev
    one_mem' := ⟨.one, rfl⟩
    inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨.inv x, rfl⟩
    mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨.mul x y, rfl⟩ }
  let p : S := ⟨a, .left, rfl⟩
  let q : S := ⟨b, .right, rfl⟩
  have hpq : p * q ≠ q * p := fun h => hab (congrArg Subtype.val h)
  have : Nontrivial S := ⟨⟨_, _, hpq⟩⟩
  refine ⟨S, Set.countable_range ev, ⟨?_⟩, p, q, hpq⟩
  intro N hn
  by_cases hN : N = ⊥
  · exact Or.inl hN
  obtain ⟨⟨x, hxS⟩, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
  have hx1 : (x : G) ≠ 1 := fun h => hx (Subtype.ext (Subtype.ext h))
  refine Or.inr (top_unique fun y _ => ?_)
  have hc (c : G) (hc' : c ∈ w x y) : c ∈ S := by
    obtain ⟨tx, htx⟩ := x.property
    obtain ⟨ty, hty⟩ := y.property
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hc'
    use HullTerm.witness tx ty i
    simpa [ev, HullTerm.eval, show HullTerm.eval a b w tx = x from htx,
      show HullTerm.eval a b w ty = y from hty, hi] using he
  have hw : ∀ M : Subgroup G, (∀ c ∈ w x y, c * (x : G) * c⁻¹ ∈ M) → (y : G) ∈ M := by
    simpa [w, hx1] using (normalClosure_support (x : G) (y : G) hx1).choose_spec
  obtain ⟨z, hz, he⟩ := hw (N.map S.subtype) fun c h =>
    ⟨_, hn.conj_mem x hxS (⟨c, hc c h⟩ : S), rfl⟩
  exact (Subtype.ext he : z = y) ▸ hz

/-- A countable linear group admits a faithful representation over a field in any universe.
Take the subfield generated by its matrix entries and transport it along a small model. -/
theorem countable_linear_change_field {G : Type*} [Group G] [Countable G]
    {K : Type v} [Field K] {n : ℕ} (f : G →* GL (Fin n) K) (hf : Function.Injective f) :
    ∃ (L : Type u) (_ : Field L) (g : G →* GL (Fin n) L), Function.Injective g := by
  let entry (p : G × Fin n × Fin n) : K := (f p.1) p.2.1 p.2.2
  let C := Subfield.closure (Set.range entry)
  have : Countable C := Cardinal.mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le (Cardinal.mk_le_aleph0_iff.mpr (Set.countable_range entry)) le_rfl))
  let matrix (x : G) : Matrix (Fin n) (Fin n) C := fun i j =>
    ⟨f x i j, Subfield.subset_closure ⟨(x, i, j), rfl⟩⟩
  let incl : Matrix (Fin n) (Fin n) C →+* Matrix (Fin n) (Fin n) K := C.subtype.mapMatrix
  have hinc : Function.Injective incl := fun _ _ h =>
    Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  have lift_eq (x : G) : incl (matrix x) = (f x).val := rfl
  let g : G →* Matrix (Fin n) (Fin n) C := {
    toFun := matrix
    map_one' := hinc (by rw [lift_eq, map_one, map_one]; rfl)
    map_mul' := fun x y => hinc (by rw [lift_eq, map_mul, map_mul, lift_eq, lift_eq]; rfl) }
  let e := Matrix.GeneralLinearGroup.mapEquiv (Fin n) (Shrink.ringEquiv.{u} C).symm
  exact ⟨Shrink.{u} C, inferInstance, e.toMonoidHom.comp g.toHomUnits, e.injective.comp
    (fun _ _ h => hf (Units.ext (congrArg incl (congrArg Units.val h))))⟩

private theorem poizat_change_universes.{g,k,g',k'} :
    KourovkaRu.«Коуровка_16_78».{g,k} → KourovkaRu.«Коуровка_16_78».{g',k'} := by
  rintro ⟨G, _, ⟨K, _, n, f, hf⟩, hnc, hs, hi⟩
  obtain ⟨a, b, hab⟩ := (noncommutative_iff G).mp hnc
  obtain ⟨S, hcount, hsimple, hncS⟩ := countable_simple_subgroup a b hab
  let e := Shrink.mulEquiv.{g'} (α := ↥S)
  have : Countable (Shrink.{g'} S) := Countable.of_equiv S e.symm.toEquiv
  let rep := (f.comp S.subtype).comp e.toMonoidHom
  obtain ⟨L, instL, g, hg⟩ := countable_linear_change_field.{k'} rep
    ((hf.comp Subtype.val_injective).comp e.injective)
  exact ⟨Shrink.{g'} S, inferInstance, ⟨L, instL, n, g, hg⟩,
    (poizat_witness_iff e).mpr ⟨hsimple, hncS, fun x => by simpa using hi (x : G)⟩⟩

/-- A change of universe can change the witness. The countable subgroup construction
retains a noncommuting pair and simplicity, and its representation descends to a countable field. -/
theorem interlingua_16_78_universes.{g,k,w} :
    KourovkaRu.«Коуровка_16_78».{g,k} ↔ KourovkaEn.Kourovka_16_78_en.{w} :=
  ⟨fun h => interlingua_16_78.mp (poizat_change_universes h),
    fun h => poizat_change_universes (interlingua_16_78.mpr h)⟩

/-! ### 19.56. Two conventions for star-commutators -/

open scoped commutatorElement

def IsStrictStarCommutator {G : Type u} [Group G] (a : G) : Prop :=
  ∃ x y : G, a = ⁅x, y⁆ ∧ IsPrimePow (orderOf x) ∧ IsPrimePow (orderOf y) ∧
    Nat.Coprime (orderOf x) (orderOf y)

theorem starCommutator_iff {G : Type u} [Group G] (a : G) :
    KourovkaEn.IsStarCommutator a ↔ a = 1 ∨ IsStrictStarCommutator a := by
  constructor
  · rintro ⟨x, y, rfl, p, q, m, n, hp, hq, hx, hy, hc⟩
    by_cases hm : m = 0
    · have : x = 1 := orderOf_eq_one_iff.mp (by simpa [hm] using hx)
      simp [this]
    by_cases hn : n = 0
    · have : y = 1 := orderOf_eq_one_iff.mp (by simpa [hn] using hy)
      simp [this]
    refine Or.inr ⟨x⁻¹, y⁻¹, by simp [commutatorElement_def], ?_, ?_, by simpa using hc⟩
    · rw [orderOf_inv, isPrimePow_nat_iff]
      exact ⟨p, m, hp, Nat.pos_of_ne_zero hm, hx.symm⟩
    · rw [orderOf_inv, isPrimePow_nat_iff]
      exact ⟨q, n, hq, Nat.pos_of_ne_zero hn, hy.symm⟩
  · rintro (rfl | ⟨x, y, rfl, hx, hy, hc⟩)
    · exact ⟨1, 1, by simp, 2, 2, 0, 0, Nat.prime_two, Nat.prime_two, by simp, by simp, by simp⟩
    · obtain ⟨p, m, hp, _, hm⟩ := (isPrimePow_nat_iff _).mp hx
      obtain ⟨q, n, hq, _, hn⟩ := (isPrimePow_nat_iff _).mp hy
      exact ⟨x⁻¹, y⁻¹, by simp [commutatorElement_def], p, q, m, n, hp, hq,
        by simpa using hm.symm, by simpa using hn.symm, by simpa using hc⟩

theorem starOrderCondition_iff (G : Type u) [Group G] :
    (∀ a b : G, KourovkaEn.IsStarCommutator a → KourovkaEn.IsStarCommutator b →
      Nat.Coprime (orderOf a) (orderOf b) → orderOf a * orderOf b ≤ orderOf (a * b)) ↔
    (∀ a b : G, IsStrictStarCommutator a → IsStrictStarCommutator b →
      Nat.Coprime (orderOf a) (orderOf b) → orderOf a * orderOf b ≤ orderOf (a * b)) := by
  simp_rw [starCommutator_iff]
  constructor
  · exact fun h a b ha hb => h a b (.inr ha) (.inr hb)
  · rintro h a b (rfl | ha) (rfl | hb) hc <;> first | simp | exact h a b ha hb hc

theorem interlingua_19_56_conventions : KourovkaEn.Kourovka_19_56_en.{u} ↔
    ∀ (G : Type u) [Group G] [Fintype G],
      (∀ a b : G, IsStrictStarCommutator a → IsStrictStarCommutator b →
        Nat.Coprime (orderOf a) (orderOf b) → orderOf (a * b) ≥ orderOf a * orderOf b) →
      Group.IsSolvable G := by
  unfold KourovkaEn.Kourovka_19_56_en
  simp_rw [starOrderCondition_iff]

end KourovkaInterlingua
