module
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Computability.RE
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Tactic

@[expose] public section

/-! Независимое чтение русского издания 2014 г. Вопросы обозначают предложения.
Доказательства ниже относятся к границам формулировок и совместности условий. -/
set_option autoImplicit false

namespace KourovkaRu

open scoped Pointwise
universe u v

def FaithfulAutomorphisms (G : Type u) [Group G] (H : Type v) [Group H] : Prop :=
  ∃ f : G →* MulAut H, Function.Injective f

def «Коуровка_5_39» : Prop :=
  ∀ (G : Type u) [Group G], Countable G →
    ∃ (H : Type u) (_ : Group H), Group.FG H ∧
      Subgroup.derivedSeries H 4 = ⊥ ∧ FaithfulAutomorphisms G H

def «Коуровка_5_39_разрешимая» : Prop :=
  ∀ (G : Type u) [Group G], Countable G →
    ∃ (H : Type u) (_ : Group H), Group.FG H ∧ Group.IsSolvable H ∧ FaithfulAutomorphisms G H

theorem «Коуровка_5_39_ослабление» (h : «Коуровка_5_39».{u}) :
    «Коуровка_5_39_разрешимая».{u} := by
  intro G inst hc
  obtain ⟨H, instH, hfg, h₄, hf⟩ := h G hc
  exact ⟨H, instH, hfg, ⟨4, h₄⟩, hf⟩

/-- При строгом чтении «счётная» (мощности ℵ₀) получаем равносильную задачу:
любая группа не более чем счётной мощности вкладывается в G × ℤ. -/
theorem countably_infinite_iff (P : ∀ (H : Type u) [Group H], Prop) :
    (∀ (G : Type u) [Group G], Countable G →
      ∃ (H : Type u) (_ : Group H), P H ∧ FaithfulAutomorphisms G H) ↔
    (∀ (G : Type u) [Group G], Countable G → Infinite G →
      ∃ (H : Type u) (_ : Group H), P H ∧ FaithfulAutomorphisms G H) := by
  constructor
  · exact fun h G _ hc _ => h G hc
  · intro h G _ hc
    have : Countable (Multiplicative ℤ) := .of_equiv ℤ Multiplicative.ofAdd
    obtain ⟨H, instH, hP, f, hf⟩ := h (G × Multiplicative ℤ) inferInstance inferInstance
    exact ⟨H, instH, hP, f.comp (MonoidHom.inl G (Multiplicative ℤ)),
      hf.comp (fun _ _ hxy => congrArg Prod.fst hxy)⟩

theorem «Коуровка_5_39_hypotheses_satisfiable» :
    Countable (Multiplicative ℤ) ∧ Infinite (Multiplicative ℤ) :=
  ⟨.of_equiv ℤ Multiplicative.ofAdd, inferInstance⟩

def «Коуровка_8_52» : Prop :=
  ∃ (G : Type u) (_ : Group G), Infinite G ∧ Group.IsFinitelyPresented G ∧ IsMulTorsion G

def ShaptalaHypotheses {X : Type u} [Group X] (N T : Subgroup X) : Prop :=
  IsFreeGroup X ∧ ¬ IsCyclic X ∧ N.Normal ∧ N ≠ ⊥ ∧ T ≠ ⊤ ∧ N ≤ T ∧ ¬ IsCoatom N

def «Коуровка_11_115» : Prop :=
  ∀ (X : Type u) [Group X] (N T : Subgroup X), ShaptalaHypotheses N T → ⁅T, N⁆ < ⁅(⊤ : Subgroup X), N⁆

/-- Прообраз кратных d при суммировании показателей всех букв. -/
def degree {I : Type*} : FreeGroup I →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd 1

def multiples (I : Type*) (d : ℤ) : Subgroup (FreeGroup I) :=
  (AddSubgroup.zmultiples d).toSubgroup.comap degree

theorem power_mem {I : Type*} (i : I) (n : ℕ) (d : ℤ) :
    FreeGroup.of i ^ n ∈ multiples I d ↔ d ∣ (n : ℤ) := by
  change (degree (FreeGroup.of i ^ n)).toAdd ∈ AddSubgroup.zmultiples d ↔ _
  simp [degree, Int.mem_zmultiples_iff]

private theorem multiples_chain {I : Type*} (i : I) :
    (⊥ : Subgroup (FreeGroup I)) < multiples I 4 ∧
    multiples I 4 < multiples I 2 ∧ multiples I 2 < ⊤ := by
  have h₄ := (power_mem i 4 4).2 (by decide)
  have h₂ := (power_mem i 2 2).2 (by decide)
  have h₁ := (power_mem i 1 2).not.mpr (by decide)
  refine ⟨lt_of_le_of_ne bot_le ?_, lt_of_le_not_ge ?_ ?_, lt_of_le_not_ge le_top ?_⟩
  · intro he
    rw [← he, Subgroup.mem_bot] at h₄
    have h := congrArg (fun x => (degree x).toAdd) h₄
    simp [degree] at h
  · intro x hx
    change (degree x).toAdd ∈ AddSubgroup.zmultiples _ at hx ⊢
    rw [Int.mem_zmultiples_iff] at hx ⊢
    exact dvd_trans (by decide : (2 : ℤ) ∣ 4) hx
  · exact fun h => (by decide : ¬ (4 : ℤ) ∣ 2) ((power_mem i 2 4).1 (h h₂))
  · exact fun h => h₁ (h (Subgroup.mem_top _))

private theorem two_noncyclic : ¬ IsCyclic (FreeGroup (Fin 2)) :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) ((FreeGroup.isCyclic_iff_subsingleton.mp h).elim 0 1)

private theorem shaptala_pair : ShaptalaHypotheses (multiples (Fin 2) 4) (multiples (Fin 2) 2) := by
  obtain ⟨hn, hnt, ht⟩ := multiples_chain (0 : Fin 2)
  exact ⟨inferInstance, two_noncyclic, by unfold multiples; infer_instance,
    hn.ne', ht.ne, hnt.le, fun h => ht.ne (h.2 _ hnt)⟩

theorem «Коуровка_11_115_hypotheses_satisfiable» :
    ∃ N T : Subgroup (FreeGroup (Fin 2)), ShaptalaHypotheses N T := ⟨_, _, shaptala_pair⟩

theorem «Коуровка_11_115_false_without_noncyclic» :
    ∃ (X : Type) (_ : Group X) (N T : Subgroup X), IsFreeGroup X ∧ IsCyclic X ∧
      N.Normal ∧ N ≠ ⊥ ∧ T ≠ ⊤ ∧ N ≤ T ∧ ¬ IsCoatom N ∧ ¬ ⁅T,N⁆ < ⁅(⊤ : Subgroup X),N⁆ := by
  obtain ⟨hn, hnt, ht⟩ := multiples_chain (0 : Fin 1)
  let : IsCyclic (FreeGroup (Fin 1)) := FreeGroup.isCyclic_iff_subsingleton.mpr inferInstance
  let := IsCyclic.commGroup (α := FreeGroup (Fin 1))
  refine ⟨FreeGroup (Fin 1), _, multiples _ 4, multiples _ 2, inferInstance, inferInstance,
    by unfold multiples; infer_instance, hn.ne', ht.ne, hnt.le, fun h => ht.ne (h.2 _ hnt), ?_⟩
  have hc : ⁅(⊤ : Subgroup (FreeGroup (Fin 1))), multiples (Fin 1) 4⁆ = ⊥ :=
    Subgroup.commutator_top_left_eq_bot_iff_le_center.mpr (by simp [Subgroup.center_eq_top])
  rw [hc]
  exact not_lt_bot

theorem «Коуровка_11_115_false_without_nontrivial» :
    ∃ N T : Subgroup (FreeGroup (Fin 2)), N = ⊥ ∧ N.Normal ∧ T ≠ ⊤ ∧ N ≤ T ∧
      ¬ IsCoatom N ∧ ¬ ⁅T, N⁆ < ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), N⁆ := by
  obtain ⟨hn, hnt, ht⟩ := multiples_chain (0 : Fin 2)
  exact ⟨⊥, _, rfl, inferInstance, ht.ne, bot_le, fun h => ht.ne (h.2 _ (hn.trans hnt)), by simp⟩

theorem «Коуровка_11_115_false_without_proper» :
    ∃ N T : Subgroup (FreeGroup (Fin 2)), N.Normal ∧ N ≠ ⊥ ∧ T = ⊤ ∧ N ≤ T ∧
      ¬ IsCoatom N ∧ ¬ ⁅T, N⁆ < ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), N⁆ := by
  obtain ⟨_, _, hN, hn, _, _, hm⟩ := shaptala_pair
  exact ⟨_, ⊤, hN, hn, rfl, le_top, hm, lt_irrefl _⟩

/-- Конечная цепь от единичной подгруппы до всей группы, включая цепь длины нуль. -/
def HasSeries {G : Type u} [Group G] (step : Subgroup G → Subgroup G → Prop) : Prop :=
  ∃ (n : ℕ) (s : Fin (n+1) → Subgroup G), s 0 = ⊥ ∧ s (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, step (s i.castSucc) (s i.succ)

def HasCompositionSeries (G : Type u) [Group G] : Prop :=
  HasSeries fun A B : Subgroup G => A < B ∧ (A.subgroupOf B).Normal ∧
    ∀ C : Subgroup G, A < C → C < B → ¬ (C.subgroupOf B).Normal

def HasPrincipalSeries (G : Type u) [Group G] : Prop :=
  HasSeries fun A B : Subgroup G => A < B ∧ A.Normal ∧ B.Normal ∧
    ∀ C : Subgroup G, A < C → C < B → ¬ C.Normal

def Factors {G : Type u} [Group G] (A B : Subgroup G) : Prop :=
  ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g

def «Коуровка_16_30» : Prop :=
  ∀ (G : Type u) [Group G] (A B : Subgroup G), Factors A B →
    (HasCompositionSeries A → HasCompositionSeries B → HasCompositionSeries G) ∧
    (HasPrincipalSeries A → HasPrincipalSeries B → HasPrincipalSeries G)

private theorem twoTerms {G : Type*} [Group G] {step : Subgroup G → Subgroup G → Prop}
    (h : step ⊥ ⊤) : HasSeries step :=
  ⟨1, ![⊥, ⊤], rfl, rfl, fun i => by fin_cases i; exact h⟩

private theorem primeSeries (G : Type*) [Group G] (hG : Nat.card G = 2) :
    HasCompositionSeries G ∧ HasPrincipalSeries G := by
  let : Fact (Nat.card G).Prime := ⟨hG ▸ Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have no_middle (C : Subgroup G) (h₁ : ⊥ < C) (h₂ : C < ⊤) : False :=
    C.eq_bot_or_eq_top_of_prime_card.elim h₁.ne' h₂.ne
  exact ⟨twoTerms ⟨bot_lt_top, by infer_instance, fun C h₁ h₂ _ => no_middle C h₁ h₂⟩,
    twoTerms ⟨bot_lt_top, inferInstance, inferInstance, fun C h₁ h₂ _ => no_middle C h₁ h₂⟩⟩

private theorem trivialSeries {G : Type*} [Group G] [Subsingleton G]
    (step : Subgroup G → Subgroup G → Prop) : HasSeries step :=
  ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, Fin.elim0⟩

theorem «Коуровка_16_30_hypotheses_satisfiable» :
    ∃ A B : Subgroup (Multiplicative (ZMod 2)), Factors A B ∧ Nat.card A = 2 ∧
      HasCompositionSeries A ∧ HasCompositionSeries B ∧ HasPrincipalSeries A ∧ HasPrincipalSeries B := by
  let A : Subgroup (Multiplicative (ZMod 2)) := ⊤
  let B : Subgroup (Multiplicative (ZMod 2)) := ⊥
  have hA : Nat.card A = 2 := by rw [Subgroup.card_top]; exact Nat.card_zmod 2
  obtain ⟨hc, hp⟩ := primeSeries A hA
  exact ⟨A, B, fun g => ⟨g, trivial, 1, Subgroup.one_mem _, mul_one g⟩, hA,
    hc, trivialSeries _, hp, trivialSeries _⟩

def «Коуровка_16_63» : Prop :=
  ∃ (p : ℕ) (G : Type u) (_ : Group G), p.Prime ∧ IsPGroup p G ∧ Finite G ∧ Nontrivial G ∧
    Odd (Nat.card G) ∧ Nat.card (MulAut G) = Nat.card G

theorem «Коуровка_16_63_false_without_nontrivial» :
    Nat.Prime 3 ∧ IsPGroup 3 Unit ∧ Finite Unit ∧ Subsingleton Unit ∧ Odd (Nat.card Unit) ∧
      Nat.card (MulAut Unit) = Nat.card Unit := by
  refine ⟨by decide, IsPGroup.of_card (n := 0) (by simp), inferInstance, inferInstance, ?_, ?_⟩
  · simp
  · simp

def IsLinearGroup (G : Type u) [Group G] : Prop :=
  ∃ (K : Type v) (_ : Field K) (n : ℕ) (f : G →* Matrix.GeneralLinearGroup (Fin n) K),
    Function.Injective f

def «Коуровка_16_78» : Prop :=
  ∃ (G : Type u) (_ : Group G), IsLinearGroup.{u,v} G ∧ ¬ IsMulCommutative G ∧
    IsSimpleGroup G ∧ ∀ x : G, orderOf x ≠ 2

/-- Системный нормализатор — пересечение нормализаторов силовской системы дополнений. -/
def IsSystemNormalizer {G : Type u} [Group G] (S : Subgroup G) : Prop :=
  ∃ C : {p : ℕ // p.Prime ∧ p ∣ Nat.card G} → Subgroup G,
    (∀ p, ¬ p.val ∣ Nat.card (C p) ∧ ∃ k : ℕ, (C p).index = p.val ^ k) ∧
    S = ⨅ p, Subgroup.normalizer (C p)

def SystemBound (n : ℕ) : Prop :=
  ∀ (G : Type u) [Group G], Finite G → Group.IsSolvable G →
    ∃ S : Fin n → Subgroup G, (∀ i, IsSystemNormalizer (S i)) ∧
      (⨆ k, Subgroup.upperCentralSeries G k) = ⨅ i, S i

def «Коуровка_17_39» : Prop := ∃ n : ℕ, 0 < n ∧ SystemBound.{u} n

theorem «Коуровка_17_39_hypotheses_satisfiable» :
    Finite (Multiplicative (ZMod 3)) ∧ Group.IsSolvable (Multiplicative (ZMod 3)) :=
  ⟨inferInstance, inferInstance⟩

/-- Код: число образующих и список слов из пар (номер образующей, знак). -/
abbrev PresentationCode := ℕ × List (List (ℕ × Bool))

def readWord (n : ℕ) : List (ℕ × Bool) → FreeGroup (Fin n)
  | [] => 1
  | (i,b) :: rest => (if h : i < n then
      (if b then FreeGroup.of ⟨i,h⟩ else (FreeGroup.of ⟨i,h⟩)⁻¹) else 1) * readWord n rest

def «Коуровка_17_124» : Prop :=
  REPred fun c : PresentationCode =>
    (∀ w ∈ c.2, ∀ a ∈ w, a.1 < c.1) ∧
    Subgroup.derivedSeries (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) 2 = ⊥

/-- Автоморфизм C₄ × C₂ определяется образами двух стандартных образующих. -/
abbrev Eight := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
private def e₄ : Eight := (Multiplicative.ofAdd 1, 1)
private def e₂ : Eight := (1, Multiplicative.ofAdd 1)
private def evaluate (p : Eight × Eight) (x : Eight) : Eight :=
  p.1 ^ x.1.toAdd.val * p.2 ^ x.2.toAdd.val

private theorem generated (x : Eight) : evaluate (e₄, e₂) x = x := by decide +revert

private def admissible (p : Eight × Eight) : Prop :=
  Function.Injective (evaluate p) ∧ ∀ x y, evaluate p (x*y) = evaluate p x * evaluate p y

private instance (p : Eight × Eight) : Decidable (admissible p) := by
  unfold admissible
  infer_instance

private theorem evaluate_images (e : MulAut Eight) (x : Eight) :
    evaluate (e e₄, e e₂) x = e x := by
  conv_rhs => rw [← generated x]
  simp [evaluate]

private noncomputable def imagesEquiv : MulAut Eight ≃ {p // admissible p} where
  toFun e := ⟨(e e₄, e e₂), by
    have h : evaluate (e e₄, e e₂) = e := funext (evaluate_images e)
    exact ⟨by rw [h]; exact e.injective, fun x y => by rw [h]; exact e.map_mul x y⟩⟩
  invFun p := { Equiv.ofBijective (evaluate p.val)
                  ((Finite.injective_iff_bijective).mp p.property.1) with
                map_mul' := p.property.2 }
  left_inv e := MulEquiv.ext (evaluate_images e)
  right_inv p := by
    apply Subtype.ext
    change (evaluate p.val e₄, evaluate p.val e₂) = p.val
    rcases p with ⟨⟨a,b⟩, _⟩
    simp [evaluate, e₄, e₂, ZMod.val_one_eq_one_mod]

theorem «Коуровка_16_63_false_without_odd» :
    Nat.Prime 2 ∧ IsPGroup 2 Eight ∧ Finite Eight ∧ Nontrivial Eight ∧
      ¬ Odd (Nat.card Eight) ∧ Nat.card (MulAut Eight) = Nat.card Eight := by
  have h8 : Nat.card Eight = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have hc : Fintype.card {p // admissible p} = 8 := by decide +kernel
  exact ⟨by decide, IsPGroup.of_card (n := 3) h8, inferInstance, inferInstance,
    h8 ▸ (by decide : ¬ Odd 8), (Nat.card_congr imagesEquiv).trans
      (Nat.card_eq_fintype_card.trans (hc.trans h8.symm))⟩

/-- Подгруппа порядка три в мультипликативной группе поля из семи элементов. -/
def twoModSeven : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
abbrev C₃ := Subgroup.zpowers twoModSeven

theorem «Коуровка_16_78_false_without_nonabelian» :
    IsLinearGroup.{0,0} C₃ ∧ IsMulCommutative C₃ ∧ IsSimpleGroup C₃ ∧
      ∀ x : C₃, orderOf x ≠ 2 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h3 : Nat.card C₃ = 3 := (Nat.card_zpowers twoModSeven).trans
    (orderOf_eq_prime (by decide : twoModSeven ^ 3 = 1) (by decide : twoModSeven ≠ 1))
  refine ⟨⟨ZMod 7, inferInstance, 1,
    (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp C₃.subtype, ?_⟩,
    inferInstance, isSimpleGroup_of_prime_card h3, ?_⟩
  · intro a b h
    have hd := congrArg Matrix.GeneralLinearGroup.det h
    apply Subtype.ext
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1) a.val) =
      Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1) b.val) at hd
    simpa only [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one] using hd
  · intro x hx
    have hd := orderOf_dvd_natCard x
    rw [hx, h3] at hd
    exact (by decide : ¬ 2 ∣ 3) hd

end KourovkaRu

end
