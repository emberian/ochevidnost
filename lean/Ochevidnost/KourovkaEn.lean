/-
Kourovka Notebook (21st ed., arXiv:1401.0300v50) — English statements,
formalized independently by Devin as `Prop` definitions in Lean 4.36.0 + Mathlib v4.36.0.
Each `Kourovka_*` declaration is a closed `Prop` matching the published
English wording; nothing is proved or disproved here.
-/
module
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace KourovkaEn

open scoped Pointwise

universe u

/-! ## Kourovka ♯5.39 (P. M. Neumann)

"Prove that every countable group can act faithfully as a group of
automorphisms of a finitely generated soluble group (of derived length at
most 4)." -/

/-- Every countable group acts faithfully by automorphisms on some finitely
    generated soluble group of derived length at most 4. -/
def Kourovka_5_39_en : Prop :=
  ∀ (G : Type u) [Group G] [Countable G],
    ∃ (H : Type u) (_ : Group H),
      Group.FG H ∧ Group.IsSolvable H ∧ Subgroup.derivedSeries H 4 = ⊥ ∧
        ∃ (_ : MulDistribMulAction G H), FaithfulSMul G H

/-- The variant without the parenthetical derived-length bound. -/
def Kourovka_5_39_solvable_en : Prop :=
  ∀ (G : Type u) [Group G] [Countable G],
    ∃ (H : Type u) (_ : Group H),
      Group.FG H ∧ Group.IsSolvable H ∧
        ∃ (_ : MulDistribMulAction G H), FaithfulSMul G H

/-! ## Kourovka ♯8.52 (A. Yu. Olshanskii)

"(Well-known problem.) Do there exist infinite finitely presented periodic
groups?" -/

/-- `G` is finitely presented: it is isomorphic to `FreeGroup α` modulo a
    finite set of relators, with `α` finite. -/
def IsFinitelyPresented (G : Type u) [Group G] : Prop :=
  ∃ (α : Type u) (_ : Finite α) (rels : Set (FreeGroup α)),
    rels.Finite ∧ Nonempty (G ≃* PresentedGroup rels)

def Kourovka_8_52_en : Prop :=
  ∃ (G : Type u) (_ : Group G),
    IsFinitelyPresented G ∧ Infinite G ∧ ∀ g : G, IsOfFinOrder g

/-! ## Kourovka ♯11.115 (V. P. Shaptala)

"Suppose that X is a free non-cyclic group, N is a non-trivial normal
subgroup of X and T is a proper subgroup of X containing N. Is it true that
[T, N] < [X, N] if N is not maximal in X?" -/

/-- `N` is a maximal proper normal subgroup of `G`. -/
def IsMaximalNormalSubgroup {G : Type u} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊤ ∧
    ∀ M : Subgroup G, M.Normal → N ≤ M → M = N ∨ M = ⊤

def Kourovka_11_115_en : Prop :=
  ∀ (X : Type u) (_ : Group X)
    (_hfree : ∃ (ι : Type u), Nonempty (X ≃* FreeGroup ι) ∧ 1 < Cardinal.mk ι)
    (N T : Subgroup X) (_hN : N.Normal) (_hNne : N ≠ ⊥)
    (_hTN : N ≤ T) (_hT : T ≠ ⊤) (_hNmax : ¬ IsMaximalNormalSubgroup N),
    ⁅T, N⁆ < ⁅(⊤ : Subgroup X), N⁆

/-! ## Kourovka ♯16.30 (V. A. Vedernikov)

"Let G = AB be a group that is the product of two subgroups A and B, each of
which has a composition (chief) series. Must G have a composition (chief)
series?"  — `G` is not assumed finite. -/

/-- The factor `K/H` (with `H ⊲ K`, `H < K`) is simple: no subgroup `M`
    with `H ≤ M ≤ K` that is normal in `K` lies strictly between `H` and
    `K`.  Since `H < K`, the factor is also nontrivial. -/
def FactorSimple {G : Type u} [Group G] (H K : Subgroup G) : Prop :=
  ∀ M : Subgroup G, H ≤ M → M ≤ K → (M.subgroupOf K).Normal → M = H ∨ M = K

/-- A composition chain: a finite strictly ascending list of subgroups in
    which each term is normal in the next and each factor is simple. -/
def IsCompositionChain {G : Type u} [Group G] (L : List (Subgroup G)) : Prop :=
  L.IsChain (fun H K => H < K ∧ (H.subgroupOf K).Normal ∧ FactorSimple H K)

/-- A group has a composition series iff there is a finite composition
    chain from `⊥` to `⊤`. -/
def HasCompositionSeries (G : Type u) [Group G] : Prop :=
  ∃ L : List (Subgroup G), IsCompositionChain L ∧
    L.head? = some ⊥ ∧ L.getLast? = some ⊤

/-- A chief chain: a finite strictly ascending list of `G`-normal subgroups
    such that no `G`-normal subgroup lies strictly between successive terms
    (each factor is a minimal normal subgroup of the corresponding quotient
    of `G`). -/
def IsChiefChain {G : Type u} [Group G] (L : List (Subgroup G)) : Prop :=
  (∀ H ∈ L, H.Normal) ∧
  L.IsChain (fun H K => H < K ∧
    ∀ M : Subgroup G, M.Normal → H ≤ M → M ≤ K → M = H ∨ M = K)

def HasChiefSeries (G : Type u) [Group G] : Prop :=
  ∃ L : List (Subgroup G), IsChiefChain L ∧
    L.head? = some ⊥ ∧ L.getLast? = some ⊤

/-- `G = AB` as a product of two subgroups. -/
def IsProductOf {G : Type u} [Group G] (A B : Subgroup G) : Prop :=
  ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g

/-- Must `G = AB` have a composition series when `A` and `B` do? -/
def Kourovka_16_30_en_comp : Prop :=
  ∀ (G : Type u) [Group G] (A B : Subgroup G),
    IsProductOf A B →
    HasCompositionSeries A → HasCompositionSeries B →
    HasCompositionSeries G

/-- Chief-series variant. -/
def Kourovka_16_30_en_chief : Prop :=
  ∀ (G : Type u) [Group G] (A B : Subgroup G),
    IsProductOf A B →
    HasChiefSeries A → HasChiefSeries B →
    HasChiefSeries G

/-! ## Kourovka ♯16.63 (D. MacHale)

"Is there a non-trivial finite p-group G of odd order such that
|Aut G| = |G|?" -/

def Kourovka_16_63_en : Prop :=
  ∃ (p : ℕ) (G : Type u) (_ : Group G) (_ : Fintype G),
    p.Prime ∧ IsPGroup p G ∧ Nontrivial G ∧ Odd (Fintype.card G) ∧
      Nat.card (G ≃* G) = Fintype.card G

/-! ## Kourovka ♯16.78 (B. Poizat)

"Do there exist linear non-abelian simple groups without involutions?" -/

def Kourovka_16_78_en : Prop :=
  ∃ (K : Type u) (_ : Field K) (n : ℕ) (G : Subgroup (GL (Fin n) K)),
    IsSimpleGroup G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      ∀ g : G, orderOf g ≠ 2

/-! ## Kourovka ♯19.56 (V. S. Monakhov)

"A ⋆-commutator is a commutator [x, y] of two elements x, y of coprime
prime-power orders.  Is a finite group G soluble if |ab| ≥ |a||b| for any
⋆-commutators a and b of coprime orders?" -/

/-- `a` is a ⋆-commutator: `a = [x, y] = x⁻¹y⁻¹xy` where `x` and `y` have
    coprime prime-power orders. -/
def IsStarCommutator {G : Type u} [Group G] (a : G) : Prop :=
  ∃ x y : G, a = x⁻¹ * y⁻¹ * x * y ∧
    ∃ p q m n : ℕ, p.Prime ∧ q.Prime ∧
      orderOf x = p ^ m ∧ orderOf y = q ^ n ∧
      Nat.Coprime (orderOf x) (orderOf y)

/-- If `|ab| ≥ |a|·|b|` for all ⋆-commutators `a, b` of coprime order, is a
    finite group `G` soluble? -/
def Kourovka_19_56_en : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G],
    (∀ a b : G, IsStarCommutator a → IsStarCommutator b →
      Nat.Coprime (orderOf a) (orderOf b) →
      orderOf (a * b) ≥ orderOf a * orderOf b) →
    Group.IsSolvable G

/-! ## Kourovka ♯21.40 (A. Dantas, E. de Melo)

"Let G be a subgroup of GL(n, ℚ) with finitely many orbits under
automorphisms.  Is G a virtually soluble group?" -/

/-- A group is virtually soluble iff it has a soluble subgroup of finite
    index. -/
def IsVirtuallySolvable (G : Type u) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsSolvable H

def Kourovka_21_40_en : Prop :=
  ∀ (n : ℕ) (G : Subgroup (GL (Fin n) ℚ)),
    Fintype (Quotient (MulAction.orbitRel (G ≃* G) G)) →
    IsVirtuallySolvable G

end KourovkaEn
