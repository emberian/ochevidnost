import Lean
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple

/-! Native elaboration experiments for Lean and Mathlib v4.36.0.
The controlled examples delimit binders and retain Lean notation inside formulas. -/

set_option autoImplicit false

namespace Ochevidnost.Spike
open Lean Meta Elab Command Term Tactic
open Lean.Parser.Term (bracketedBinder)

elab "Определение" "." "Назовем" name:ident bs:bracketedBinder* ":" ty:term ":=" body:term :
    command => do
  elabCommand (← `(def $name $bs* : $ty := $body))

elab "Теорема" name:ident bs:bracketedBinder* ":" ty:term
    "Доказательство" "." proof:Lean.Parser.Tactic.tacticSeq : command => do
  elabCommand (← `(theorem $name $bs* : $ty := by $proof))

-- In 4.36 the leading word of a tactic is normally a non-reserved identifier.
-- A dedicated category registers the Cyrillic words as tokens in their own right.
declare_syntax_cat ochStep
syntax "Пусть" ident : ochStep
syntax "Полагая" ident ":=" term : ochStep
syntax "в" "силу" ident term:max* : ochStep
syntax "очевидно" : ochStep

elab step:ochStep : tactic => do
  match step with
  | `(ochStep| Пусть $x) => liftMetaTactic fun goal => do
    let (_, next) ← goal.intro x.getId
    return [next]
  | `(ochStep| Полагая $x := $v) => evalTactic (← `(tactic| let $x := $v))
  | `(ochStep| в силу $h $args*) => evalTactic (← `(tactic| exact $h:ident $args*))
  -- This rung can construct exactly a local hypothesis or Eq.refl (modulo conversion).
  | `(ochStep| очевидно) => liftMetaTactic fun goal => do
    unless ← goal.assumptionCore do goal.refl
    return []
  | _ => throwUnsupportedSyntax

private def subjectAndType (stx : Syntax) : TermElabM (Expr × Expr) := withRef stx do
  let x ← Term.elabTerm stx none
  let ty ← whnf (← inferType x)
  Term.tryPostponeIfMVar ty
  if ty.isMVar then throwError "уточните тип терма"
  return (x, ty)

private def requireGroup (carrier : Expr) : TermElabM Unit := do
  discard <| synthInstance (← mkAppM ``Group #[carrier])

-- Both inflections invoke the same elaborator. The subject has already been resolved
-- in the current local context, including any local instances and definitions.
elab ("простой" <|> "простая") arg:term:max : term => withRef arg do
  let (x, ty) ← subjectAndType arg
  if ty.isConstOf ``Nat then return ← mkAppM ``Nat.Prime #[x]
  if ty.isSort then return ← mkAppOptM ``IsSimpleGroup #[some x, none]
  throwError "для типа {ty} не определено значение «простой»"

elab "порядок" arg:term:max : term => withRef arg do
  let (x, ty) ← subjectAndType arg
  if ty.isSort then
    requireGroup x
    return ← mkAppM ``Nat.card #[x]
  requireGroup ty
  return ← mkAppM ``orderOf #[x]

universe u

Теорема «простоеЧисло» (p : ℕ) : простой p = Nat.Prime p
Доказательство. очевидно

Теорема «простаяГруппа» (G : Type u) [Group G] : простой G = IsSimpleGroup G
Доказательство. очевидно

Теорема «согласование» (G : Type u) [Group G] : простая G = простой G
Доказательство. очевидно

Теорема «порядокГруппы» (G : Type u) [Group G] : порядок G = Nat.card G
Доказательство. очевидно

Теорема «порядокЭлемента» (G : Type u) [Group G] (g : G) : порядок g = orderOf g
Доказательство. очевидно

Теорема «простотаПоУсловию» (n : ℕ) : Nat.Prime n → простой n
Доказательство.
  Пусть h
  Полагая p := n
  show простой p
  в силу h

Теорема «перваяКомпонента» (P Q : Prop) (h : P ∧ Q) : P
Доказательство.
  fail_if_success очевидно
  в силу And.left h

example (α : Type u) (x : α) : x = x := by
  fail_if_success have : ℕ := порядок α
  fail_if_success have : ℕ := порядок x
  fail_if_success have : Prop := простой x
  очевидно

-- Prop-valued second component of a dependent pair. Projecting the tag computes.
macro "осуществимо" x:ident ":" ty:term "," spec:term : term =>
  `({ $x : $ty // $spec })

/-- The axioms of the named constant are exactly the listed ones, no more and no fewer. -/
elab "#assert_axioms " id:ident " = " "[" expected:ident,* "]" : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let expected ← expected.getElems.mapM fun ax => liftCoreM <| realizeGlobalConstNoOverloadWithInfo ax
  let actual := (← collectAxioms name).qsort Name.lt
  unless actual == expected.qsort Name.lt do
    throwErrorAt id "{name} depends on the axioms {actual.toList}, not on {expected.toList}"

-- The library's Rat.lt_of_le_of_ne has a transitive choice dependency in 4.36.
-- Use Kushner's cross products. Reduced fractions with equal products have
-- mutually divisible denominators, so cancelling the denominator gives equality.
private theorem eqOfCrossEq (r s : ℚ) (h : r.num * s.den = s.num * r.den) : r = s := by
  have habs := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have hrs : r.den ∣ s.den := r.reduced.symm.dvd_of_dvd_mul_left
    (habs ▸ Nat.dvd_mul_left r.den s.num.natAbs)
  have hsr : s.den ∣ r.den := s.reduced.symm.dvd_of_dvd_mul_left
    (habs.symm ▸ Nat.dvd_mul_left s.den r.num.natAbs)
  have hd := Nat.dvd_antisymm hrs hsr
  rw [hd] at h
  have nonzero : (s.den : Int) ≠ 0 := fun e => s.den_nz (Int.ofNat.inj e)
  exact Rat.ext (Int.eq_of_mul_eq_mul_right nonzero h) hd

private theorem ltOfCrossLt (r s : ℚ) (h : r.num * s.den < s.num * r.den) : r < s := by
  change r.blt s = true
  unfold Rat.blt
  split
  · rfl
  split
  · rename_i hz
    rw [hz, Int.zero_mul] at h
    exact decide_eq_true (Int.pos_of_mul_pos_left h (Int.natCast_pos.mpr r.den_pos))
  split
  · rename_i signs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at signs
    have hleft := Int.mul_nonneg (Int.le_of_lt signs.1) (Int.natCast_nonneg s.den)
    have hright := Int.mul_nonpos_of_nonpos_of_nonneg signs.2 (Int.natCast_nonneg r.den)
    exact False.elim (Int.not_lt_of_ge (Int.le_trans hright hleft) h)
  · exact decide_eq_true h

-- Kushner, Лекции по конструктивному математическому анализу (1973),
-- Ch. II, §1, Theorem 2(2), p. 121. For distinct rationals select > or <.
Определение. Назовем «сравнить» (r s : ℚ) (different : r ≠ s) :
    осуществимо greater : Bool, if greater then s < r else r < s :=
  if h : s.num * r.den < r.num * s.den then
    ⟨true, ltOfCrossLt s r h⟩
  else
    ⟨false, ltOfCrossLt r s (Int.lt_iff_le_and_ne.mpr
      ⟨Int.not_lt.mp h, fun he => different (eqOfCrossEq r s he)⟩)⟩

#assert_axioms «сравнить» = [propext, Quot.sound]

-- Recover the printed disjunction by reading the certified tag.
Теорема «разделениеРациональных» (r s : ℚ) : r ≠ s → s < r ∨ r < s
Доказательство.
  Пусть h
  obtain ⟨greater, evidence⟩ := «сравнить» r s h
  cases greater with
  | false => exact Or.inr evidence
  | true => exact Or.inl evidence

#assert_axioms «разделениеРациональных» = [propext, Quot.sound]

/-- error: Classical.propDecidable depends on the axioms [propext, Classical.choice, Quot.sound], not on [propext, Quot.sound] -/
#guard_msgs in
#assert_axioms Classical.propDecidable = [propext, Quot.sound]

-- A proper subset of the claimed list is rejected as well.
/-- error: Nat.add_comm depends on the axioms [], not on [propext, Quot.sound] -/
#guard_msgs in
#assert_axioms Nat.add_comm = [propext, Quot.sound]

example : («сравнить» ⟨1, 2, by decide, by decide⟩ ⟨1, 3, by decide, by decide⟩
    (by decide)).val = true := rfl
example : («сравнить» ⟨-1, 2, by decide, by decide⟩ ⟨1, 3, by decide, by decide⟩
    (by decide)).val = false := rfl

end Ochevidnost.Spike
