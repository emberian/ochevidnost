import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Tauto
import Mathlib.Data.Set.Lattice.Indexed
import Ochevidnost.Fidelity

/-! Russian terms and proof steps elaborated in their local mathematical context. -/

namespace Ochevidnost.Russian
open Lean Meta Elab Term Tactic

private def mathematicalHead (stx : Syntax) : TermElabM (Expr × Expr) := do
  let head ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← whnf (← instantiateMVars (← inferType head))
  if type.hasExprMVar then
    throwErrorAt stx "the Russian term requires a head of known type"
  return (head, type)

/-- A type carrying a group structure and a natural-number element select
different predicates. The predicates are resolved by Lean's local instances. -/
elab "простой " arg:term:arg : term <= expected => do
  let (head, type) ← mathematicalHead arg
  let name ← if type.isSort then pure ``IsSimpleGroup
    else if ← isDefEq type (mkConst ``Nat) then pure ``Nat.Prime
    else throwErrorAt arg "«простой» expects a natural number or a group type"
  let value ← mkAppM name #[head]
  let value ← if type.isSort then mkAppOptM name #[some head, none] else pure value
  Term.ensureHasType expected value

/-- The order of a group is the cardinality of its carrier. In the element
reading it is the least positive exponent giving the identity, or zero. -/
elab "порядок " arg:term:arg : term <= expected => do
  let (head, type) ← mathematicalHead arg
  let carrier := if type.isSort then head else type
  let _ ← synthInstance (← mkAppM ``Group #[carrier])
  Term.ensureHasType expected (← mkAppM (if type.isSort then ``Nat.card else ``orderOf) #[head])

section
variable {G : Type*} [Group G]
example (n : ℕ) : (простой n) ↔ Nat.Prime n := Iff.rfl
example : (простой G) ↔ IsSimpleGroup G := Iff.rfl
example : (порядок G) = Nat.card G := rfl
example (g : G) : (порядок g) = orderOf g := rfl
end

/-- Unfold only the mathematical vocabulary declared by this document. -/
private def solveStep : TacticM Unit := withMainContext do
  let rules := Fidelity.localDefinitions (← getEnv) ++ #[``Set.mem_setOf_eq, ``Set.mem_univ,
    ``true_and, ``and_true, ``not_exists, ``Classical.not_forall]
  let defs : TSyntaxArray ``Parser.Tactic.simpLemma ← rules.mapM fun n =>
    `(Parser.Tactic.simpLemma| $(mkIdent n):term)
  evalTactic (← `(tactic|
    (classical
     simp only [$defs,*] at *
     all_goals first | assumption | tauto | grind)))

/-- An unproved set identity in the text is checked pointwise. -/
elab "очевидность_множеств" : tactic => do
  try evalTactic (← `(tactic| apply Set.ext; intro x)) catch _ => pure ()
  solveStep

end Ochevidnost.Russian
