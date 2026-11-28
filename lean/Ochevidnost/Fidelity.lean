import Lean

/-!
# Coverage of Russian definitions by the current chapter's theorems

Every Russian definition command registers its elaborated constant. A chapter runs
`#assert_definitions_load_bearing` after its mathematical claims and before any
identifications with an external library. Each registered name must be reachable
through the types or bodies of a named, non-trivial universal theorem. Membership
in this graph is structural evidence. The separate `#tooth` experiment checks
whether a particular change breaks a stored proof.
-/

namespace Ochevidnost.Fidelity
open Lean Elab Command

/-- This registry lives through sections and namespaces and starts empty in each module. -/
private initialize definitions : EnvExtension (Array Name) ← registerEnvExtension (pure #[])

/-- Russian definitions, in the order in which the chapter introduced them. -/
def localDefinitions (env : Environment) : Array Name := definitions.getState env

/-- Called by the definition elaborator with the kernel name of the declaration it created. -/
def registerDefinition (name : Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  unless (env.getModuleIdxFor? name).isNone && env.isSafeDefinition name do
    throwError "expected a safe definition in the current module, got {name}"
  modifyEnv fun env => definitions.modifyState env (·.push name)

/-- The structural criterion for a universal claim demands a data binder used in
its scope. It excludes `True`, reflexive equality/equivalence, and concluding a
hypothesis verbatim. Comparisons are syntactic to avoid unfolding the very
definitions whose mathematical content the theorem is meant to exercise. -/
private partial def isClaim (e : Expr) (dataUsed := false) (hyps : Array Expr := #[]) :
    MetaM Bool := do
  match e.consumeMData with
  | .letE n t v b _ =>
    Meta.withLetDecl n t v fun x => isClaim (b.instantiate1 x) dataUsed hyps
  | .forallE n d b bi =>
    let prop ← Meta.isProp d
    let dataUsed := dataUsed || (!bi.isInstImplicit && !prop && b.hasLooseBVar 0)
    Meta.withLocalDecl n bi d fun x =>
      isClaim (b.instantiate1 x) dataUsed (if prop then hyps.push d else hyps)
  | goal =>
    unless dataUsed && !goal.isConstOf ``True && !hyps.contains goal do return false
    if let some (_, lhs, rhs) := goal.eq? then return lhs != rhs
    if let some (lhs, rhs) := goal.iff? then return lhs != rhs
    return true

/-- Imported declarations precede all the registered definitions. Traversing the
local part of the graph, including opaque bodies and proof terms, suffices. -/
private def localClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let localDecls := env.constants.map₂
  let mut visited : NameSet := {}
  let mut todo := roots
  while let n :: rest := todo do
    todo := rest
    if visited.contains n then continue
    let some decl := localDecls.find? n | continue
    visited := visited.insert n
    todo := decl.getUsedConstantsAsSet.toList ++ todo
  return visited

private def checkDefinitions (introduced : Array Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut witnesses : List Name := []
  for (n, ci) in env.constants.map₂.toList do
    let .thmInfo thm := ci | continue
    if (privateToUserName n).isInternalDetail || (← liftCoreM <| Meta.isEqnThm n) then continue
    if (← liftTermElabM <| isClaim thm.type) && !(← collectAxioms n).contains ``sorryAx then
      witnesses := n :: witnesses
  let covered := localClosure env witnesses
  let missing := introduced.toList.filter (!covered.contains ·)
  unless missing.isEmpty do
    throwError "Russian definitions without a non-trivial universal theorem: {MessageData.joinSep (missing.map MessageData.ofName) ", "}"

elab "#assert_definitions_load_bearing" : command => do
  checkDefinitions (localDefinitions (← getEnv))

end Ochevidnost.Fidelity

namespace Ochevidnost.Fidelity.Checks
open Ochevidnost.Fidelity

def successor (n : Nat) := n + 1
def viaSuccessor := successor

theorem closedExample : successor 2 = 3 := rfl
theorem reflexive (n : Nat) : viaSuccessor n = viaSuccessor n := rfl
theorem givenAgain (n : Nat) : viaSuccessor n = 3 → viaSuccessor n = 3 := id

/-- error: Russian definitions without a non-trivial universal theorem: Ochevidnost.Fidelity.Checks.successor -/
#guard_msgs in
run_cmd checkDefinitions #[``successor]

theorem viaSuccessor_spec (n : Nat) : viaSuccessor n = n + 1 := rfl
run_cmd checkDefinitions #[``successor]

end Ochevidnost.Fidelity.Checks
