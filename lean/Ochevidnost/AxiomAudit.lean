import Lean

/-!
# Axiom audit

Every declaration of the project's modules, under whatever name, may depend on `propext`,
`Classical.choice` and `Quot.sound` and on no other axiom. The declarations are selected by the
module that declares them, so private and auxiliary names and names in foreign namespaces are
all included. `sorryAx`, `Lean.ofReduceBool` and any `axiom` of the project's own fail the audit.
-/

namespace Ochevidnost.AxiomAudit
open Lean Elab Command

def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The declarations of the imported modules that `ours` selects, and of the current module. -/
def declarations (env : Environment) (ours : Name → Bool) : Array Name := Id.run do
  let modules := env.header.moduleNames
  let mut out : Array Name := #[]
  for (name, _) in env.constants.map₁ do
    if let some idx := env.getModuleIdxFor? name then
      if ours modules[idx.toNat]! then out := out.push name
  for (name, _) in env.constants.map₂ do
    out := out.push name
  return out

/-- The axioms the given declarations depend on, in one traversal of their common closure. -/
partial def axiomsOf (env : Environment) (roots : Array Name) : Except String NameSet := do
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut todo := roots.toList
  while !todo.isEmpty do
    let n :: rest := todo | unreachable!
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throw s!"unknown constant {n}"
    let used (e : Expr) (acc : List Name) := e.getUsedConstantsAsSet.foldl (fun acc c => c :: acc) acc
    todo := used info.type todo
    match info with
    | .axiomInfo _ =>
      -- A theorem whose body the module system hides appears as an axiom here.
      unless getOriginalConstKind? env n == some .axiom do
        throw s!"the body of {n} is hidden, so its axioms cannot be audited"
      axioms := axioms.insert n
    | .defnInfo v => todo := used v.value todo
    | .thmInfo v => todo := used v.value todo
    | .opaqueInfo v => todo := used v.value todo
    | .inductInfo v => todo := v.ctors ++ todo
    | .quotInfo _ | .ctorInfo _ | .recInfo _ => pure ()
  return axioms

/-- Fail unless every axiom under `roots` is permitted, naming one declaration for each offender. -/
def check (roots : Array Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let axioms ← match axiomsOf env roots with
    | .ok axioms => pure axioms
    | .error reason => throwError "axiom audit failed: {reason}"
  let extra := axioms.toList.filter (!permitted.contains ·)
  if extra.isEmpty then return
  let mut lines : Array MessageData := #[]
  for ax in extra do
    let mut culprit := m!"(no single declaration found)"
    for root in roots do
      if (← collectAxioms root).contains ax then
        culprit := m!"{root}"
        break
    lines := lines.push m!"{ax}, reached from {culprit}"
  throwError "axiom audit failed: only propext, Classical.choice and Quot.sound are permitted\n{MessageData.joinSep lines.toList "\n"}"

private theorem hidden : True := trivial

-- Private names are audited: the selection is by module, not by name.
#guard_msgs in
run_cmd do
  let roots := declarations (← getEnv) fun _ => false
  unless roots.contains ``hidden && roots.contains ``check do
    throwError "the current module's declarations are not all selected"
  check roots

/-- error: axiom audit failed: only propext, Classical.choice and Quot.sound are permitted
Ochevidnost.AxiomAudit.«постулат», reached from Ochevidnost.AxiomAudit.«постулат» -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  elabCommand (← `(axiom $(mkIdent `«постулат») : 0 = 1))
  check (declarations (← getEnv) fun _ => false)

-- A private theorem that uses an axiom is found under its private name.
/-- error: axiom audit failed: only propext, Classical.choice and Quot.sound are permitted
sorryAx, reached from _private.Ochevidnost.AxiomAudit.0.Ochevidnost.AxiomAudit.«следствие» -/
#guard_msgs (error, drop warning) in
run_cmd withoutModifyingEnv do
  elabCommand (← `(private theorem $(mkIdent `«следствие») : 0 = 1 := sorry))
  check (declarations (← getEnv) fun _ => false)

/-- error: axiom audit failed: only propext, Classical.choice and Quot.sound are permitted
sorryAx, reached from Ochevidnost.AxiomAudit.«пробел» -/
#guard_msgs (error, drop warning) in
run_cmd withoutModifyingEnv do
  elabCommand (← `(theorem $(mkIdent `«пробел») : 0 = 1 := sorry))
  check (declarations (← getEnv) fun _ => false)

/-- error: axiom audit failed: only propext, Classical.choice and Quot.sound are permitted
Ochevidnost.AxiomAudit.«вычислено»._native.native_decide.ax_1_1, reached from Ochevidnost.AxiomAudit.«вычислено» -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  elabCommand (← `(theorem $(mkIdent `«вычислено») : 2 + 2 = 4 := by native_decide))
  check (declarations (← getEnv) fun _ => false)

end Ochevidnost.AxiomAudit
