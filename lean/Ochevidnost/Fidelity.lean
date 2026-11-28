import Lean

/-!
# Coverage of Russian definitions by the chapter's Russian theorems

Every Russian definition command registers its elaborated constant. A chapter runs
`#assert_definitions_load_bearing` after its mathematical claims and before any
identifications with an external library. A registered definition is covered when some
theorem is a *witness* for it:

* the theorem was declared by an included Russian document and its statement, after the
  colon, is a Russian statement term (`Document.lean` records these);
* the definition occurs in the theorem's statement. Proof bodies are not consulted, and
  neither are the bodies of other definitions;
* the statement is universal and is not closed by unfolding definitions: an equation or
  equivalence whose sides are definitionally equal, a conjunction of such, or a conclusion
  that is definitionally a hypothesis, is no witness. A `rfl` lemma therefore never counts.

A definition without such a witness fails the command unless it is exempted by name, with a
Lean-authored theorem that meets the last two conditions and a stated reason. The command
reports every exemption, so a chapter whose coverage is partly editorial says so in its build
output. An exemption for a definition that has a Russian witness is an error.

This is structural evidence about statements. Whether a statement depends on what a
definition says is the business of `#tooth`.
-/

namespace Ochevidnost.Fidelity
open Lean Elab Command

structure State where
  /-- Russian definitions, in the order in which the chapter introduced them. -/
  definitions : Array Name := #[]
  /-- Theorems declared by an included document with a Russian statement term. -/
  russianTheorems : NameSet := {}
  deriving Inhabited

/-- This registry lives through sections and namespaces and starts empty in each module. -/
private initialize registry : EnvExtension State ← registerEnvExtension (pure {})

def localDefinitions (env : Environment) : Array Name := (registry.getState env).definitions

def russianTheorems (env : Environment) : NameSet := (registry.getState env).russianTheorems

/-- Called by the definition elaborator with the kernel name of the declaration it created. -/
def registerDefinition (name : Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  unless (env.getModuleIdxFor? name).isNone && env.isSafeDefinition name do
    throwError "expected a safe definition in the current module, got {name}"
  modifyEnv fun env => registry.modifyState env fun s => { s with definitions := s.definitions.push name }

/-- Called by the document reader after a `theorem` command whose statement is a Russian term. -/
def registerRussianTheorem (name : Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  unless (env.getModuleIdxFor? name).isNone && (env.find? name).any (· matches .thmInfo _) do
    throwError "expected a theorem of the current module, got {name}"
  modifyEnv fun env => registry.modifyState env fun s =>
    { s with russianTheorems := s.russianTheorems.insert name }

/-- The goal follows from the hypotheses by unfolding definitions alone. -/
private partial def byUnfolding (hyps : Array Expr) (goal : Expr) : MetaM Bool := do
  let goal := goal.consumeMData
  if goal.isConstOf ``True then return true
  if ← hyps.anyM (Meta.isDefEq · goal) then return true
  if let some (_, lhs, rhs) := goal.eq? then return ← Meta.isDefEq lhs rhs
  if let some (lhs, rhs) := goal.iff? then return ← Meta.isDefEq lhs rhs
  if let some (lhs, rhs) := goal.and? then
    return (← byUnfolding hyps lhs) && (← byUnfolding hyps rhs)
  return false

/-- A universal claim binds data that its scope uses, and is not settled by unfolding
definitions: `True`, an equation or equivalence between definitionally equal sides, a
conjunction of these, and a conclusion that is definitionally one of the hypotheses are all
excluded. -/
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
    unless dataUsed do return false
    return !(← Meta.withNewMCtxDepth <| byUnfolding hyps goal)

structure Exemption where
  definition : Name
  /-- A Lean-authored theorem. -/
  editorialWitness : Name
  reason : String

private def names (ns : List Name) : MessageData :=
  MessageData.joinSep (ns.map MessageData.ofName) ", "

/-- `russian` lists the theorems that count as elaborated from Russian. The result is the
report of exemptions; a definition with neither a witness nor an exemption is an error. -/
def checkDefinitions (introduced : Array Name) (russian : NameSet)
    (exemptions : Array Exemption := #[]) : CommandElabM MessageData := do
  let env := (← getEnv).setExporting false
  let mut russianWitness : NameMap Name := {}
  let mut editorialWitnesses : NameMap NameSet := {}
  for (n, ci) in env.constants.map₂.toList do
    let .thmInfo thm := ci | continue
    if (privateToUserName n).isInternalDetail || (← liftCoreM <| Meta.isEqnThm n) then continue
    let stated := thm.type.getUsedConstantsAsSet
    unless introduced.any stated.contains do continue
    unless (← liftTermElabM <| isClaim thm.type) && !(← collectAxioms n).contains ``sorryAx do
      continue
    for d in introduced do
      if stated.contains d then
        if russian.contains n then russianWitness := russianWitness.insert d n
        else editorialWitnesses :=
          editorialWitnesses.insert d ((editorialWitnesses.getD d {}).insert n)
  for x in exemptions do
    unless introduced.contains x.definition do
      throwError "exemption for {x.definition}, which is not a Russian definition of this chapter"
    if let some witness := russianWitness.find? x.definition then
      throwError "stale exemption: {x.definition} is used by the statement of the Russian theorem {witness}"
    unless (editorialWitnesses.getD x.definition {}).contains x.editorialWitness do
      throwError "{x.editorialWitness} is not an editorial witness for {x.definition}: it must be a Lean-authored universal theorem, not closed by unfolding, whose statement uses the definition"
    if x.reason.trimAscii.toString.isEmpty then
      throwError "the exemption for {x.definition} states no reason"
  let missing := introduced.toList.filter fun d =>
    !russianWitness.contains d && !exemptions.any (·.definition == d)
  unless missing.isEmpty do
    let editorial := missing.filter editorialWitnesses.contains
    let note := if editorial.isEmpty then m!"" else
      m!"\nLean-authored theorems use {names editorial}; they count only under a named exemption"
    throwError "Russian definitions used by the statement of no Russian theorem (theorems closed by unfolding do not count): {names missing}{note}"
  let covered := introduced.size - exemptions.size
  let mut report := m!"{covered} of {introduced.size} Russian definitions are used by the statement of a Russian theorem that is not closed by unfolding."
  for x in exemptions do
    report := report ++ m!"\nNo Russian theorem uses {x.definition}. Editorial witness (Lean-authored): {x.editorialWitness}. Reason: {x.reason}"
  return report

syntax exemption := "exempting " ident " editorial_witness " ident str

elab "#assert_definitions_load_bearing" exemptions:(ppLine exemption)* : command => do
  let exemptions ← exemptions.mapM fun x => do
    match x with
    | `(exemption| exempting $d editorial_witness $w $reason) =>
      return { definition := ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d,
               editorialWitness := ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo w,
               reason := reason.getString : Exemption }
    | _ => throwUnsupportedSyntax
  let env ← getEnv
  logInfo (← checkDefinitions (localDefinitions env) (russianTheorems env) exemptions)

end Ochevidnost.Fidelity

namespace Ochevidnost.Fidelity.Checks
open Ochevidnost.Fidelity Lean

def successor (n : Nat) := n + 1
def viaSuccessor := successor

theorem closedExample : successor 2 = 3 := rfl
theorem reflexive (n : Nat) : successor n = successor n := rfl
theorem givenAgain (n : Nat) : successor n = 3 → successor n = 3 := id
/-- An unfolding lemma: its sides are definitionally equal. -/
theorem successor_spec (n : Nat) : successor n = n + 1 := rfl
theorem unfoldedTwice (n : Nat) : successor n = n + 1 ∧ (successor n = 3 ↔ n + 1 = 3) :=
  ⟨rfl, Iff.rfl⟩
/-- The statement uses `viaSuccessor`; only its body reaches `successor`. -/
theorem throughBody (n : Nat) : n < viaSuccessor n := Nat.lt_succ_self n
/-- The statement does not mention `successor`; only the proof does. -/
theorem throughProof (n : Nat) : n < n + 1 := (successor_spec n) ▸ Nat.lt_succ_self n

private def all : NameSet :=
  .ofList [``closedExample, ``reflexive, ``givenAgain, ``successor_spec, ``unfoldedTwice,
    ``throughBody, ``throughProof]

/-- error: Russian definitions used by the statement of no Russian theorem (theorems closed by unfolding do not count): Ochevidnost.Fidelity.Checks.successor -/
#guard_msgs in
run_cmd discard <| checkDefinitions #[``successor] all

theorem successor_lt (n : Nat) : n < successor n := Nat.lt_succ_self n

-- A Lean-authored theorem is no witness, and the error says that one exists.
/--
error: Russian definitions used by the statement of no Russian theorem (theorems closed by unfolding do not count): Ochevidnost.Fidelity.Checks.successor
Lean-authored theorems use Ochevidnost.Fidelity.Checks.successor; they count only under a named exemption
-/
#guard_msgs in
run_cmd discard <| checkDefinitions #[``successor] all

/-- info: 0 of 1 Russian definitions are used by the statement of a Russian theorem that is not closed by unfolding.
No Russian theorem uses Ochevidnost.Fidelity.Checks.successor. Editorial witness (Lean-authored): Ochevidnost.Fidelity.Checks.successor_lt. Reason: self-test -/
#guard_msgs in
run_cmd do
  logInfo (← checkDefinitions #[``successor] all #[⟨``successor, ``successor_lt, "self-test"⟩])

/-- error: Ochevidnost.Fidelity.Checks.successor_spec is not an editorial witness for Ochevidnost.Fidelity.Checks.successor: it must be a Lean-authored universal theorem, not closed by unfolding, whose statement uses the definition -/
#guard_msgs in
run_cmd discard <| checkDefinitions #[``successor] all #[⟨``successor, ``successor_spec, "self-test"⟩]

/-- info: 1 of 1 Russian definitions are used by the statement of a Russian theorem that is not closed by unfolding. -/
#guard_msgs in
run_cmd do logInfo (← checkDefinitions #[``successor] (all.insert ``successor_lt))

/-- error: stale exemption: Ochevidnost.Fidelity.Checks.successor is used by the statement of the Russian theorem Ochevidnost.Fidelity.Checks.successor_lt -/
#guard_msgs in
run_cmd discard <|
  checkDefinitions #[``successor] (all.insert ``successor_lt) #[⟨``successor, ``throughBody, "self-test"⟩]

end Ochevidnost.Fidelity.Checks
