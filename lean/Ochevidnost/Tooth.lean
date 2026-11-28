/- SPDX-License-Identifier: AGPL-3.0-only -/
module
public import Lean

/-!
# Mutation testing for stored Lean proofs

Ported from obend’s `Obend.Tactic.Tooth` and `Obend.AssertAxioms.closedStatement`.

`#tooth T by mutation f := value refuted by tactics` credits a tooth when two kernel checks
both succeed.

1. The *stored* proof of `T` (not a newly elaborated script) is replayed with `f` replaced by
   `value`, and the kernel rejects it somewhere in T's dependency closure.
2. The *mutated statement* is false. It is the statement of `T`, universally closed and with the
   universe parameters `T` has, in which `f` is replaced by `value` and every definition between
   the statement and `f` is unfolded. `tactics` must prove its negation, using no axiom besides
   `propext`, `Classical.choice` and `Quot.sound`.

A broken proof alone credits nothing: a proof can break at an equation lemma while the mutated
statement stays true. There is no form of the command without the refutation. If the statement of
`T` does not reach `f` through types and definition bodies, the mutated statement is `T` itself and
the command fails.

Only safe definitions can be mutated. Affected definitions, opaque constants and
theorems are cloned under fresh names; affected inductives/constructors/recursors
are refused. Hidden module bodies are refused: use `import all` for the relevant
imports (or put the command beside the theorem). No declaration is overwritten,
no axiom is introduced, and no scratch declaration survives the command.

A target whose statement is closed (`closedStatement`) is reported: a fixture
loses its proof under any mutation of its data, so such a tooth proves nothing about the definition.
-/

public section
namespace Ochevidnost.Tooth
open Lean Elab Command

/-- A statement is *closed* when it quantifies over nothing: after looking through `let`s, every
binder is a proposition (a hypothesis) or an instance. `decide +kernel` on a concrete fixture, a
`rfl` between two literals, a conjunction of such: closed. One `∀ x : Nat` or one `(m : String)`:
not closed. Closed statements are tests; the census reports them so they can become `example`s. -/
meta partial def closedStatement (e : Expr) : MetaM Bool := do
  match e with
  | .mdata _ b => closedStatement b
  | .letE n t v b _ => Meta.withLetDecl n t v fun x => closedStatement (b.instantiate1 x)
  | .forallE n d b bi =>
    if bi == .instImplicit then
      Meta.withLocalDecl n bi d fun x => closedStatement (b.instantiate1 x)
    else if ← Meta.isProp d then
      Meta.withLocalDecl n bi d fun x => closedStatement (b.instantiate1 x)
    else
      return false
  | _ => return true


/-- Includes proof bodies, opaque bodies, and inductive declaration groups. -/
private meta def deps (info : ConstantInfo) (mutation : Name) : CoreM NameSet := do
  let mut ds := info.type.getUsedConstantsAsSet
  -- The old implementation of the mutated definition is not needed by the
  -- experiment. Replacement dependencies are added separately below.
  if info.name != mutation then
    if let some value := info.value? (allowOpaque := true) then
      ds := ds ++ value.getUsedConstantsAsSet
  match info with
  | .inductInfo v => ds := ds ++ .ofList (v.all ++ v.ctors)
  | .ctorInfo v => ds := ds.insert v.induct
  | .recInfo v => ds := ds ++ .ofList v.all
  | _ => pure ()
  return ds

/-- `n` was declared in a module strictly before the mutation's. Imported module order is
topological, so such a declaration cannot depend on a definition introduced later: it is never
affected by the mutation, and its body is never replayed. -/
private meta def earlier (env : Environment) (n mutation : Name) : Bool :=
  match env.getModuleIdxFor? n, env.getModuleIdxFor? mutation with
  | some ni, some mi => ni.toNat < mi.toNat
  | some _, none => true
  | _, _ => false

private meta def getInfo (env : Environment) (n : Name) (mutation : Option Name := none) : CoreM ConstantInfo := do
  let some info := env.find? n
    | throwError "#tooth: missing dependency {n}; use `import all` to make its body available"
  if n == ``sorryAx then
    throwError "#tooth: sorryAx is not supported"
  if let .axiomInfo _ := info then
    if getOriginalConstKind? env n != some .axiom then
      -- Imported module order is topological. A declaration from a strictly
      -- earlier module cannot depend on a definition introduced later. Its
      -- hidden body can therefore be reused without trusting a mutated proof.
      unless mutation.any (earlier env n ·) do
        throwError "#tooth: hidden body for {n}; use `import all` for its module"
  return info

private meta def graph (env : Environment) (target mutation : Name) (value : Expr) :
    CoreM (NameMap NameSet) := do
  let replacementDeps := value.getUsedConstantsAsSet
  let mut todo := [target, mutation] ++ replacementDeps.toList
  let mut result : NameMap NameSet := {}
  while !todo.isEmpty do
    let n :: rest := todo | unreachable!
    todo := rest
    if result.contains n then continue
    -- An earlier module's declaration is a leaf here: it cannot reach the mutation, so neither
    -- `affected` nor the replay order can include it, and its closure need not be walked.
    if earlier env n mutation then
      result := result.insert n {}
      continue
    let info ← getInfo env n (some mutation)
    let mut ds ← deps info mutation
    if n == mutation then ds := ds ++ replacementDeps
    result := result.insert n ds
    todo := ds.toList ++ todo
  return result

/-- Reverse reachability includes dependencies through *proofs*, even when their
statements do not mention the mutation. Unaffected declarations can be reused. -/
private meta def affected (g : NameMap NameSet) (mutation : Name) : NameSet := Id.run do
  let mut parents : NameMap NameSet := {}
  for (n, ds) in g do
    for d in ds do
      parents := parents.insert d ((parents.getD d {}).insert n)
  let mut seen : NameSet := {}
  let mut todo := [mutation]
  while !todo.isEmpty do
    let n :: rest := todo | unreachable!
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    todo := (parents.getD n {}).toList ++ todo
  return seen

private meta partial def orderVisit (g : NameMap NameSet) (changed : NameSet)
    (n : Name) (visiting done_ : NameSet) (out : Array Name) :
    CoreM (NameSet × Array Name) := do
  if done_.contains n then return (done_, out)
  if visiting.contains n then
    throwError "#tooth: unsupported cyclic replacement/dependency at {n}"
  let mut done_ := done_
  let mut out := out
  for d in g.getD n {} do
    if changed.contains d then
      (done_, out) ← orderVisit g changed d (visiting.insert n) done_ out
  return (done_.insert n, out.push n)

private meta def rewrite (names : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => names.find? n |>.map (fun n => .const n us)
    | .proj n i e => names.find? n |>.map (fun n => .proj n i (rewriteBody e))
    | _ => none
where
  -- Affected structures are rejected before replay, so the projection case is
  -- defensive; ordinary projection operands still need the constant rewrite.
  rewriteBody e := e.replace fun
    | .const n us => names.find? n |>.map (fun n => .const n us)
    | _ => none

private meta def clone (info : ConstantInfo) (names : NameMap Name)
    (mutation : Name) (replacement : Option Expr) : CoreM Declaration := do
  let n := names.getD info.name info.name
  let ty := rewrite names info.type
  match info with
  | .defnInfo v =>
    unless v.safety == .safe do
      throwError "#tooth: unsupported unsafe/partial definition {info.name}"
    let value := if info.name == mutation then replacement.getD v.value else v.value
    return .defnDecl { v with name := n, type := ty, value := rewrite names value, all := [n] }
  | .thmInfo v =>
    return .thmDecl { v with name := n, type := ty, value := rewrite names v.value, all := [n] }
  | .opaqueInfo v =>
    if v.isUnsafe then throwError "#tooth: unsupported unsafe opaque constant {info.name}"
    return .opaqueDecl { v with name := n, type := ty, value := rewrite names v.value, all := [n] }
  | _ => throwError "#tooth: unsupported affected declaration {info.name} (expected def/theorem/opaque)"

private meta def declType : Declaration → Expr
  | .defnDecl v => v.type
  | .thmDecl v => v.type
  | .opaqueDecl v => v.type
  | _ => mkSort .zero

/-- Resource failures and scratch plumbing failures are never proof rejection. -/
private meta def proofRejection : Kernel.Exception → Bool
  | .declTypeMismatch .. | .funExpected .. | .typeExpected ..
  | .letTypeMismatch .. | .exprTypeMismatch .. | .appTypeMismatch ..
  | .invalidProj .. => true
  | _ => false

private meta def inScratch (env : Environment) (opts : Options) (m : MessageData) : MessageData :=
  .withContext { env, opts, mctx := {}, lctx := {} } m

/-- Explicitly bypasses the `debug.skipKernelTC` option and asynchronous checking. -/
private meta def addChecked (env : Environment) (decl : Declaration) :
    CoreM (Except Kernel.Exception Environment) := do
  let opts ← getOptions
  return env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none
    (doCheck := true)

private meta def experiment (env : Environment) (target mutation : Name)
    (replacement : Expr) : CoreM MessageData := do
  let opts ← getOptions
  let g ← graph env target mutation replacement
  let changed := affected g mutation
  unless changed.contains target do
    throwError "#tooth: stored proof of {target} still succeeds (no dependency on {mutation})"
  -- Reject the entire unsupported frontier before any proof failure can be
  -- credited; an early lemma failure must not mask a later unsupported replay.
  let scratchPrefix ← mkFreshUserName `_tooth
  let mut names : NameMap Name := {}
  for n in changed do
    names := names.insert n (scratchPrefix ++ n)
  for n in changed do
    discard <| clone (← getInfo env n) names mutation none
  let (_, order) ← orderVisit g changed target {} {} #[]
  -- Detect a replacement that reaches the mutation, even if that dependency is
  -- not part of the original target proof (it is now part of the graph).
  unless order.contains mutation do throwError "#tooth: mutation is outside the proof closure"
  -- Control replay: a renamed ORIGINAL closure must check. Failures here are
  -- reconstruction problems, never evidence that the mutation has a tooth.
  let mut control := env.unlockAsync
  for n in order do
    let decl ← clone (← getInfo env n) names mutation none
    match ← addChecked control decl with
    | .ok next => control := next
    | .error ex =>
      throwError inScratch control opts m!"#tooth: original closure replay failed at {n}; unsupported experiment\n{ex.toMessageData opts}"
  let mut scratch := env.unlockAsync
  for n in order do
    let decl ← clone (← getInfo env n) names mutation (some replacement)
    let ty := declType decl
    -- A broken declaration TYPE is an invalid experiment, not a broken proof.
    match Kernel.check scratch {} ty with
    | .error ex =>
      throwError inScratch scratch opts m!"#tooth: mutated type is ill-formed at {n}\n{ty}\n{ex.toMessageData opts}"
    | .ok sort =>
      if let .thmDecl _ := decl then
        unless sort == mkSort .zero do
          throwError "#tooth: mutated theorem type is not a proposition at {n}"
    match ← addChecked scratch decl with
    | .ok next => scratch := next
    | .error ex =>
      if (decl matches .thmDecl _) && proofRejection ex then
        return inScratch scratch opts m!"#tooth {target}: mutation of {mutation} rejected stored proof at {n}\nfailing goal/type:\n{ty}\nkernel reason:\n{ex.toMessageData opts}"
      throwError inScratch scratch opts m!"#tooth: mutation/reconstruction invalid at {n}; no tooth credited\n{ty}\n{ex.toMessageData opts}"
  throwError "#tooth: stored proof of {target} still succeeds under mutation of {mutation}"

/-- Affected constants that the statement of `target` reaches through types and definition
bodies, never through a proof. Each one must be a definition, since the mutated statement is
formed by unfolding them. -/
private meta def statementClosure (env : Environment) (target mutation : Name)
    (changed : NameSet) : CoreM NameSet := do
  let mut seen : NameSet := {}
  let mut todo := (← getInfo env target (some mutation)).type.getUsedConstantsAsSet.toList
  while !todo.isEmpty do
    let n :: rest := todo | unreachable!
    todo := rest
    if seen.contains n || !changed.contains n then continue
    seen := seen.insert n
    let info ← getInfo env n (some mutation)
    let .defnInfo v := info
      | throwError "#tooth: the statement of {target} depends on {n}, which the mutation affects and which is not a definition; the mutated statement cannot be formed without replaying a proof"
    todo := info.type.getUsedConstantsAsSet.toList ++ todo
    if n != mutation then todo := v.value.getUsedConstantsAsSet.toList ++ todo
  return seen

/-- Unfold the definitions of `closure` inside `e`, with the mutation unfolding to its replacement. -/
private meta partial def unfoldClosure (env : Environment) (closure : NameSet) (mutation : Name)
    (replacement : Expr) (e : Expr) : StateT (NameMap Expr) CoreM Expr := do
  for n in e.getUsedConstantsAsSet do
    if closure.contains n && !(← get).contains n then
      let .defnInfo v ← getInfo env n (some mutation) | unreachable!
      let value := if n == mutation then replacement else v.value
      let value ← unfoldClosure env closure mutation replacement value
      modify (·.insert n value)
  let body ← get
  return e.replace fun
    | .const n us => do
      let value ← body.find? n
      let some info := env.find? n | none
      return value.instantiateLevelParams info.levelParams us
    | _ => none

/-- The statement of `target` under the mutation, as a proposition of the unmodified environment.
The kernel confirms, in a scratch environment holding the mutated clones, that it is the type the
cloned theorem would have. -/
private meta def mutatedStatement (env : Environment) (target mutation : Name)
    (replacement : Expr) : CoreM Expr := do
  let opts ← getOptions
  let g ← graph env target mutation replacement
  let changed := affected g mutation
  let closure ← statementClosure env target mutation changed
  unless closure.contains mutation do
    throwError "#tooth: the statement of {target} does not depend on {mutation}; the mutated statement is the theorem itself, which is true. No tooth credited"
  let targetType := (← getInfo env target (some mutation)).type
  let statement ← Core.betaReduce
    (← (unfoldClosure env closure mutation replacement targetType).run' {})
  let scratchPrefix ← mkFreshUserName `_toothStatement
  let mut names : NameMap Name := {}
  for n in closure do
    names := names.insert n (scratchPrefix ++ n)
  let mut done_ : NameSet := {}
  let mut order : Array Name := #[]
  for n in closure do
    (done_, order) ← orderVisit g closure n {} done_ order
  let mut scratch := env.unlockAsync
  for n in order do
    let decl ← clone (← getInfo env n (some mutation)) names mutation (some replacement)
    match ← addChecked scratch decl with
    | .ok next => scratch := next
    | .error ex =>
      throwError inScratch scratch opts m!"#tooth: mutated definition {n} is invalid; no tooth credited\n{ex.toMessageData opts}"
  match Kernel.isDefEq scratch {} (rewrite names targetType) statement with
  | .ok true => return statement
  | .ok false =>
    throwError inScratch scratch opts m!"#tooth: internal error, the unfolded mutated statement differs from the cloned one\n{statement}"
  | .error ex =>
    throwError inScratch scratch opts m!"#tooth: mutated statement could not be compared\n{ex.toMessageData opts}"

private meta def permittedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#tooth " target:ident " by " "mutation " mutation:ident " := " replacement:term
    " refuted " "by " refutation:Lean.Parser.Tactic.tacticSeq : command =>
  withoutModifyingEnv do
    let target ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
    let mutation ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo mutation
    let env := (← getEnv).setExporting false
    let .thmInfo targetInfo ← liftCoreM <| getInfo env target
      | throwError "#tooth: target must be a theorem with an available stored proof"
    -- A closed statement (a fixture: `decide +kernel` on concrete data) always loses its proof under
    -- a mutation that changes the data; the tooth then proves only that the fixture is sensitive.
    if ← liftTermElabM (closedStatement targetInfo.type) then
      logWarning m!"#tooth: {target} is a closed statement (a fixture); aim the tooth at the universal theorem the fixture instantiates"
    let .defnInfo defn ← liftCoreM <| getInfo env mutation
      | throwError "#tooth: mutation must name a definition with an available body"
    unless defn.safety == .safe do
      throwError "#tooth: mutation must name a safe definition"
    if (← collectAxioms target).contains ``sorryAx then
      throwError "#tooth: the stored theorem depends on sorryAx"
    let value ← runTermElabM fun _ => Term.withLevelNames defn.levelParams <| Term.withoutErrToSorry do
      let value ← Term.elabTermEnsuringType replacement defn.type
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars value
      if value.hasMVar || value.hasFVar || value.hasLooseBVars then
        throwError "#tooth: replacement must be a closed term (abstract all definition arguments)"
      return value
    -- Elaboration may create auxiliary declarations. They live in this command's
    -- saved environment, and are discarded along with the scratch experiment.
    let env := (← getEnv).setExporting false
    let validationName ← liftCoreM <| mkFreshUserName `_toothReplacement
    let validation := Declaration.defnDecl { defn with name := validationName, value, all := [validationName] }
    match ← liftCoreM <| addChecked env.unlockAsync validation with
    | .ok _ => pure ()
    | .error ex => throwError "#tooth: replacement is not kernel-valid at the original type\n{ex.toMessageData (← getOptions)}"
    for dependency in value.getUsedConstantsAsSet do
      if (← collectAxioms dependency).contains ``sorryAx then
        throwError "#tooth: the replacement depends on sorryAx"
    let rejection ← liftCoreM <| experiment env target mutation value
    -- The stored proof is rejected. The tooth is credited only if the mutated statement is false.
    let statement ← liftCoreM <| mutatedStatement env target mutation value
    let goal := mkApp (mkConst ``Not) statement
    let uncredited (reason : MessageData) : MessageData :=
      m!"#tooth {target}: the stored proof is rejected under mutation of {mutation}, but the mutated statement is not refuted; no tooth credited\nmutated statement:\n{statement}\n{reason}"
    let proof ←
      try
        runTermElabM fun _ => Term.withLevelNames targetInfo.levelParams <| Term.withoutErrToSorry do
          let proof ← Term.elabTermEnsuringType (← `(by $refutation)) goal
          Term.synthesizeSyntheticMVarsNoPostponing
          let proof ← instantiateMVars proof
          if proof.hasMVar || proof.hasFVar || proof.hasLooseBVars then
            throwError "the refutation is not a closed proof"
          return proof
      catch ex => throwError uncredited ex.toMessageData
    let env := (← getEnv).setExporting false
    let refutationName ← liftCoreM <| mkFreshUserName `_toothRefutation
    let refutationDecl := Declaration.thmDecl {
      name := refutationName, levelParams := targetInfo.levelParams, type := goal, value := proof,
      all := [refutationName] }
    match ← liftCoreM <| addChecked env.unlockAsync refutationDecl with
    | .ok _ => pure ()
    | .error ex => throwError uncredited m!"kernel:\n{ex.toMessageData (← getOptions)}"
    for dependency in proof.getUsedConstantsAsSet do
      for ax in ← collectAxioms dependency do
        unless permittedAxioms.contains ax do
          throwError uncredited m!"the refutation depends on the axiom {ax}"
    logInfo m!"{rejection}\nmutated statement, refuted:\n{statement}"

end Ochevidnost.Tooth

namespace Ochevidnost.Tooth.Checks

@[expose] def step (n : Nat) := n + 1
theorem step_spec (n : Nat) : step n = Nat.succ n := rfl
theorem transitive (n : Nat) : step n = Nat.succ n := step_spec n

/-- info: #tooth Ochevidnost.Tooth.Checks.transitive: mutation of Ochevidnost.Tooth.Checks.step rejected stored proof at Ochevidnost.Tooth.Checks.step_spec -/
#guard_msgs (substring := true) in
#tooth transitive by mutation step := fun n => n
  refuted by exact fun h => Nat.succ_ne_self 0 (h 0).symm

theorem independent (n : Nat) : n + 0 = n := Nat.add_zero n

/-- error: #tooth: stored proof of Ochevidnost.Tooth.Checks.independent still succeeds (no dependency on Ochevidnost.Tooth.Checks.step) -/
#guard_msgs in
#tooth independent by mutation step := fun n => n
  refuted by exact fun h => Nat.succ_ne_self 0 (h 0).symm

/-- error: #tooth: stored proof of Ochevidnost.Tooth.Checks.transitive still succeeds under mutation of Ochevidnost.Tooth.Checks.step -/
#guard_msgs in
#tooth transitive by mutation step := Nat.succ
  refuted by exact fun h => Nat.succ_ne_self 0 (h 0).symm

/-! The gate's own tooth. `0 + n` and `n` are not definitionally equal for a variable `n`, so the
stored `rfl` proof of `pad_spec` is rejected; the mutated statement `∀ n, 0 + n = n` is true, so no
refutation exists and none is accepted. -/

@[expose] def pad (n : Nat) := n + 0
theorem pad_spec (n : Nat) : pad n = n := rfl

/-- error: #tooth Ochevidnost.Tooth.Checks.pad_spec: the stored proof is rejected under mutation of Ochevidnost.Tooth.Checks.pad, but the mutated statement is not refuted; no tooth credited
mutated statement:
∀ (n : Nat), 0 + n = n -/
#guard_msgs (substring := true) in
#tooth pad_spec by mutation pad := fun n => 0 + n
  refuted by exact fun h => Nat.succ_ne_self 0 (h 0).symm

/-- A proof can depend on a definition its statement never mentions. The mutated statement is then
the theorem itself. -/
theorem viaProof (n : Nat) : n + 1 = Nat.succ n := step_spec n

/-- error: #tooth: the statement of Ochevidnost.Tooth.Checks.viaProof does not depend on Ochevidnost.Tooth.Checks.step; the mutated statement is the theorem itself, which is true. No tooth credited -/
#guard_msgs in
#tooth viaProof by mutation step := fun n => n
  refuted by exact fun h => Nat.succ_ne_self 0 (h 0).symm

-- An admitted refutation is not a refutation.
/-- error: #tooth Ochevidnost.Tooth.Checks.pad_spec: the stored proof is rejected under mutation of Ochevidnost.Tooth.Checks.pad, but the mutated statement is not refuted; no tooth credited
mutated statement:
∀ (n : Nat), 0 + n = n
the refutation depends on the axiom sorryAx -/
#guard_msgs in
#tooth pad_spec by mutation pad := fun n => 0 + n
  refuted by exact sorry

end Ochevidnost.Tooth.Checks

end
