import Mathlib

/-!
# Движок очевидности, вторая редакция

The first engine (`Ochevidnost.Engine`, frozen) accepted one of the steps of
pp. 59–61 unaided: its scalar rules had been written with pp. 55–56 in view.
This engine keeps the depth structure and replaces what was shaped to a page.

* **Depth 0** is logic at reducible transparency: its rules open no definition.
  (The rules of depths 2 and 3 are ordinary tactics and may still unfold a
  definition by definitional equality; only depths 0 and 1 are bounded.)
* **Depth 1** is controlled unfolding in the manner of SAD: document
  definitions are opened one layer at a time, at most `maxLayers` layers, and
  logic is retried after each layer. A hypothesis that bundles axioms
  («пусть R — метрическое пространство») exposes them.
* **Depth 2** adds universal facts instantiated by matching against the terms
  of the goal, finite-sum structure, and bounded first-order search.
* **Depth 3** adds ordered-field arithmetic through general procedures only:
  the simplifier, positivity, monotonicity (`gcongr`), linear and nonlinear
  arithmetic, field normalisation, transitivity through a stated relation.
* **Depth 4** adds premise selection over the document context: the earlier
  statements of the text, ranked by the Meng–Paulson relevance mark and broken
  by recency, enter as hypotheses and the lower depths are retried.

No rule mentions a square root, a p-th power or any other shape of a tested
page. Background theorems are never selected: they enter only by citation.
-/

open Lean Meta Elab Tactic

namespace Ochevidnost.Engine2

/-! ## The document context -/

/-- Statements of the text, in the order in which the text makes them. -/
initialize textFactExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

/-- `text_fact a b c` records that the theorems `a`, `b`, `c` are statements of
the text. Later statements may be found evident from them. -/
elab "text_fact " ids:ident+ : command => do
  for id in ids do
    let n ← Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    modifyEnv (textFactExt.addEntry · n)

private def inDocument (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => true
  | some i => (`Ochevidnost).isPrefixOf env.header.moduleNames[i]!

private def statementSymbols (env : Environment) (e : Expr) : NameSet :=
  e.getUsedConstantsAsSet.foldl (init := {}) fun acc n =>
    if Meta.isInstanceCore env n then acc else acc.insert n

/-- Relevance of each recorded statement to the goal and its hypotheses
(Meng and Paulson, 2009): a shared symbol that occurs in `f` recorded statements
weighs `1 + 2 / ln (f + 1)`, an unshared symbol costs one, and the mark is
shared / (shared + unshared). Ties go to the more recent statement. -/
def selectPremises (goal : MVarId) (count : Nat) : MetaM (Array Name) := goal.withContext do
  let env ← getEnv
  let mut pool : Array (Name × NameSet) := #[]
  let mut frequency : NameMap Nat := {}
  for n in textFactExt.getState env do
    let some info := env.find? n | continue
    let symbols := statementSymbols env info.type
    pool := pool.push (n, symbols)
    for s in symbols do frequency := frequency.insert s (frequency.getD s 0 + 1)
  let mut relevant := statementSymbols env (← instantiateMVars (← goal.getType))
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      relevant := (statementSymbols env (← instantiateMVars decl.type)).foldl (init := relevant)
        fun acc n => acc.insert n
  let mut marked : Array (Float × Nat × Name) := #[]
  for h : i in [:pool.size] do
    let (n, symbols) := pool[i]
    let mut shared : Float := 0
    let mut unshared : Float := 0
    for s in symbols do
      if relevant.contains s then
        shared := shared + 1 + 2 / Float.log (Float.ofNat (frequency.getD s 0) + 1)
      else unshared := unshared + 1
    if shared > 0 then marked := marked.push (shared / (shared + unshared), i, n)
  let ranked := marked.qsort fun (m₁, i₁, _) (m₂, i₂, _) => m₁ > m₂ || (m₁ == m₂ && i₁ > i₂)
  return (ranked.extract 0 count).map (·.2.2)

/-! ## Controlled unfolding -/

/-- Open one layer of document definitions. Traversal stops at a replacement:
a definition exposed by another definition is a further layer. -/
private def unfoldLayer (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Core.transform (← instantiateMVars e) fun sub => do
    let some n := sub.getAppFn.constName? | return .continue
    unless inDocument env n do return .continue
    let some (.defnInfo _) := env.find? n | return .continue
    if let some value ← delta? sub then return .done value.headBeta
    return .continue

/-- One round of unfolding on the goal and its hypotheses. Reports whether
anything was opened. -/
private def unfoldRound : TacticM Bool := do
  let before ← getMainGoal
  let changed ← IO.mkRef false
  liftMetaTactic1 fun g => g.withContext do
    let mut goal := g
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        let old ← instantiateMVars decl.type
        let ty ← unfoldLayer old
        unless ty == old do
          changed.set true
          goal ← goal.replaceLocalDeclDefEq decl.fvarId ty
    goal.withContext do
      let old ← instantiateMVars (← goal.getType)
      let ty ← unfoldLayer old
      unless ty == old do changed.set true
      goal.replaceTargetDefEq ty
  let _ := before
  if ← changed.get then
    evalTactic (← `(tactic| try dsimp (config := {zetaDelta := true}) only at *))
    evalTactic (← `(tactic| all_goals try split_ifs at *))
  changed.get

/-- A hypothesis whose type is a structure bundling propositions exposes those
propositions: to assume a metric space is to assume its axioms. -/
private def exposeStructures : TacticM Unit := withMainContext do
  let env ← getEnv
  let mut goal ← getMainGoal
  let mut added := 0
  for decl in ← getLCtx do
    if decl.isImplementationDetail || added ≥ 16 then continue
    let ty ← whnfR (← instantiateMVars decl.type)
    let .const structName _ := ty.getAppFn | continue
    unless isStructure env structName do continue
    if isClass env structName || (← isProp ty) then continue
    for field in getStructureFields env structName do
      let some proj ← observing? (mkProjection decl.toExpr field) | continue
      let projType ← instantiateMVars (← inferType proj)
      if ← isProp projType then
        goal := (← goal.note (← mkFreshUserName field) proj projType).2
        added := added + 1
  replaceMainGoal [goal]

/-! ## Instantiation by matching -/

private def closedSubterms (e : Expr) (keep : Expr → Bool) : MetaM (Array Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  e.forEach' fun s => do
    if !s.hasLooseBVars && s.isApp && keep s then
      found.modify fun acc => if acc.contains s then acc else acc.push s
    return true
  found.get

/-- Try to prove an antecedent of an instance from what is at hand. -/
private def discharge (prop : Expr) : TacticM (Option Expr) := do
  let saved ← saveState
  try
    let m ← mkFreshExprSyntheticOpaqueMVar prop
    let rest ← Tactic.run m.mvarId! do
      withoutRecover <| evalTactic (← `(tactic| first | assumption | positivity | linarith))
    if rest.isEmpty then return some (← instantiateMVars m)
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- Instances of the universally quantified hypotheses, found by matching the
closed subterms of their conclusions against the closed subterms of the goal
and of the remaining hypotheses. A function variable is solved by higher-order
pattern unification, so `∑ k, ?a k ^ 2` matched against `∑ k, (y k - x k) ^ 2`
performs the substitution «полагая y_k − x_k = a_k». -/
private def instantiateByMatching (perFact : Nat := 4) (fuel : Nat := 1500) :
    TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let mut facts : Array (Expr × Expr) := #[]
  let mut ground : Array Expr := #[← instantiateMVars (← goal.getType)]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    unless ← isProp ty do continue
    if ty.isForall then facts := facts.push (decl.toExpr, ty) else ground := ground.push ty
  if facts.isEmpty then return
  let mut targets : Array Expr := #[]
  for e in ground do
    for s in ← closedSubterms e fun _ => true do
      unless targets.contains s do targets := targets.push s
  targets := targets.extract 0 240
  let mut known : Array Expr := ground
  let mut instances : Array (Expr × Expr) := #[]
  for (proof, ty) in facts do
    let results ← IO.mkRef (#[] : Array (Expr × Expr))
    let budget ← IO.mkRef fuel
    let saved ← saveState
    let (ms, _, conclusion) ← forallMetaTelescopeReducing ty
    let mut dataVars : Array Expr := #[]
    let mut lastData := 0
    for h : i in [:ms.size] do
      unless ← isProp (← inferType ms[i]) do
        dataVars := dataVars.push ms[i]
        lastData := i + 1
    if dataVars.isEmpty then
      saved.restore
      continue
    let patterns := (← closedSubterms conclusion fun s =>
      s.hasExprMVar && !s.getAppFn.isMVar).qsort fun a b => a.sizeWithoutSharing > b.sizeWithoutSharing
    let emit : MetaM Unit := do
      let args ← (ms.extract 0 lastData).mapM instantiateMVars
      if args.any (·.hasExprMVar) then return
      let inst := mkAppN proof args
      let instType ← instantiateMVars (← inferType inst)
      if instType.hasExprMVar then return
      results.modify fun acc =>
        if acc.any (·.2 == instType) || acc.size ≥ perFact then acc else acc.push (inst, instType)
    let rec search (remaining : List Expr) : MetaM Unit := do
      if (← results.get).size ≥ perFact then return
      if ← dataVars.allM fun v => return !(← instantiateMVars v).hasExprMVar then
        emit
        return
      match remaining with
      | [] => return
      | pattern :: rest =>
        let pattern ← instantiateMVars pattern
        unless pattern.hasExprMVar do
          search rest
          return
        let mut matched := false
        for target in targets do
          if (← budget.get) == 0 then return
          budget.modify (· - 1)
          let state ← Meta.saveState
          if ← (withReducible (isDefEq pattern target)) <|> pure false then
            matched := true
            search rest
          state.restore
        unless matched do search rest
    search patterns.toList
    saved.restore
    for (inst, instType) in ← results.get do
      -- Detach the antecedents that are already at hand.
      let mut inst := inst
      let mut instType := instType
      repeat
        let .forallE _ dom body _ := instType | break
        if body.hasLooseBVars || !(← isProp dom) then break
        let some h ← discharge dom | break
        inst := mkApp inst h
        instType := body
      unless known.contains instType do
        known := known.push instType
        instances := instances.push (inst, instType)
  let mut g ← getMainGoal
  for (inst, instType) in instances do
    g := (← g.note (← mkFreshUserName `inst) inst instType).2
  replaceMainGoal [g]

/-- A numeral bound gives a sign: from `1 < p` or `1 ≤ p`, `0 < p`. -/
private def signFacts : TacticM Unit := withMainContext do
  let mut g ← getMainGoal
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    unless ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``LE.le 4 do continue
    let lower := ty.appFn!.appArg!
    let some k := lower.nat? <|> lower.numeral? | continue
    if k == 0 then continue
    let h ← Term.exprToSyntax decl.toExpr
    let x ← Term.exprToSyntax ty.appArg!
    let stated ← observing? do
      let fact ← Term.elabTerm (← `((by linarith [$h] : 0 < $x))) none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars fact
    if let some fact := stated then
      g := (← g.note (← mkFreshUserName `sign) fact).2
      setGoals [g]
  replaceMainGoal [g]

/-! ## Checking and budgets -/

/-- A proof may not cite a document theorem that was not offered to it. Simp and
other tactics package proofs as auxiliary declarations; follow those. -/
private partial def citesAmbientProof (before after : Environment) (allowed : NameSet)
    (e : Expr) : MetaM Bool := do
  for n in e.getUsedConstants do
    if allowed.contains n then continue
    unless inDocument after n do continue
    let some info := after.find? n | continue
    if before.contains n then
      if info.isTheorem then return true
      if (info matches .defnInfo _ | .opaqueInfo _ | .axiomInfo _) && (← isProp info.type) then
        return true
    else if let some value := info.value? (allowOpaque := true) then
      if ← citesAmbientProof before after allowed value then return true
  return false

private def attempt (before : Environment) (allowed : NameSet) (goal : MVarId) (budget : Nat)
    (k : TacticM Unit) : TacticM Bool := do
  let saved ← saveState
  let start ← IO.getNumHeartbeats
  let remaining ← if (← getMaxHeartbeats) == 0 then pure (budget * 1000)
    else pure (min (budget * 1000) (← getRemainingHeartbeats))
  tryCatchRuntimeEx (do
    let bounded (act : TacticM Unit) := controlAt CoreM fun run =>
      withReader (fun (ctx : Core.Context) =>
      {ctx with initHeartbeats := start, maxHeartbeats := max 1 remaining}) (run act)
    bounded do
      withoutRecover <| Term.withoutErrToSorry k
      unless (← getUnsolvedGoals).isEmpty do failure
      let proof ← instantiateMVars (mkMVar goal)
      if ← citesAmbientProof before (← getEnv) allowed proof then failure
    return true) fun _ => do
    saved.restore
    return false

private abbrev Solver := String × Nat × TacticM Unit

private def tac (label : String) (budget : Nat) (stx : TacticM (TSyntax `tactic)) : Solver :=
  (label, budget, do allGoals (evalTactic (← stx)))

/-! ## The rules -/

private def logical : Array Solver := #[
  tac "rfl" 600 `(tactic| with_reducible rfl),
  tac "assumption" 600 `(tactic| with_reducible assumption),
  tac "intro / constructor / tauto" 1800 `(tactic| with_reducible tauto),
  tac "congruence" 1000 `(tactic| with_reducible (congr 1 <;> first | assumption | rfl)),
  tac "extensionality" 1200 `(tactic| with_reducible (ext1 <;> first | assumption | rfl | tauto))]

private def opened : Array Solver := logical ++ #[
  tac "local simplification" 1800
    `(tactic| simp_all (config := {zetaDelta := true}) only <;> tauto)]

private def structural : Array Solver := #[
  tac "finite sums and suprema" 3000 `(tactic|
    first
    | solve_by_elim only [*, Finset.sum_congr, Finset.sum_nonneg, Finset.sum_le_sum,
        Finset.sum_comm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.sum_mul, Finset.le_sup', le_antisymm]
    | (simp_all (disch := first | positivity | (intros; positivity)) only
         [Finset.sum_add_distrib, Finset.sum_sub_distrib,
         Finset.mul_sum, Finset.sum_mul, Finset.sup'_le_iff,
         Finset.sum_eq_zero_iff_of_nonneg, funext_iff]; all_goals tauto)),
  tac "grind only" 3000 `(tactic|
    grind -ring -linarith -lia -order (gen := 3) (instances := 60) only),
  tac "aesop / local hypotheses" 2000 `(tactic|
    aesop (rule_sets := [-default])
      (config := {enableSimp := false, maxRuleApplications := 24, terminal := true}))]

/-- The order facts of the absolute value: the metric axioms of the line. -/
private def absoluteValue : TacticM (TSyntax `tactic) :=
  `(tactic| solve_by_elim only [abs_nonneg, le_abs_self, neg_abs_le, abs_add_le, abs_sub_le,
      abs_sub_comm, le_refl])

private def leaf : TacticM (TSyntax `tactic) := do
  `(tactic| first | assumption | positivity | linarith | $(← absoluteValue):tactic)

private def monotone : TacticM (TSyntax `tactic) := do
  `(tactic| first | $(← leaf):tactic | (gcongr <;> $(← leaf):tactic))

/-- Reach the goal through a relation that is already stated: from `A ≤ B` in
the context, `X ≤ B` follows once `X ≤ A` is evident by monotonicity. -/
private def chainThroughHypothesis : TacticM Unit := withMainContext do
  let close ← monotone
  for decl in (← getLCtx).decls.toArray.reverse.filterMap id do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    unless ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``Eq 3 do
      continue
    let h ← Term.exprToSyntax decl.toExpr
    let saved ← saveState
    try
      evalTactic (← `(tactic| first
        | (refine le_trans ?_ $h <;> $close:tactic)
        | (refine le_trans $h ?_ <;> $close:tactic)
        | (refine lt_of_le_of_lt ?_ $h <;> $close:tactic)
        | (refine lt_of_lt_of_le $h ?_ <;> $close:tactic)
        | (refine le_of_le_of_eq ?_ $h <;> $close:tactic)
        | (refine le_of_eq_of_le $h ?_ <;> $close:tactic)))
      if (← getUnsolvedGoals).isEmpty then return
    catch _ => pure ()
    saved.restore
  throwError "no stated relation leads to the goal"

private def scalar : Array Solver := #[
  tac "simp" 3000 `(tactic|
    simp (disch := first | positivity | (intros; positivity)) [abs_sub_comm, funext_iff]),
  tac "linearity of finite sums" 3000 `(tactic|
    (simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, mul_add, add_mul, mul_sub, sub_mul, pow_two] <;>
      first | ring | linarith)),
  tac "positivity" 2000 `(tactic| positivity),
  tac "norm_num" 2500 `(tactic| norm_num),
  tac "ring" 2200 `(tactic| ring_nf),
  tac "linarith" 3200 `(tactic| linarith),
  tac "absolute value order" 1200 absoluteValue,
  tac "simp with hypotheses" 4000 `(tactic|
    simp_all (disch := first | positivity | (intros; positivity)) [abs_sub_comm, funext_iff]),
  tac "piecewise arithmetic" 3500 `(tactic|
    subst_vars <;> first | contradiction | rfl | norm_num | linarith),
  tac "nlinarith" 4200 `(tactic| nlinarith),
  tac "field arithmetic" 4000 `(tactic|
    (field_simp at * <;> first | ring | linarith | nlinarith)),
  tac "monotonicity" 4000 (do `(tactic|
    first
    | (gcongr <;> $(← leaf):tactic)
    | (simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;> gcongr <;>
        $(← leaf):tactic))),
  ("transitivity through a stated relation", 6000, chainThroughHypothesis),
  tac "grind" 4000 `(tactic| grind)]

/-! ## Search -/

/-- Document definitions are opened at most this many layers deep. -/
def maxLayers : Nat := 3

/-- Statements selected from the document context at depth 4. -/
def premiseCount : Nat := 4

private def firstSolver (before : Environment) (allowed : NameSet) (g : MVarId)
    (solvers : Array Solver) : TacticM (Option String) := do
  for (label, budget, run) in solvers do
    if ← attempt before allowed g budget run then return some label
  return none

private def lowerDepths (before : Environment) (allowed : NameSet) (g : MVarId) (limit : Nat)
    (note : String) : TacticM (Option (Nat × String)) := do
  -- Depth 1: open definitions layer by layer, retrying logic after each layer.
  exposeStructures
  if let some label ← firstSolver before allowed g opened then
    return some (1, s!"{note}{label}")
  for layer in [1:maxLayers + 1] do
    unless ← unfoldRound do break
    if let some label ← firstSolver before allowed g opened then
      return some (1, s!"{note}layer {layer}, {label}")
  if limit == 1 then return none
  instantiateByMatching
  if let some label ← firstSolver before allowed g (opened ++ structural) then
    return some (2, s!"{note}{label}")
  if limit == 2 then return none
  signFacts
  if let some label ← firstSolver before allowed g scalar then return some (3, s!"{note}{label}")
  return none

private def runDepths (limit : Nat) : TacticM (Option (Nat × String)) := do
  let before ← getEnv
  let g ← getMainGoal
  if let some label ← firstSolver before {} g logical then return some (0, label)
  if limit == 0 then return none
  evalTactic (← `(tactic| intros))
  let prepared ← saveState
  if let some found ← lowerDepths before {} g (min limit 3) "" then return some found
  if limit < 4 then return none
  -- Depth 4: the earlier statements of the text that the goal most resembles.
  prepared.restore
  let premises ← selectPremises (← getMainGoal) premiseCount
  if premises.isEmpty then return none
  let mut goal ← getMainGoal
  let mut allowed : NameSet := {}
  for n in premises do
    let proof ← mkConstWithFreshMVarLevels n
    goal := (← goal.note (← mkFreshUserName `text) proof (← instantiateMVars (← inferType proof))).2
    allowed := allowed.insert n
  replaceMainGoal [goal]
  let names := ", ".intercalate (premises.toList.map (·.getString!))
  if let some (_, label) ← lowerDepths before allowed g 3 s!"from {names}: " then
    return some (4, label)
  return none

/-- Search the current goal up to `depth`. A success keeps its proof; an
exhausted search restores the tactic state. Citation errors propagate. -/
def search (depth : Nat) (citations : Array (TSyntax `term) := #[]) :
    TacticM (Option (Nat × String)) := do
  unless depth ≤ 4 do throwError "очевидно supports depths 0 through 4"
  let saved ← saveState
  try
    let result ← focus do
      for t in citations do
        withMainContext do
          let p ← instantiateMVars (← withoutRecover (elabTermForApply t (mayPostpone := false)))
          unless ← isProof p do throwErrorAt t "очевидно expects a proof as a citation"
          if p.hasExprMVar || p.hasSorry then throwErrorAt t "incomplete citation"
          let (_, goal) ← (← getMainGoal).note (← mkFreshUserName `cited) p
          replaceMainGoal [goal]
      -- Isolate the simplifier's certificate cache, as the first engine does.
      let cache := auxLemmasExt.getState (← getEnv)
      modifyEnv fun env => auxLemmasExt.setState env {}
      try runDepths depth
      finally modifyEnv fun env => auxLemmasExt.setState env cache
    if result.isNone then saved.restore
    return result
  catch ex =>
    saved.restore
    throw ex

private def evidence (log : Bool) (limit : Option (TSyntax `num))
    (citations : Array (TSyntax `term)) : TacticM Unit := do
  let n := limit.map (·.getNat) |>.getD 4
  let (result, beats) ← withHeartbeats (search n citations)
  match result with
  | some (depth, solver) =>
    if log then logInfo m!"очевидно: depth {depth}, {solver}, {(beats + 999) / 1000} heartbeats"
  | none => throwTacticEx (Name.mkSimple "очевидно") (← getMainGoal) m!"очевидно exhausted depth {n}"

syntax (name := evident) "очевидно" ("(" "глубина" ":=" num ")")? ("[" "ввиду" term,+ "]")? : tactic
syntax (name := evidentLog) "очевидно?" ("(" "глубина" ":=" num ")")? ("[" "ввиду" term,+ "]")? : tactic

-- Quotation patterns do not accept these atoms, so the arguments are read by position.
private def arguments (stx : Syntax) : Option (TSyntax `num) × Array (TSyntax `term) :=
  let depth := if stx[1].isNone then none else some ⟨stx[1][3]⟩
  let cited := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  (depth, cited)

@[tactic evident] def evalEvident : Tactic := fun stx =>
  let (depth, cited) := arguments stx
  evidence false depth cited

@[tactic evidentLog] def evalEvidentLog : Tactic := fun stx =>
  let (depth, cited) := arguments stx
  evidence true depth cited

end Ochevidnost.Engine2
