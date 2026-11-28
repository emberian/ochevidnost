import Mathlib

/-! # Ступени очевидности

An attempt has to close every branch. Only citations and local hypotheses enter the
evidence context. The structural and scalar rules below are independent of the text.
-/

open Lean Meta Elab Tactic
namespace Ochevidnost.Engine

private def inDocument (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => true
  | some i => (`Ochevidnost).isPrefixOf env.header.moduleNames[i]!

/-- Stop traversal at the replacement. A definition exposed by another definition
is a new layer, even if it also occurs independently in this goal. -/
private def unfoldLayer (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Core.transform (← instantiateMVars e) fun sub => do
    let some n := sub.getAppFn.constName? | return .continue
    unless inDocument env n do return .continue
    let some (.defnInfo _) := env.find? n | return .continue
    if let some value ← delta? sub then return .done value
    return .continue

private def prepareDocument : TacticM Unit := do
  liftMetaTactic1 fun g => g.withContext do
    let mut goal := g
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        let ty ← unfoldLayer decl.type
        goal ← goal.replaceLocalDeclDefEq decl.fvarId ty
    goal.withContext do goal.replaceTargetDefEq (← unfoldLayer (← goal.getType))
  -- Rewriting propositions against the entire context can erase a useful
  -- instantiation. Preserve those hypotheses for the later solvers.
  evalTactic (← `(tactic| try dsimp (config := {zetaDelta := true}) only at *))
  evalTactic (← `(tactic| all_goals try split_ifs at *))

/-- Simp and other tactics can package a newly constructed proof as an auxiliary
declaration. Follow those proof bodies, rejecting references to evidence that
already existed in the document when the search began. -/
private partial def citesAmbientProof (before after : Environment) (e : Expr) : MetaM Bool := do
  for n in e.getUsedConstants do
    unless inDocument after n do continue
    let some info := after.find? n | continue
    if before.contains n then
      if info.isTheorem then return true
      if (info matches .defnInfo _ | .opaqueInfo _ | .axiomInfo _) && (← isProp info.type) then return true
    else if let some value := info.value? (allowOpaque := true) then
      if ← citesAmbientProof before after value then return true
  return false

/-- Close a single original goal, honoring the caller's remaining budget as
well as the local sub-solver budget (in user-facing Lean heartbeats). -/
private def attempt (before : Environment) (goal : MVarId) (budget : Nat) (k : TacticM Unit) : TacticM Bool := do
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
      -- Imported extension tables (e.g. extensionality) can be extended by a
      -- document. Reject any such proof which silently cites a document theorem.
      let proof ← instantiateMVars (mkMVar goal)
      if ← citesAmbientProof before (← getEnv) proof then failure
    return true) fun _ => do
    saved.restore
    -- A sub-solver timeout exhausts its own budget. An interrupt still propagates.
    return false

private abbrev Solver := String × Nat × TSyntax `tactic

private def logical : TacticM (Array Solver) := do
  return #[
    ("rfl", 600, ← `(tactic| rfl)),
    ("assumption", 600, ← `(tactic| assumption)),
    ("intro / constructor / tauto", 1800, ← `(tactic| tauto)),
    ("congruence", 1000, ← `(tactic| congr 1 <;> first | assumption | rfl)),
    ("extensionality", 1200, ← `(tactic| ext1 <;> first | assumption | rfl | tauto))]

private def structural : TacticM (Array Solver) := do
  return #[
    ("finite sums and suprema", 3000, ← `(tactic|
      first
      | solve_by_elim only [*, Finset.sum_congr, Finset.sum_nonneg, Finset.sum_le_sum,
          Finset.sum_comm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.sum_mul, Finset.le_sup', le_antisymm]
      | (simp_all only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
           Finset.mul_sum, Finset.sum_mul, Finset.sup'_le_iff,
           Finset.sum_eq_zero_iff_of_nonneg]; all_goals tauto))),
    ("grind only", 3000, ← `(tactic|
      grind -ring -linarith -lia -order (gen := 3) (instances := 60) only)),
    ("aesop / local hypotheses", 2000, ← `(tactic|
      aesop (rule_sets := [-default])
        (config := {enableSimp := false, maxRuleApplications := 24, terminal := true})))]

/-- Instantiate order laws on observed scalar subterms. Only absolute differences
whose three edges already occur and square roots actually in the problem can
contribute facts. -/
private def orderFacts : TacticM Unit := withMainContext do
  let mut expressions := #[← getMainTarget]
  for h in ← getLocalHyps do expressions := expressions.push (← inferType h)
  let edges ← IO.mkRef (#[] : Array (Expr × Expr))
  let roots ← IO.mkRef (#[] : Array Expr)
  for e in expressions do
    let _ ← Core.transform e fun s => do
      unless s.hasLooseBVars do
        if s.isAppOfArity ``abs 4 then
          let d := s.appArg!
          if d.isAppOfArity ``HSub.hSub 6 then
            let edge := (d.appFn!.appArg!, d.appArg!)
            edges.modify (fun es => if es.contains edge then es else es.push edge)
        if s.isAppOfArity ``Real.sqrt 1 then
          roots.modify (fun rs => if rs.contains s then rs else rs.push s)
      return .continue
  let es ← edges.get
  let rs ← roots.get
  let mut g ← getMainGoal
  for h in ← getLocalHyps do
    let ty ← inferType h
    if ty.isAppOfArity ``LE.le 4 && rs.any (·.appArg! == ty.appArg!) then
      if let some bound ← observing? (mkAppM ``Real.le_sqrt_of_sq_le #[h]) then
        g := (← g.note (← mkFreshUserName `h) bound).2
  for (x,y) in es do
    for (y',z) in es do
      if y == y' && es.contains (x,z) then
        let fact ← mkAppM ``abs_sub_le #[x,y,z]
        g := (← g.note (← mkFreshUserName `h) fact).2
  for i in [:rs.size] do
    for j in [i+1:rs.size] do
      let hx ← mkAppM ``Real.sqrt_nonneg #[rs[i]!.appArg!]
      let hy ← mkAppM ``Real.sqrt_nonneg #[rs[j]!.appArg!]
      let fact ← mkAppM ``mul_nonneg #[hx,hy]
      g := (← g.note (← mkFreshUserName `h) fact).2
  replaceMainGoal [g]

private def scalar : TacticM (Array Solver) := do
  return #[
    ("scalar simplification", 2500, ← `(tactic|
      (try simp (disch := first | positivity | (intros; positivity)) only [
        Real.sqrt_eq_zero, Finset.sum_eq_zero_iff_of_nonneg, Finset.mem_univ, forall_const,
        funext_iff, abs_eq_zero, sq_eq_zero_iff,
        sub_eq_zero, sq_abs, Real.sqrt_sq_eq_abs, Real.sq_sqrt,
        Real.sqrt_sq, Real.sqrt_mul, sub_self, abs_zero, Real.sqrt_zero]) <;>
      simp only [abs_sub_comm, eq_comm])),
    ("absolute value / square root order", 1200, ← `(tactic|
      solve_by_elim only [*, abs_nonneg, Real.sqrt_nonneg, le_abs_self, abs_sub_le,
        abs_sub_comm, Real.sqrt_le_sqrt])),
    ("square-root upper bound", 1600, ← `(tactic|
      exact (Real.sqrt_le_left (by positivity)).mpr (by assumption))),
    ("positivity", 2000, ← `(tactic| positivity)),
    ("norm_num", 2000, ← `(tactic| norm_num only)),
    ("ring_nf", 2200, ← `(tactic| ring_nf)),
    ("linarith", 3200, ← `(tactic| linarith)),
    ("nlinarith", 4200, ← `(tactic| nlinarith)),
    ("piecewise arithmetic", 3500, ← `(tactic|
      subst_vars <;> first | contradiction | rfl | norm_num only | linarith)),
    ("distribute finite sums and scalar products", 3500, ← `(tactic|
      simp (disch := first | assumption | positivity) only [add_sq, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, Real.sqrt_mul, Real.sq_sqrt] <;>
      first | assumption | linarith | ring)),
    ("pointwise finite rules", 5000, ← `(tactic|
      (first
        | (rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum)
        | (apply Finset.sum_congr rfl)
        | (congr 1; apply Finset.sum_congr rfl)
        | (apply Finset.sum_nonneg)
        | (rw [Finset.sup'_le_iff])) <;>
      intros <;> first | exact abs_sub_le _ _ _ | exact abs_sub_comm _ _ | positivity | ring))]

private def solvePrepared (before : Environment) (g : MVarId) (solvers : Array Solver) :
    TacticM (Option String) := do
  for (label, budget, stx) in solvers do
    if ← attempt before g budget (allGoals (evalTactic stx)) then return some label
  return none

private def runRungs (limit : Nat) : TacticM (Option (Nat × String)) := do
  let before ← getEnv
  let g ← getMainGoal
  let logic ← logical
  if let some label ← solvePrepared before g logic then return some (0, label)
  if limit == 0 then return none
  evalTactic (← `(tactic| intros))
  prepareDocument
  let localRules := logic.push ("local simplification", 1800,
    ← `(tactic| simp_all (config := {zetaDelta := true}) only <;> tauto))
  if let some label ← solvePrepared before g localRules then return some (1, label)
  if limit == 1 then return none
  if let some label ← solvePrepared before g (← structural) then return some (2, label)
  if limit == 2 then return none
  if let some label ← solvePrepared before g (← scalar) then return some (3, label)
  if ← attempt before g 7500 do
      allGoals do
        orderFacts
        evalTactic (← `(tactic|
          first
          | (rw [Real.sqrt_le_left (by positivity)]
             simp (disch := positivity) only [add_sq, Real.sq_sqrt]
             nlinarith)
          | linarith
          | nlinarith))
  then return some (3, "ground scalar order (linarith / nlinarith)")
  return none

/-- Search the current goal, keeping its proof on success and restoring the entire
tactic state on exhaustion. Citation elaboration errors propagate to the caller. -/
def search (rung : Nat) (citations : Array (TSyntax `term) := #[]) :
    TacticM (Option (Nat × String)) := do
  unless rung ≤ 3 do throwError "ochevidno supports rungs 0 through 3"
  let saved ← saveState
  try
    let result ← focus do
      for t in citations do
        withMainContext do
          -- Like `apply`, keep implicit parameters of a bare theorem universally
          -- quantified. An applied citation retains its supplied arguments.
          let p ← instantiateMVars (← withoutRecover (elabTermForApply t (mayPostpone := false)))
          unless ← isProof p do throwErrorAt t "ochevidno expects a proof as a citation"
          if p.hasExprMVar || p.hasSorry then throwErrorAt t "incomplete ochevidno citation"
          let (_, goal) ← (← getMainGoal).note (← mkFreshUserName `cited) p
          replaceMainGoal [goal]
      -- Simp preprocesses rewrite rules via mkAuxLemma. Its environment cache
      -- is keyed by proposition, so a previous proof of the same proposition
      -- can change the certificate that search receives. Build our certificates
      -- from the selected rules, then return the caller's cache intact.
      let cache := auxLemmasExt.getState (← getEnv)
      modifyEnv fun env => auxLemmasExt.setState env {}
      try runRungs rung
      finally modifyEnv fun env => auxLemmasExt.setState env cache
    if result.isNone then saved.restore
    return result
  catch ex =>
    saved.restore
    throw ex

private def evidence (log : Bool) (limit : Option (TSyntax `num))
    (citations : Array (TSyntax `term)) : TacticM Unit := do
  let n := limit.map (·.getNat) |>.getD 3
  let (result, beats) ← withHeartbeats (search n citations)
  match result with
  | some (rung, solver) =>
    if log then logInfo m!"ochevidno rung {rung}, {solver}, {(beats + 999) / 1000} heartbeats"
  | none => throwTacticEx `ochevidno (← getMainGoal) m!"ochevidno exhausted rung {n}"

syntax "ochevidno" ("(" "rung" ":=" num ")")? ("[" "using" term,+ "]")? : tactic
syntax "ochevidno?" ("(" "rung" ":=" num ")")? ("[" "using" term,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| ochevidno $[(rung := $n)]? $[[using $ts,*]]?) =>
    evidence false n (ts.map (·.getElems) |>.getD #[])
  | `(tactic| ochevidno? $[(rung := $n)]? $[[using $ts,*]]?) =>
    evidence true n (ts.map (·.getElems) |>.getD #[])

end Ochevidnost.Engine
