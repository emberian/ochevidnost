import Ochevidnost.Engine

/-!
# Frontier probes

A probe asks the evidence engine for the current goal in the current local
context, once per cumulative depth, and rolls every attempt back. Its mask has
one character per depth: the depth's digit if that depth closed the goal, a
dash if the search was exhausted. Every probe states the mask it expects, and
a different observation is a build error, so the published tables cannot drift
from the engine or from Mathlib.

A file that quotes a transcription declares it once with `frontier_source`.
-/

open Lean Meta Elab Tactic Command

namespace Ochevidnost.Probe

/-- The transcription whose lines the probes of the current file quote. -/
initialize sourceExt : EnvExtension (Array String) ←
  registerEnvExtension (pure #[])

/-- `frontier_source "../../texts/x.och" fingerprint N` reads the transcription
relative to the current file and checks its 64-bit `String.hash`. A changed
transcription calls for re-checking the line spans of every probe. -/
elab "frontier_source " path:str " fingerprint " h:num : command => do
  let file := System.FilePath.mk (← getFileName)
  let some dir := file.parent | throwError "frontier_source: no parent directory"
  let text ← IO.FS.readFile (dir / path.getString)
  unless hash text == h.getNat.toUInt64 do
    throwError "transcription fingerprint is {hash text}, expected {h.getNat}"
  modifyEnv fun env => sourceExt.setState env (text.splitOn "\n").toArray

/-- One measured engine: a tag for the log and a search at each depth. -/
structure Engine where
  tag : String
  depths : Nat
  search : Nat → Array (TSyntax `term) → TacticM (Option (Nat × String))

/-- The engine of wave two, frozen at tag `engine-v1-frozen`. -/
def frozen : Engine := ⟨"v1", 4, fun d cs => Ochevidnost.Engine.search d cs⟩

/-- Run one engine on `goal` at each depth. A successful proof term is checked
by the kernel before the attempt is rolled back. -/
def measure (engine : Engine) (label : String) (goal : MVarId)
    (citations : Array (TSyntax `term)) : TacticM (String × String) := do
  let mut outcomes := ""
  let mut firstSolver := ""
  for depth in [:engine.depths] do
    let snapshot ← saveState
    setGoals [goal]
    let result ← withCurrHeartbeats <| withoutRecover <| engine.search depth citations
    if let some (_, solver) := result then
      if firstSolver.isEmpty then firstSolver := solver
      let proof ← instantiateMVars (.mvar goal)
      unless (← getGoals).isEmpty && !proof.hasSorry && !proof.hasMVar do
        throwError "incomplete proof at {label}, {engine.tag} depth {depth}"
      -- Tactic-created hypotheses can retain assigned metavariables in their
      -- types even after the proof expression itself has been instantiated.
      let ctx ← instantiateLCtxMVars (← getLCtx)
      withLCtx ctx (← getLocalInstances) do
        checkWithKernel (← mkExpectedTypeHint proof (← instantiateMVars (← goal.getType)))
    snapshot.restore
    outcomes := outcomes ++ (if result.isSome then toString depth else "-")
  return (outcomes, firstSolver)

def margin (label : String) (lo hi : Nat) : CoreM String := do
  let source := sourceExt.getState (← getEnv)
  unless 0 < lo && lo ≤ hi && hi ≤ source.size do
    throwError "invalid transcription span at {label}"
  return String.intercalate "\n" (source.extract (lo - 1) hi).toList

syntax (name := frontierProbe) "frontier_probe " str ("[" "using" term,+ "]")?
  " expect " str (" lines " num "-" num)? : tactic

elab_rules : tactic
  | `(tactic| frontier_probe $label:str $[[using $cites,*]]? expect $mask:str
      $[lines $lo:num - $hi:num]?) => withMainContext do
    let goal ← getMainGoal
    let citations := cites.map (·.getElems) |>.getD #[]
    let (outcomes, solver) ← measure frozen label.getString goal citations
    let text ← match lo, hi with
      | some lo, some hi => margin label.getString lo.getNat hi.getNat
      | _, _ => pure ""
    -- Report every probe of a declaration in one build, then fail the build.
    unless outcomes == mask.getString do
      logError m!"frontier changed at {label.getString}: expected {mask.getString}, observed {outcomes}"
    logInfo m!"KF-PROBE {label.getString} {outcomes} | {solver}\n{MessageData.ofGoal goal}\nKF-TEXT\n{text}\nKF-END"

/-- A presupposition can fail before a distance even has a type, and a claim
the text states without proof has no proof to stand beside. Ask the question in
an empty proof state without adding anything to the environment. -/
elab "#frontier_question " question:tactic " for " prop:term : command =>
  Command.liftTermElabM do
    let type ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let g ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars type)
    discard <| Tactic.run g.mvarId! (evalTactic question)

end Ochevidnost.Probe
