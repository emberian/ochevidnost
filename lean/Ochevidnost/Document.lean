import Lean
import Ochevidnost.Morphology

/-! Include a Russian source document in the current Lean namespace. Parsing each command
against the updated environment lets a definition introduce notation for the next sentence. -/

open Lean Elab Command

private def readCommands (path : System.FilePath) (text : String) : CommandElabM Unit := do
  let ctx := Parser.mkInputContext text path.toString
  let mut diagnostics := (← get).messages
  let mut cursor : Parser.ModuleParserState := {}
  repeat
    let scope ← getScope
    let pc := { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace,
                openDecls := scope.openDecls : Parser.ParserModuleContext }
    let (cmd, next, messages) := Parser.parseCommand ctx pc cursor {}
    if messages.hasErrors then
      for msg in messages.toList do
        if msg.severity == .error then throwError (← msg.toString)
    if cmd.isOfKind ``Parser.Command.eoi then break
    if Parser.isTerminalCommand cmd then
      throwError "unexpected module directive inside {path}"
    let included := fun (r : Command.Context) => { r with
      fileName := path.toString
      fileMap := ctx.fileMap
      cmdPos := cursor.pos
      snap? := none }
    let msgs ← withReader included do
      Elab.Tactic.GuardMsgs.runAndCollectMessages cmd
    -- The top-level elaborator resets diagnostics for each command. Flush pending
    -- proof tasks here so a later sentence cannot erase an earlier error.
    diagnostics := diagnostics ++ msgs
    modify fun st => { st with messages := diagnostics }
    if msgs.hasErrors then break
    cursor := next

elab "включить_текст " source:str : command => do
  let parent := (System.FilePath.mk (← read).fileName).parent.getD "."
  let path := parent / source.getString
  readCommands path (← IO.FS.readFile path)

/-- error: invalid intermediate reasoning
⊢ True -/
#guard_msgs in
run_cmd do
  readCommands "intermediate.och" "example : True := by fail \"invalid intermediate reasoning\"\n#check True"

/-- Editorial source material between formal commands, including captions and examples. -/
elab "Изложение " passage:str : command => do
  if let .error reason := Ochevidnost.Morphology.checkSpelling (← getEnv) passage.getString then
    throwErrorAt passage "{reason}"
