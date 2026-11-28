import Lean
import Ochevidnost.Morphology

/-! Include a Russian source document in the current Lean namespace. Parsing each command
against the updated environment lets a definition introduce notation for the next sentence. -/

open Lean Elab Command

elab "включить_текст " source:str : command => do
  let parent := (System.FilePath.mk (← read).fileName).parent.getD "."
  let path := parent / source.getString
  let ctx := Parser.mkInputContext (← IO.FS.readFile path) path.toString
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
    withReader (fun r => { r with fileName := path.toString, fileMap := ctx.fileMap,
                                  cmdPos := cursor.pos, snap? := none }) do
      elabCommandTopLevel cmd
    cursor := next

/-- Editorial source material between formal commands, including captions and examples. -/
elab "Изложение " passage:str : command => do
  if let .error reason := Ochevidnost.Morphology.checkSpelling (← getEnv) passage.getString then
    throwErrorAt passage "{reason}"
