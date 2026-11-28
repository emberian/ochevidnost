import Lean
import Ochevidnost.Morphology
import Ochevidnost.Fidelity

/-! Include a Russian source document in the current Lean namespace. Parsing each command
against the updated environment lets a definition introduce notation for the next sentence.

A document is not an arbitrary Lean file. It may contain the Russian commands, bare `theorem`
declarations and `local notation`, and nothing else; see `admit`. -/

open Lean Elab Command

namespace Ochevidnost.Document

/-- The Russian commands of a document: exposition, the letter convention, text variables and
the two forms of a definition. -/
private def russianCommands : List Name :=
  [`Ochevidnost.Document.exposition, `Ochevidnost.Russian.convention,
   `Ochevidnost.Russian.textVariables, `Ochevidnost.Russian.definitionCommand,
   `Ochevidnost.Russian.definitionWithWordCommand]

/-- Syntax that changes how Lean checks what follows, wherever it occurs inside a command. -/
private def forbiddenInside : List Name :=
  [``Parser.Command.set_option, ``Parser.Term.set_option, ``Parser.Tactic.set_option,
   ``Parser.Command.attribute, ``Parser.Term.attributes, ``Parser.Term.attrInstance,
   ``Parser.Command.open, ``Parser.Term.open, ``Parser.Tactic.open,
   ``Parser.Tactic.nativeDecide, ``Parser.Term.unsafe]

/-- The Russian statement terms: `формула "…"` and `утверждение (α) "…"`. -/
private def russianStatements : List Name :=
  [`Ochevidnost.Russian.formulaTerm, `Ochevidnost.Russian.Claims.claimTerm]

private partial def expandHead (stx : Syntax) : CommandElabM Syntax := do
  match ← liftMacroM (expandMacro? stx) with
  | some next => expandHead next
  | none => return stx

/-- Accept a command of a document, or fail. The answer for a `theorem` is its name and the
term after the colon. Everything else that Lean would run is refused: `axiom`, `def`, `opaque`,
`instance`, `attribute`, `set_option`, `open`, `#eval`, a theorem with modifiers (`@[simp]`,
`unsafe`, `private`, …), a notation that is not `local`. -/
private def admit (path : System.FilePath) (cmd : Syntax) : CommandElabM (Option (Ident × Syntax)) := do
  let refuse {α : Type} (what : MessageData) : CommandElabM α :=
    throwError "{path}: a Russian document may contain Изложение, Соглашение, переменные_текста, Определение, bare theorem declarations and local notation; found {what}"
  if let some inner := cmd.find? (forbiddenInside.contains ·.getKind) then
    refuse m!"{inner.getKind} in{indentD cmd}"
  let kind := cmd.getKind
  if russianCommands.contains kind then return none
  if kind == ``Parser.Command.notation then
    unless cmd[2][0][0].getKind == ``Parser.Term.local && cmd[1].getNumArgs == 0 do
      refuse m!"a notation that is not local, or carries attributes"
    return none
  if kind == ``Parser.Command.declaration then
    let decl := cmd[1]
    unless decl.getKind == ``Parser.Command.theorem do
      refuse m!"a declaration of kind {decl.getKind}"
    unless (cmd[0].getArgs.drop 1).all (·.getNumArgs == 0) do
      refuse m!"a theorem with modifiers{indentD cmd[0]}"
    return some (⟨decl[1][0]⟩, decl[2][1][1])
  refuse m!"a command of kind {kind}"

def readCommands (path : System.FilePath) (text : String) : CommandElabM Unit := do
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
    let theoremStatement? ← admit path cmd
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
    -- A theorem whose statement is a Russian term may witness the chapter's definitions.
    if let some (id, statement) := theoremStatement? then
      if russianStatements.contains (← expandHead statement).getKind then
        Fidelity.registerRussianTheorem ((← getCurrNamespace) ++ id.getId)
    cursor := next

elab "включить_текст " source:str : command => do
  let parent := (System.FilePath.mk (← read).fileName).parent.getD "."
  let path := parent / source.getString
  readCommands path (← IO.FS.readFile path)

/-- error: invalid intermediate reasoning
⊢ True -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  readCommands "intermediate.och" "theorem «первое» : True := by fail \"invalid intermediate reasoning\"\ntheorem «второе» : True := by fail \"unreachable\""

/-! A document cannot extend the trusted base or change how its own text is checked. -/

/-- error: forbidden.och: a Russian document may contain Изложение, Соглашение, переменные_текста, Определение, bare theorem declarations and local notation; found a declaration of kind Lean.Parser.Command.axiom -/
#guard_msgs in
run_cmd withoutModifyingEnv do readCommands "forbidden.och" "axiom «ложь» : False"

end Ochevidnost.Document

/-- Editorial source material between formal commands, including captions and examples. -/
elab (name := Ochevidnost.Document.exposition) "Изложение " passage:str : command => do
  if let .error reason := Ochevidnost.Morphology.checkSpelling (← getEnv) passage.getString then
    throwErrorAt passage "{reason}"

namespace Ochevidnost.Document

private def refused (text : String) : CommandElabM Bool := withoutModifyingEnv do
  try readCommands "forbidden.och" text; return false catch _ => return true

#guard_msgs in
run_cmd do
  for text in [
      "axiom «ложь» : False",
      "def «два» : Nat := 2",
      "opaque «скрытое» : Nat",
      "instance : Inhabited Nat := ⟨0⟩",
      "attribute [simp] Nat.add_comm",
      "set_option autoImplicit true",
      "open Classical",
      "#eval 1",
      "unsafe theorem «т» : True := trivial",
      "@[simp] theorem «т» : True := trivial",
      "@[implemented_by Nat.add] theorem «т» : True := trivial",
      "private theorem «т» : True := trivial",
      "theorem «т» : True := by set_option maxRecDepth 100000 in trivial",
      "theorem «т» : True := by native_decide",
      "theorem «т» : True := by open Classical in trivial",
      "notation \"глобально\" => True",
      "example : True := trivial"] do
    unless ← refused text do throwError "a document accepted: {text}"
  -- The accepted forms.
  for text in [
      "theorem «т» : True := trivial",
      "/-- Примечание. -/ theorem «т» (n : Nat) : n = n := by rfl",
      "local notation \"истина\" => True\ntheorem «т» : истина := trivial",
      "Изложение \"Например\""] do
    if ← refused text then throwError "a document refused: {text}"

end Ochevidnost.Document
