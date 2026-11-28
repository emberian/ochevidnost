import Lean
import Mathlib.Data.Set.Basic

/-! Set formulas inside Russian text. The parser records mathematical syntax before looking up
its meanings. Definition commands can thus inspect a notation before it has a denotation. -/

namespace Ochevidnost.Russian

open Lean Elab Command Term

inductive FormulaExpr where
  | var (name : String)
  | symbol (glyph : String)
  | app (fn arg : FormulaExpr)
  | binary (op : String) (lhs rhs : FormulaExpr)
  | prefixOp (op : String) (arg : FormulaExpr)
  | indexed (op index : String) (body : FormulaExpr)
  deriving Repr, BEq, Inhabited

private def symbolChar (c : Char) : Bool :=
  "∈∋∉∌≠=⊂⊃⊆⊊∪∩∖△∅⋃⋂∁′()_{}∧∨↔→".toList.contains c

private def isFormulaLetter (c : Char) : Bool :=
  c.isAlpha || ('α' ≤ c && c ≤ 'ω') || ('Α' ≤ c && c ≤ 'Ω')

private def isName (w : String) : Bool :=
  w.toList.head?.any isFormulaLetter && w.toList.all fun c => isFormulaLetter c || c.isDigit

private def texSymbols : List (String × String) :=
  [("in","∈"), ("ni","∋"), ("notin","∉"), ("neq","≠"), ("subset","⊂"), ("subseteq","⊆"),
   ("supset","⊃"), ("cup","∪"), ("cap","∩"), ("setminus","∖"), ("triangle","△"),
   ("varnothing","∅"), ("emptyset","∅"), ("bigcup","⋃"), ("bigcap","⋂"), ("alpha","α")]

private def tokenizeFormula (s : String) : Except String (List String) := do
  let mut out := #[]
  let mut word := ""
  for c in s.toList do
    if c.isWhitespace || symbolChar c || c == '\\' then
      unless word.isEmpty do out := out.push word
      word := ""
      if c == '\\' then word := "\\"
      else if !c.isWhitespace then out := out.push (String.singleton c)
    else
      word := word.push c
  unless word.isEmpty do out := out.push word
  out.toList.mapM fun w => do
    if w.startsWith "\\" then
      let some glyph := texSymbols.lookup ((w.drop 1).toString)
        | throw s!"unknown mathematical control word {w}"
      return glyph
    return w

private abbrev FParser := StateT (List String) (Except String)

private def popToken : FParser String := do
  let t :: rest ← get | throw "unexpected end of formula"
  set rest
  return t

private def expectToken (expected : String) : FParser Unit := do
  let actual ← popToken
  unless actual == expected do throw s!"expected {expected}, found {actual}"

private def indexName : FParser String := do
  expectToken "_"
  let mut n ← popToken
  if n == "{" then
    n ← popToken
    expectToken "}"
  unless isName n do throw s!"invalid formula index {n}"
  return n

private def precedence : String → Nat
  | "↔" | "→" => 1
  | "∨" => 2
  | "∧" => 3
  | "=" | "≠" | "∈" | "∋" | "∉" | "∌" | "⊂" | "⊃" | "⊆" | "⊊" => 4
  | "∪" | "△" => 5
  | "∖" | "∩" => 6
  | _ => 0

private partial def parseExpr (minPrec : Nat) : FParser FormulaExpr := do
  let t ← popToken
  let mut lhs ← match t with
    | "(" => do
      let v ← parseExpr 1
      expectToken ")"
      pure v
    | "⋃" | "⋂" => do
      let i ← indexName
      pure (.indexed t i (← parseExpr 7))
    | "∁" => pure (.prefixOp t (← parseExpr 7))
    | "∅" => pure (.symbol t)
    | n => do
      unless isName n do throw s!"expected a set or variable, found {n}"
      pure (.var n)
  repeat
    let some op := (← get).head? | break
    if op == "_" then lhs := .app lhs (.var (← indexName))
    else if op == "′" then
      discard popToken
      lhs := .prefixOp "∁" lhs
    else
      let p := precedence op
      if p < minPrec then break
      discard popToken
      lhs := .binary op lhs (← parseExpr (p + 1))
  return lhs

def parseFormula (s : String) : Except String FormulaExpr := do
  let (ast, rest) ← (parseExpr 1).run (← tokenizeFormula s)
  unless rest.isEmpty do throw s!"unexpected trailing tokens: {String.intercalate " " rest}"
  return ast

private inductive Binding where
  | symbol (glyph : String) (name : Name)
  | ambient (letter : String)
  deriving Inhabited

private structure NotationState where
  symbols : Std.HashMap String Name := {}
  ambient : Option String := none
  deriving Inhabited

private initialize notationExt : SimpleScopedEnvExtension Binding NotationState ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun st b => match b with
      | .symbol glyph name => { st with symbols := st.symbols.insert glyph name }
      | .ambient letter => { st with ambient := some letter }
  }

def bindSymbol (glyph : String) (name : Name) : CommandElabM Unit := do
  unless (← getEnv).contains name do throwError "undefined denotation for {glyph}: {name}"
  modifyEnv fun env => notationExt.addLocalEntry env (.symbol glyph name)

def bindAmbient (letter : String) : CommandElabM Unit :=
  modifyEnv fun env => notationExt.addLocalEntry env (.ambient letter)

def symbolName? (env : Environment) (glyph : String) : Option Name :=
  (notationExt.getState env (asyncMode := .local)).symbols[glyph]?

section
variable {m : Type → Type} [Monad m] [MonadEnv m] [MonadExceptOf Exception m] [AddErrorMessageContext m] [MonadQuotation m]

private def registered (glyph : String) : m Ident := do
  let some name := symbolName? (← getEnv) glyph
    | throwError "no definition has introduced {glyph} in this document"
  return mkCIdent name

def formulaSyntax : FormulaExpr → m Term
  | .var n => pure (mkIdent (.mkSimple n))
  | .symbol g => return ← registered g
  | .app f a => do
    let f ← formulaSyntax f
    `($f $(← formulaSyntax a))
  | .indexed op name arg => do
    let f ← registered op
    let i := mkIdent (.mkSimple name)
    `($f (fun $i => $(← formulaSyntax arg)))
  | .prefixOp op arg => do
    let some ambient := (notationExt.getState (← getEnv) (asyncMode := .local)).ambient
      | throwError "no ambient set has been introduced for {op}"
    `($(← registered op) $(mkIdent (.mkSimple ambient)) $(← formulaSyntax arg))
  | .binary op lhs rhs => do
    let l ← formulaSyntax lhs
    let r ← formulaSyntax rhs
    match op with
    | "=" => `($l = $r)
    | "≠" => `($l ≠ $r)
    | "∈" => `($l ∈ $r)
    | "∋" => `($r ∈ $l)
    | "∉" => `($l ∉ $r)
    | "∌" => `($r ∉ $l)
    | "∧" => `($l ∧ $r)
    | "∨" => `($l ∨ $r)
    | "↔" => `($l ↔ $r)
    | "→" => `($l → $r)
    | "⊆" => `($l ⊆ $r)
    | "⊊" => `($l ⊂ $r)
    | "⊂" | "⊃" =>
      -- The book's inclusion has no meaning before the document defines it. In particular it is
      -- never Lean's strict `⊂`.
      let inclusion ← registered "⊂"
      if op == "⊂" then `($inclusion $l $r) else `($inclusion $r $l)
    | _ =>
      let st := notationExt.getState (← getEnv) (asyncMode := .local)
      if op == "∖" && st.symbols.contains "∁" && st.ambient.any (fun n => lhs == .var n) then
        `($(← registered "∁") $l $r)
      else `($(← registered op) $l $r)

def formula (s : String) : m Term := do
  match parseFormula s with
  | .error err => throwError "malformed formula {s}: {err}"
  | .ok ast => formulaSyntax ast
end

elab (name := formulaTerm) "формула " span:str : term <= expectedType? => do
  elabTerm (← formula span.getString) expectedType?

/-- The chapter's declared inclusion, usable in an ordinary Lean proposition. -/
elab:50 l:term:51 " ⊂ₖ " r:term:51 : term <= expected => do
  elabTerm (← `($(← registered "⊂") $l $r)) expected

/-- The set introduced under the document's empty-set symbol. -/
elab "∅ₖ" : term <= expected => do
  elabTerm (← registered "∅") expected

end Ochevidnost.Russian

open Ochevidnost.Russian in
#guard (parseFormula "S ∖ ⋃_{α} A_{α}").toOption ==
  some (.binary "∖" (.var "S") (.indexed "⋃" "α" (.app (.var "A") (.var "α"))))
