import Lean
import Mathlib.Data.Set.Defs

/-! A letter convention assigns a sort to the members of an enumeration.
A final ellipsis extends it to other Latin letters of the stated case.
Lean's section and namespace scopes delimit these assignments. -/

open Lean Elab Command

namespace Ochevidnost.Russian

inductive VariableSort where
  | set | element
  deriving BEq, Inhabited, Repr

private inductive LetterCase where
  | upper | lower
  deriving BEq, Inhabited

private def letterCase? (name : String) : Option LetterCase :=
  match name.toList with
  | [c] => if c.isUpper then some .upper else if c.isLower then some .lower else none
  | _ => none

private structure LetterRule where
  sort : VariableSort
  letterCase : LetterCase
  examples : List String
  openEnded : Bool
  deriving Inhabited

private def LetterRule.applies (r : LetterRule) (name : String) : Bool :=
  r.examples.contains name || (r.openEnded && letterCase? name == some r.letterCase)

private initialize letterRules : SimpleScopedEnvExtension LetterRule (List LetterRule) ←
  registerSimpleScopedEnvExtension { initial := [], addEntry := fun rs r => r :: rs }

/-- Resolve a textual variable in the currently active convention. -/
def variableSort? (env : Environment) (name : String) : Option VariableSort := do
  let r ← (letterRules.getState env (asyncMode := .local)).find? (·.applies name)
  return r.sort

def variableType (name : String) (carrier : Term) : CommandElabM Term := do
  match variableSort? (← getEnv) name with
  | some .set => `(Set $carrier)
  | some .element => pure carrier
  | none => throwError "no active letter convention for {name}"

/-- Parse the nominal object, finite or elided verb group, and instrumental
description of its letters independently of the following enumeration. -/
private def parseHead (text : String) (previous : Option VariableSort) :
    Except String (VariableSort × LetterCase) := do
  let mut ws := (text.replace "—" " — ").splitToList Char.isWhitespace
  ws := ws.filter (!·.isEmpty)
  let possessive := ws.head? == some "их"
  if possessive then ws := ws.drop 1
  let sort ← match ws.head? with
    | some "Множества" | some "множества" => pure VariableSort.set
    | some "Элементы" | some "элементы" => pure VariableSort.element
    | _ => throw s!"expected a mathematical sort in «{text}»"
  if possessive && !(sort == .element && previous == some .set) then
    throw "их элементы needs a preceding set antecedent"
  ws := ws.drop 1
  if ws.head? == some "мы" then ws := ws.drop 1
  ws ← match ws with
    | "будем" :: "обозначать" :: rest => pure rest
    | "обозначаются" :: rest => pure rest
    | "—" :: rest => if previous.isSome then pure rest else throw "dangling ellipsis"
    | _ => throw s!"expected a designation verb in «{text}»"
  let letterCase ← match ws.head? with
    | some "прописными" | some "заглавными" => pure LetterCase.upper
    | some "малыми" | some "строчными" => pure LetterCase.lower
    | _ => throw s!"expected a letter case in «{text}»"
  match ws.drop 1 with
  | ["буквами"] => pure ()
  | [] => unless previous.isSome do throw s!"expected буквами in «{text}»"
  | _ => throw s!"unexpected words describing letters in «{text}»"
  return (sort, letterCase)

private def enumeration (text : String) (letterCase : LetterCase) :
    Except String (List String × Bool) := do
  let names := (text.splitOn ",").map (·.trimAscii.toString)
  let openEnded := ["…", "...", "\\dots", "\\ldots"].contains (names.getLast?.getD "")
  let letters := if openEnded then names.dropLast else names
  if letters.isEmpty then throw "expected letter examples before ellipsis"
  for letter in letters do
    unless letterCase? letter == some letterCase do
      throw s!"letter {letter} does not have the case specified by the convention"
  return (letters, openEnded)

/-- Clauses alternate with dollar-delimited enumerations. Coordinated clauses
may elide both the designation verb and the instrumental head «буквами». -/
private def parseConvention (s : String) : Except String (List LetterRule) := do
  let mut fields := s.splitOn "$"
  let mut rules : List LetterRule := []
  repeat
    let heading :: names :: rest := fields | throw "expected a $…$ letter enumeration"
    let mut head := heading.trimAscii.toString
    if !rules.isEmpty then
      unless head.startsWith "," || head.startsWith ";" do
        throw "expected punctuation before the next letter convention"
      head := (head.drop 1).trimAscii.toString
      if head.startsWith "а " || head.startsWith "и " then
        head := (head.drop 2).trimAscii.toString
    let (sort, letterCase) ← parseHead head (rules.head?.map (·.sort))
    let (examples, openEnded) ← enumeration names letterCase
    let r := { sort, letterCase, examples, openEnded : LetterRule }
    for prev in rules do
      if r.sort != prev.sort && (examples.any prev.applies || prev.examples.any r.applies) then
        throw "the same letter has conflicting sorts in one convention"
    rules := r :: rules
    if let [tail] := rest then
      unless tail.trimAscii == "." do throw "expected the final period after the letter convention"
      return rules.reverse
    fields := rest
  return rules.reverse

elab (name := convention) "Соглашение " s:str : command => do
  match parseConvention s.getString with
  | .error msg => throwErrorAt s "{msg}"
  | .ok rules =>
    for r in rules do letterRules.add r .local

elab (name := textVariables) "переменные_текста " ids:ident+ " над " carrier:term : command => do
  for id in ids do
    let ty ← variableType id.getId.toString carrier
    elabCommand (← `(variable ($id : $ty)))


-- The same grammar gives different type assignments when the subjects exchange places.
#guard (parseConvention "Элементы обозначаются прописными буквами $E, F, …$, а множества — малыми $a, b, …$.").toOption.any
  (fun rules => rules.any (fun r => r.applies "X" && r.sort == .element) &&
    rules.any (fun r => r.applies "t" && r.sort == .set))
#guard (parseConvention "Множества обозначаются прописными буквами $R, T$.").toOption.any
  (fun rules => rules.any (fun r => r.applies "T" && !r.applies "U"))
#guard (parseConvention "Элементы обозначаются малыми буквами $Q$.").isOk == false

end Ochevidnost.Russian
