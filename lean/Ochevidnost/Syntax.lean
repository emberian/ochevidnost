import Ochevidnost.Formula
import Ochevidnost.Pretyping
import Ochevidnost.Morphology
import Ochevidnost.Fidelity

/-! Russian definition frames share a grammar for membership complements, relative
clauses and coordination. A frame supplies the arguments and the new name.
Its predicate comes from the parsed clauses. The document's symbol and word
tables are updated only after Lean has elaborated the resulting definition. -/

namespace Ochevidnost.Russian
open Lean Elab Command
open Ochevidnost.Morphology

/-- Keep each delimited formula intact. The Russian parser consumes the other
tokens, including punctuation. A missing closing delimiter is an error in the
formula production. -/
def tokens (s : String) : List String := Id.run do
  let mut out := #[]
  let mut word := ""
  let mut math := false
  for c in s.toList do
    if math then
      word := word.push c
      if c == '$' then
        out := out.push word
        word := ""
        math := false
    else if c == '$' then
      if !word.isEmpty then out := out.push word
      word := "$"
      math := true
    else if c.isWhitespace || ",.;:()—«»".toList.contains c then
      if !word.isEmpty then out := out.push word
      word := ""
      if !c.isWhitespace then out := out.push c.toString
    else word := word.push c
  if !word.isEmpty then out := out.push word
  return out.toList

private abbrev Parser := StateT (List String) (Except String)

private def failP {α : Type} (s : String) : Parser α := throw s

private def popWord : Parser String := do
  match ← get with
  | x :: xs => set xs; return x
  | [] => failP "unexpected end of definition"

private def atPhrase (p : String) : Parser Bool := do
  return (← get).take (tokens p).length == tokens p

private def phrase (p : String) : Parser Unit := do
  unless ← atPhrase p do
    failP s!"expected «{p}» near «{String.intercalate " " ((← get).take 6)}»"
  modify (·.drop (tokens p).length)

private def optionalPhrase (p : String) : Parser Bool := do
  if ← atPhrase p then phrase p; return true
  return false

private def mathAtom : Parser String := do
  let w ← popWord
  unless w.startsWith "$" && w.endsWith "$" && w.length > 2 do
    failP s!"expected a delimited formula, got «{w}»"
  return ((w.drop 1).dropEnd 1).toString.trimAscii.toString

private def figure : Parser Unit := do
  if ← optionalPhrase "(" then
    phrase "рис."
    let n ← popWord
    unless n.toNat?.isSome do failP "expected figure number"
    phrase ")"

/-- Read an inflected lexical head. Multiple readings of the same lexeme retain
their agreement alternatives. Distinct surviving lemmas require disambiguation. -/
private def inflected (env : Environment) (pos : String) (c : Case) : Parser Reading := do
  let w ← popWord
  let readings := (analyze env w).filter (fun r => r.pos == pos && hasCase r.agr c)
  match (readings.toList.map (·.lemma)).eraseDups with
  | [lexeme] => return ⟨lexeme, pos, readings.foldl (fun cells r => cells ||| r.agr) 0⟩
  | [] => failP s!"expected {pos} in the governed case, found «{w}»"
  | _ => failP s!"ambiguous {pos} «{w}»"

private def requireLemma (r : Reading) (expected : String) : Parser Unit := do
  unless r.lemma == expected do failP s!"expected «{expected}», found «{r.lemma}»"

/-- Number, gender and animacy possibilities in one case. A relative pronoun
takes its case from its own preposition and its other features from its antecedent. -/
private def caseFeatures (r : Reading) (c : Case) : Nat :=
  (r.agr.toNat >>> (12 * c.ctorIdx)) &&& 0xfff

private def agree (r : Reading) (c : Case) (s : Reading) (d : Case) : Parser Unit := do
  unless caseFeatures r c &&& caseFeatures s d != 0 do
    failP s!"agreement failure between «{r.lemma}» and «{s.lemma}»"

private def modifiedNoun (env : Environment) (c : Case) : Parser (Reading × Reading) := do
  let modif ← inflected env "adj" c
  let noun ← inflected env "noun" c
  agree modif c noun c
  return (modif, noun)

private def headWord (env : Environment) (pos : String) (c : Case) : Parser String := do
  return (← inflected env pos c).lemma

/-- Meanings built by the grammar, before elaboration in the document environment. -/
private inductive Meaning where
  | math (source : String)
  | named (lexeme : String) (args : List Meaning)
  | mem (x set : Meaning)
  | ne (a b : Meaning)
  | implies (a b : Meaning)
  | neg (p : Meaning)
  | both (a b : Meaning)
  | either (a b : Meaning)
  | universal (v : String) (p : Meaning)
  | existential (v : String) (p : Meaning)
  | comprehension (v : String) (p : Meaning)
  | truth (v : Bool)
  deriving Inhabited

private inductive Arguments where
  | none
  | pair (a b : String)
  | family (a index : String)
  deriving Inhabited, BEq, Repr

private structure Definition where
  aliases : List String
  symbols : List String
  args : Arguments
  prop : Bool := false
  body : Meaning
  ambient : Option String := none
  deriving Inhabited

initialize notionNames : SimpleScopedEnvExtension (String × Name) (Std.HashMap String Name) ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := fun s (w,n) => s.insert w n }

/-- A list to the right of 'принадлежать' can denote individually named sets,
or the members of an indexed family. Both interpretations quantify membership. -/
private def indexed? (s : String) : Option (String × String) := do
  let .ok (.app (.var f) (.var i)) := parseFormula s | none
  return (f,i)

private def quantMembership (every : Bool) (sets : List String) : Parser Meaning := do
  let member_ := fun s => Meaning.mem (.math "x") (.math s)
  match sets with
  | [one] =>
    if let some (_,i) := indexed? one then
      return if every then .universal i (member_ one) else .existential i (member_ one)
    return member_ one
  | first :: rest =>
    return rest.foldl (fun a s => if every then .both a (member_ s) else .either a (member_ s))
      (member_ first)
  | [] => failP "empty list of sets"

private def mathList : Parser (List String) := do
  let mut xs := [← mathAtom]
  while (← optionalPhrase "и") || (← optionalPhrase "или") do
    xs := (← mathAtom) :: xs
  return xs.reverse

private def membershipObjects (env : Environment) : Parser Meaning := do
  if ← optionalPhrase "как" then
    let a ← mathAtom
    phrase ", так и"
    return ← quantMembership true [a, ← mathAtom]
  let existential ← optionalPhrase "хотя бы"
  if existential || !(← get).head?.any (fun w => w == "в" || w.startsWith "$") then
    let q ← inflected env "adj" .dat
    requireLemma q (if existential then "один" else "каждый")
    phrase "из"
    requireLemma (← inflected env "noun" .gen) "множество"
    return ← quantMembership (!existential) (← mathList)
  discard <| optionalPhrase "в"
  return .mem (.math "x") (.math (← mathAtom))

/-- Finite relative clauses and predicative participles share their membership
complements. A participle agrees with the genitive head of the collection. -/
private def relativePredicate (env : Environment) (antecedent : Option Reading := none) : Parser Meaning := do
  let negated ← optionalPhrase "не"
  let finite := ["принадлежит", "принадлежат", "содержатся", "содержится", "входят", "входит"]
  if (← get).head?.any finite.contains then discard popWord
  else
    let p ← inflected env "adj" .gen
    unless ["принадлежащий", "содержащийся"].contains p.lemma do
      failP s!"expected a membership participle, got «{p.lemma}»"
    let some head := antecedent | failP "a participle requires a nominal antecedent"
    agree head .gen p .gen
  discard <| optionalPhrase "и"
  let p ← membershipObjects env
  return if negated then .neg p else p

private structure Collection where
  rhs : Meaning
  notation? : Option String := none

private def collection (env : Environment) : Parser Collection := do
  let mut exhaustive := none
  if ← atPhrase "множество" then
    let noun ← inflected env "noun" .acc
    phrase ","
    let part ← inflected env "adj" .acc
    agree noun .acc part .acc
    requireLemma part "состоящий"
    phrase "из"
    let det ← inflected env "adj" .gen
    requireLemma det "весь"
    exhaustive := some det
  else phrase "совокупность"
  let notation? ← if (← get).head?.any (·.startsWith "$") then some <$> mathAtom else pure none
  discard <| optionalPhrase "тех"
  let head ← inflected env "noun" .gen
  requireLemma head "элемент"
  if let some det := exhaustive then agree det .gen head .gen
  let restrict ← if ← optionalPhrase "из" then
      pure (some (Meaning.mem (.math "x") (.math (← mathAtom))))
    else pure none
  phrase ","
  if ← optionalPhrase "каждый из" then
    let rel ← inflected env "adj" .gen
    requireLemma rel "который"
    agree rel .gen head .gen
  else if ← atPhrase "которые" then
    let rel ← inflected env "adj" .nom
    requireLemma rel "который"
    agree rel .nom head .gen
  let p ← relativePredicate env (some head)
  return ⟨.comprehension "x" (restrict.elim p (fun q => .both q p)), notation?⟩

private def aliasList (env : Environment) : Parser (List String) := do
  let first ← headWord env "noun" .instr
  if ← optionalPhrase ", или" then return [first, ← headWord env "noun" .instr]
  return [first]

private def readFormula (s : String) : Parser FormulaExpr :=
  match parseFormula s with
  | .ok ast => pure ast
  | .error err => failP err

/-- The declared operator and its arguments determine the binding pattern. -/
private def declaredForm (s : String) : Parser (String × Arguments) := do
  let ast ← readFormula s
  let rhs := match ast with | .binary "=" (.var _) b => b | e => e
  match rhs with
  | .indexed sym i (.app (.var a) (.var j)) =>
    unless i == j do failP "the index in the operator and family must agree"
    return (sym, .family a i)
  | .binary sym (.var a) (.var b) => return (sym, .pair a b)
  | _ => failP s!"invalid declared notation «{s}»"

private def setOperation (env : Environment) : Parser Definition := do
  let mut operands := []
  let mut notation? := none
  let mut aliases := []
  if ← optionalPhrase "пусть" then
    operands ← mathList
    phrase "— произвольные множества; их"
    aliases ← aliasList env
    notation? := some (← mathAtom)
    phrase "называется"
  else if ← optionalPhrase "назовем" then
    aliases ← aliasList env
    notation? := some (← mathAtom)
    phrase "множеств"
    operands ← mathList
  else if ← optionalPhrase "аналогично определяется" then
    let head ← headWord env "noun" .nom
    phrase "любого (конечного или бесконечного) числа множеств: если"
    operands := [← mathAtom]
    phrase "— произвольные множества, то их"
    let head' ← headWord env "noun" .nom
    unless head == head' do failP "the repeated operation name must agree"
    aliases := [head]
    notation? := some (← mathAtom)
    phrase "есть"
  else
    aliases ← aliasList env
    phrase "любого (конечного или бесконечного) числа множеств"
    operands := [← mathAtom]
    phrase "называется"
  let coll ← collection env
  figure
  let some notation_ := notation? <|> coll.notation? | failP "missing operation notation"
  let (symbol, args) ← declaredForm notation_
  let agrees := match args with
    | .none => false
    | .pair a b => operands == [a,b]
    | .family a i => operands.any (fun s => indexed? s == some (a,i))
  unless agrees do failP "operation arguments disagree with its notation"
  -- Binary and family operations have different arities, even if their nouns coincide.
  if let .family .. := args then aliases := aliases.map (· ++ "/family")
  return { aliases, symbols := [symbol], args, body := coll.rhs }

private inductive Quantity where | every | someOne

private def Quantity.restrict (q : Quantity) (domain pred : Meaning) : Meaning :=
  match q with
  | .every => .universal "x" (.implies domain pred)
  | .someOne => .existential "x" (.both domain pred)

private def quantifiedElements (env : Environment) : Parser (Quantity × Reading) := do
  let (determiner, noun) ← modifiedNoun env .nom
  requireLemma noun "элемент"
  let q ← match determiner.lemma with
    | "весь" | "каждый" | "любой" => pure Quantity.every
    | "некоторый" => pure Quantity.someOne
    | other => failP s!"unknown quantifier «{other}»"
  return (q, noun)

/-- A relative «из которых состоит A» restricts the preceding individuals
to members of A. Its role is the same as the genitive «множества A». -/
private def memberDomain (env : Environment) (head : Reading) : Parser Meaning := do
  if ← optionalPhrase "," then
    phrase "из"
    let rel ← inflected env "adj" .gen
    requireLemma rel "который"
    agree head .nom rel .gen
    phrase "состоит"
    let source ← mathAtom
    phrase ","
    return .mem (.math "x") (.math source)
  let collectionHead ← inflected env "noun" .gen
  requireLemma collectionHead "множество"
  return .mem (.math "x") (.math (← mathAtom))

private def conditionalDefinition (env : Environment) : Parser Definition := do
  phrase "если"
  let (q, subject) ← quantifiedElements env
  let domain ← memberDomain env subject
  let consequent ← relativePredicate env
  let aside ← if ← optionalPhrase "(" then do
      phrase "причем случай"
      let s ← readFormula (← mathAtom)
      phrase "не исключается)"
      pure (some s)
    else pure none
  phrase ", то мы называем"
  let a ← mathAtom
  let head ← inflected env "noun" .instr
  requireLemma (← inflected env "noun" .gen) "множество"
  let b ← mathAtom
  phrase "и пишем"
  let (sym,args) ← declaredForm (← mathAtom)
  unless args == .pair a b do failP "the relation notation disagrees with its operands"
  if let some eq := aside then
    unless eq == .binary "=" (.var a) (.var b) do failP "the parenthetical equality has different operands"
  return { aliases := [head.lemma], symbols := [sym], args, prop := true, body := q.restrict domain consequent }

/-- A negative concord object quantifies over the whole element type, just as
a positive exhaustive object does. The polarity of the participle determines
which of these elements can belong to the described set. Other quantifiers,
such as «некоторые», do not determine an extension and are rejected. -/
private def exhaustiveObject (env : Environment) (negative : Bool) : Parser Meaning := do
  let concord ← optionalPhrase "ни"
  if concord && !negative then failP "negative concord requires a negated participle"
  let (quant, head) ← modifiedNoun env (if concord || negative then .gen else .acc)
  requireLemma head "элемент"
  if concord then requireLemma quant "один"
  else unless !negative && ["весь", "каждый", "любой"].contains quant.lemma do
    failP "the object does not uniquely determine the elements of the set"
  return .truth true

private def polarized (negative : Bool) (p : Meaning) : Meaning :=
  if !negative then p else match p with
    | .truth b => .truth (!b)
    | other => .neg other

private def contentsClause (env : Environment) (head : Reading) : Parser Meaning := do
  let negative ← optionalPhrase "не"
  let participle ← inflected env "adj" .gen
  agree participle .gen head .gen
  requireLemma participle "содержащий"
  return polarized negative (← exhaustiveObject env negative)

private def symbolSentence : Parser String := do
  phrase "мы будем обозначать"
  phrase "его"
  phrase "символом"
  let .symbol sym ← readFormula (← mathAtom) | failP "expected an atomic set symbol"
  return sym

private def appositiveDescription (env : Environment) : Parser Definition := do
  discard <| optionalPhrase "поэтому целесообразно ввести"
  phrase "понятие"
  let (adjective, noun) ← modifiedNoun env .gen
  requireLemma noun "множество"
  phrase ", т. е."
  let appos ← inflected env "noun" .gen
  requireLemma appos noun.lemma
  agree noun .gen appos .gen
  phrase ","
  let pred ← contentsClause env appos
  phrase "."
  let sym ← symbolSentence
  return { aliases := [adjective.lemma ++ " " ++ noun.lemma], symbols := [sym], args := .none, body := .comprehension "x" pred }

/-- Objects of a governed preposition can be formulas or anaphoric references
to the nominal argument. Each alternative contributes its own comparison. -/
private def comparison (relation : Meaning → Meaning → Meaning) (subj ref : Meaning) : Parser Meaning := do
  phrase "от"
  let obj ← if ← optionalPhrase "него" then do
      discard <| optionalPhrase "самого"
      pure ref
    else pure (.math (← mathAtom))
  return relation subj obj

private def comparisons (subj ref : Meaning) : Parser Meaning := do
  let mut conjunct ← comparison .ne subj ref
  let mut disjuncts := []
  repeat
    if ← optionalPhrase "и" then conjunct := .both conjunct (← comparison .ne subj ref)
    else if ← optionalPhrase "или" then
      disjuncts := conjunct :: disjuncts
      conjunct ← comparison .ne subj ref
    else break
  return disjuncts.foldl (fun p prev => .either prev p) conjunct

private def restrictedNotion (env : Environment) : Parser Definition := do
  let head ← inflected env "noun" .nom
  let (det, object) ← modifiedNoun env .gen
  requireLemma det "некоторый"
  requireLemma object "множество"
  phrase ","
  let modifier ← inflected env "adj" .nom
  agree modifier .nom head .nom
  requireLemma modifier "отличный"
  let subject := Meaning.math "A"
  let parent := Meaning.math "X"
  let restrictions ← comparisons subject parent
  phrase ", называются"
  let predicate ← inflected env "adj" .instr
  agree head .nom predicate .instr
  let base := Meaning.named head.lemma [subject, parent]
  return { aliases := [predicate.lemma ++ " " ++ head.lemma], symbols := [], args := .pair "A" "X", prop := true, body := .both base restrictions }

private def compositionDescription (env : Environment) : Parser Definition := do
  phrase "иногда"
  discard <| optionalPhrase "(например, в теории меры)"
  phrase "удобно рассматривать так называемую"
  let (adj,noun) ← modifiedNoun env .acc
  phrase "двух множеств"
  let args ← mathList
  phrase ", которая определяется как"
  let op ← headWord env "noun" .nom
  let argOp ← headWord env "noun" .gen
  let summands ← mathList
  unless summands.length == 2 do failP "binary operation requires two arguments"
  -- The head noun 'разностей' constrains the two coordinated formula arguments.
  for s in summands do
    let (k,_) ← declaredForm s
    let some name := (notionNames.getState env).get? argOp | failP s!"undefined notion «{argOp}»"
    unless symbolName? env k == some name do
      failP s!"«{s}» is not a declared {argOp}"
  figure
  phrase "."
  let (adj',noun') ← modifiedNoun env .acc
  unless adj.lemma == adj'.lemma && noun.lemma == noun'.lemma do failP "the repeated operation name must agree"
  discard <| mathAtom
  phrase "множеств"
  let args' ← mathList
  phrase "мы будем обозначать символом"
  let (sym, shape) ← declaredForm (← mathAtom)
  let .pair a b := shape | failP "expected binary operation notation"
  unless args == [a,b] && args == args' do failP "inconsistent operation arguments"
  return { aliases := [adj.lemma ++ " " ++ noun.lemma], symbols := [sym], args := shape, body := .named op (summands.map .math) }

private def ambientDesignation (env : Environment) : Parser Definition := do
  phrase "в этом случае"
  let op ← headWord env "noun" .nom
  let rhs ← mathAtom
  let (k,args) ← declaredForm rhs
  let some name := (notionNames.getState env).get? op | failP s!"undefined notion «{op}»"
  unless symbolName? env k == some name do failP s!"«{rhs}» does not denote the operation «{op}»"
  let .pair s a := args | failP "expected a binary source expression"
  phrase "называют"
  let head ← headWord env "noun" .instr
  phrase "множества"
  unless (← mathAtom) == a do failP "complement argument differs from the operand of the difference"
  phrase "и обозначают"
  let pre ← mathAtom
  phrase "или"
  let post ← mathAtom
  unless (← readFormula pre) == .prefixOp "∁" (.var a) &&
      (← readFormula post) == .prefixOp "∁" (.var a) do
    failP "inconsistent prefix or postfix complement notation"
  return { aliases := [head], symbols := ["∁"], args, body := .math rhs, ambient := some s }

private def definition (env : Environment) : Parser Definition := do
  let spec ← if ← atPhrase "если" then conditionalDefinition env
    else if (← atPhrase "понятие") || (← atPhrase "поэтому") then appositiveDescription env
    else if ← atPhrase "иногда" then compositionDescription env
    else if ← atPhrase "в этом случае" then ambientDesignation env
    else if ((← get).drop 1).head? == some "некоторого" then restrictedNotion env
    else setOperation env
  phrase "."
  unless (← get).isEmpty do failP s!"unconsumed definition text «{String.intercalate " " (← get)}»"
  return spec

private partial def Meaning.term (e : Meaning) : CommandElabM Term := do
  match e with
  | .math s => formula s
  | .named lexeme args =>
    let some n := (notionNames.getState (← getEnv)).get? lexeme
      | throwError "undefined Russian notion «{lexeme}»"
    let xs ← args.toArray.mapM Meaning.term
    `($(mkIdent n) $xs*)
  | .mem x a => `($(← x.term) ∈ $(← a.term))
  | .ne a b => `($(← a.term) ≠ $(← b.term))
  | .implies a b => `($(← a.term) → $(← b.term))
  | .neg p => `(¬ $(← p.term))
  | .both a b => `($(← a.term) ∧ $(← b.term))
  | .either a b => `($(← a.term) ∨ $(← b.term))
  | .universal v p => `(∀ ($(mkIdent v.toName):ident : _), $(← p.term))
  | .existential v p => do
    let name := mkIdent v.toName
    let predicate ← `(fun $name => $(← p.term))
    `(Exists $predicate)
  | .comprehension v p => do
    let name := mkIdent v.toName
    `(Set.ofPred (fun $name => $(← p.term)))
  | .truth true => `(True)
  | .truth false => `(False)

private def elaborateDefinition (id : Ident) (source : String) (introduced : Option String := none) : CommandElabM Unit := do
  if let .error msg := checkSpelling (← getEnv) source then throwError "{msg}"
  let ws := (tokens source).map (fun w => if w.startsWith "$" then w else normalize w)
  let spec ← match (definition (← getEnv)).run ws with
    | .ok (s,_) => pure s
    | .error msg => throwError "{msg}"
  for sym in spec.symbols do
    let allowed := match spec.args with
      | .none => sym == "∅"
      | .family .. => ["⋃", "⋂"].contains sym
      | .pair .. =>
        if spec.prop then sym == "⊂"
        else if spec.ambient.isSome then sym == "∁"
        else ["∪", "∩", "∖", "△"].contains sym
    unless allowed do throwError "cannot bind {sym} to this kind of definition"
  if let some w := introduced then
    unless spec.aliases.any (fun a => ((a.replace "/family" "").splitOn " ").contains (normalize w)) do
      throwError "the definition does not introduce the requested word «{w}»"
  let body ← spec.body.term
  let carrier := mkIdent `Ω
  let codomain ← if spec.prop then `(Prop) else `(Set $carrier)
  let cmd ← match spec.args with
    | .none => `(def $id {$carrier : Type _} : $codomain := $body)
    | .pair a b => do
      let ta ← variableType a carrier
      let tb ← variableType b carrier
      `(def $id {$carrier : Type _} ($(mkIdent a.toName) : $ta) ($(mkIdent b.toName) : $tb) :
        $codomain := $body)
    | .family a _ => do
      let ta ← variableType a carrier
      let index := mkIdent `Ι
      `(def $id {$carrier : Type _} {$index : Type _} ($(mkIdent a.toName) : $index → $ta) :
        $codomain := $body)
  elabCommand cmd
  let n := (← getCurrNamespace) ++ id.getId
  let expectedBinders := match spec.args with | .none => 1 | .pair .. | .family .. => 3
  unless (← getConstInfo n).type.getForallArity == expectedBinders do
    throwError "definition has free parameters outside the declared notation"
  Fidelity.registerDefinition n
  for lexeme in spec.aliases do notionNames.add (lexeme,n) .local
  for sym in spec.symbols do bindSymbol sym n
  if let some v := spec.ambient then bindAmbient v

elab (name := definitionCommand) "Определение " id:ident s:str : command => elaborateDefinition id s.getString

/-- An explicit definition may introduce a lexeme inflected like an attested noun
or adjective. Subsequent analysis uses its forms in this document scope. -/
elab (name := definitionWithWordCommand) "Определение " id:ident " со_словом " lexeme:str " по_образцу " model:str s:str : command => do
  let before ← getEnv
  try
    let rs := analyze before model.getString
    let noun := rs.any (·.pos == "noun")
    let adj := rs.any (·.pos == "adj")
    if noun && !adj then introduceNoun lexeme.getString model.getString
    else if adj && !noun then introduceAdjective lexeme.getString model.getString
    else throwError "model must select an attested noun or adjective"
    elaborateDefinition id s.getString (some lexeme.getString)
  catch exception =>
    setEnv before
    throw exception

end Ochevidnost.Russian
