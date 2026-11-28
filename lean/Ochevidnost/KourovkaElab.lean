import Ochevidnost.KourovkaRu
import Ochevidnost.Elab

/-! Russian group-theory questions. The grammar consumes the transcription, keeping
formula islands case-sensitive. Agreement uses the same case × number × gender ×
animacy cells as the set-theory frontend. Mathematical names enter scope at their
noun phrases. The two readings of a parenthesized series modifier stay paired
across «соответственно». -/

set_option autoImplicit false

namespace KourovkaElab

open Lean Elab Command Ochevidnost.Morphology
open KourovkaRu

private inductive SortOf where
  | group | subgroup (ambient : String) | number
  deriving BEq, Inhabited

private structure Ref where
  name : String
  sort : SortOf
  deriving Inhabited

private def Ref.id (r : Ref) : Ident := mkIdent (.mkSimple r.name)

private structure Context where
  words : List String
  refs : Array Ref := #[]

private abbrev P := StateT Context CommandElabM

private def peek : P String := return (← get).words.headD ""

private def pop : P String := do
  let w :: ws := (← get).words | throwError "unexpected end of Russian text"
  modify fun s => { s with words := ws }
  return w

private def accept (w : String) : P Bool := do
  if (← peek) != w then return false
  discard pop
  return true

private def expect (w : String) : P Unit := do
  unless ← accept w do throwError "expected «{w}», found «{← peek}»"

private def expectWords (ws : List String) : P Unit := ws.forM expect

private def nextIs (ws : List String) : P Bool := return (← get).words.take ws.length == ws

private def proseTokens (s : String) : List String :=
  (Ochevidnost.Russian.tokens s).flatMap fun w =>
    if w.startsWith "$" then [w]
    else if w.endsWith "?" && w != "?" then [normalize (w.dropEnd 1).toString, "?"]
    else [normalize w]

private def formulaText : P String := do
  let w ← pop
  unless w.startsWith "$" && w.endsWith "$" && w.length > 2 do
    throwError "expected a delimited formula, found «{w}»"
  return ((w.drop 1).dropEnd 1).toString.trimAscii.toString

private def letter (s : String) : Bool := s.length == 1 && s.toList.all Char.isAlpha

private def symbol : P String := do
  let s ← formulaText
  unless letter s do throwError "expected a mathematical letter, found «{s}»"
  return s

private def ref? (s : String) : P (Option Ref) := return (← get).refs.find? (·.name == s)

private def resolve (s : String) : P Ref := do
  let some r ← ref? s | throwError "unbound mathematical letter {s}"
  return r

private def bindRef (s : String) (k : SortOf) : P Ref := do
  if (← ref? s).isSome then throwError "duplicate mathematical binder {s}"
  let r := ⟨s, k⟩
  modify fun c => { c with refs := c.refs.push r }
  return r

private def ambient : P String := do
  let [r] := (← get).refs.toList.filter (·.sort == .group)
    | throwError "a subgroup needs an unambiguous ambient group"
  return r.name

/-- Extend the attested paradigms for the mathematical domain. A stem licenses
only endings with an actual reading of its model. For example, the genitive
of порядок has the oblique stem порядк-. -/
private def models : List (String × String × String × String) :=
  [("подгруппа", "подгрупп", "группа", "групп"),
   ("инволюция", "инволюци", "станция", "станци"),
   ("автоморфизм", "автоморфизм", "аргумент", "аргумент"),
   ("ряд", "ряд", "аргумент", "аргумент")] ++
  (["конечный", "бесконечный", "нетривиальный", "неединичный", "счётный",
    "свободный", "нормальный", "собственный", "максимальный", "разрешимый",
    "линейный", "порождённый", "определённый", "композиционный", "главный"].map
    fun l => (l, (l.dropEnd 2).toString, "новый", "нов")) ++
  (["нециклический", "периодический"].map
    fun l => (l, (l.dropEnd 2).toString, "русский", "русск"))

private def readings (env : Environment) (w : String) : List Reading := Id.run do
  let mut rs := (analyze env w).toList
  let mut candidates := models
  if w == "порядок" then candidates := ("порядок", "порядок", "аргумент", "аргумент") :: candidates
  else if w.startsWith "порядк" && w != "порядк" then
    candidates := ("порядок", "порядк", "аргумент", "аргумент") :: candidates
  for (lexeme, stem, model, base) in candidates do
    if w.startsWith stem then
      for r in analyze env (base ++ (w.drop stem.length).toString) do
        if r.lemma == model && r.agr != 0 then rs := ⟨lexeme, r.pos, r.agr⟩ :: rs
  for l in ["абелев", "неабелев"] do
    for (ending, form) in [("", "новый"), ("а", "новая"), ("о", "новое"), ("ы", "новые")] do
      if w == l ++ ending then
        for r in analyze env form do
          if r.lemma == "новый" then rs := ⟨l, r.pos, r.agr⟩ :: rs
  return rs

private def reading? (w pos : String) (c : Case) : P (Option Reading) := do
  let rs := (readings (← getEnv) w).filter fun r => r.pos == pos && hasCase r.agr c
  match (rs.map (·.lemma)).eraseDups with
  | [] => return none
  | [lexeme] => return some ⟨lexeme, pos, rs.foldl (fun a r => a ||| r.agr) 0⟩
  | _ => throwError "ambiguous {pos} «{w}»"

private def inflect (pos : String) (c : Case) : P Reading := do
  let w ← pop
  let some r ← reading? w pos c | throwError "expected {pos} ({repr c}), found «{w}»"
  return r

private def adjectives (c : Case) : P (List String × Agr) := do
  let mut mods := #[]
  let mut cells : Agr := -1
  repeat
    let finiteAdv ← accept "конечно"
    let some r ← reading? (← peek) "adj" c | do
      if finiteAdv then throwError "конечно requires a participle"
      break
    discard pop
    if finiteAdv && !(["порождённый", "определённый"].contains r.lemma) then
      throwError "unexpected конечно before {r.lemma}"
    mods := mods.push (if finiteAdv then "конечно " ++ r.lemma else r.lemma)
    cells := cells &&& r.agr
  return (mods.toList, cells)

private structure NP where
  head : String
  mods : List String
  agr : Agr
  alternative : Option (List String) := none
  respective : Bool := false
  prime : Option String := none
  within : Option String := none
  deriving Inhabited

private def nounPhrase (c : Case) : P NP := do
  let (mods, cells) ← adjectives c
  let mut cells := cells
  let mut alternative := none
  let mut respective := false
  if ← accept "(" then
    respective ← accept "соответственно"
    if respective then expect ","
    let (ms, agr) ← adjectives c
    if mods.isEmpty || ms.isEmpty then throwError "missing alternative modifier"
    alternative := some ms
    cells := cells &&& agr
    expect ")"
  let within ← if ← accept "в" then some <$> symbol else pure none
  let prime ← if (← peek).startsWith "$" then some <$> symbol else pure none
  if prime.isSome then
    let w ← pop
    unless w.startsWith "-" do throwError "expected the hyphen in a prime-indexed noun"
    modify fun s => { s with words := (w.drop 1).toString :: s.words }
  let head ← inflect "noun" c
  let agr := cells &&& head.agr
  unless hasCase agr c do throwError "modifiers disagree with «{head.lemma}»"
  if prime.isSome && head.lemma != "группа" then throwError "expected a group after the prime index"
  return ⟨head.lemma, mods, agr, alternative, respective, prime, within⟩

private def plain (np : NP) : P Unit := do
  if np.alternative.isSome || np.within.isSome then throwError "unexpected qualifier on {np.head}"

private def bareHead (np : NP) (head : String) : P Unit := do
  plain np
  unless np.head == head && np.mods.isEmpty && np.prime.isNone do throwError "expected bare «{head}»"

private def checkNumber (np : NP) (c : Case) (n : Number) : P Unit := do
  unless [Gender.masc, .fem, .neut].any (fun g => np.agr &&& cell c n g .inanimate != 0) do
    throwError "number disagreement on «{np.head}»"

private def conjunction : List Term → P Term
  | [] => `(True)
  | [p] => pure p
  | p :: ps => do `($p ∧ $(← conjunction ps))

private def implications (ps : List Term) (q : Term) : P Term :=
  ps.foldrM (fun p body => `($p → $body)) q

private def groupU : Ident := mkIdent `uGroup
private def fieldV : Ident := mkIdent `vField

private def quantify (existential : Bool) (rs : Array Ref) (body : Term) : P Term :=
  rs.foldrM (init := body) fun r q => do
    let x := r.id
    match r.sort with
    | .group =>
      if existential then `(∃ ($x:ident : Type $groupU:level) (_ : Group $x), $q)
      else `(∀ ($x : Type $groupU:level) [Group $x], $q)
    | k =>
      let ty ← match k with
        | .subgroup a => `(Subgroup $(mkIdent (.mkSimple a)))
        | _ => `(ℕ)
      if existential then `(∃ ($x:ident : $ty), $q) else `(∀ ($x : $ty), $q)

private def attributeProp (sort : SortOf) (x : Term) (mod : String) (bound : Option Nat := none) :
    P Term := do
  match sort, mod with
  | .number, "простой" | .group, "простой" => `(простой $x)
  | .number, "нечётный" => `(Odd $x)
  | .group, "счётный" => `(Countable $x)
  | .group, "конечный" => `(Finite $x)
  | .group, "бесконечный" => `(Infinite $x)
  | .group, "нетривиальный" => `(Nontrivial $x)
  | .group, "конечно порождённый" => `(Group.FG $x)
  | .group, "конечно определённый" => `(Group.IsFinitelyPresented $x)
  | .group, "периодический" => `(IsMulTorsion $x)
  | .group, "свободный" => `(IsFreeGroup $x)
  | .group, "нециклический" => `(¬ IsCyclic $x)
  | .group, "абелев" => `(IsMulCommutative $x)
  | .group, "неабелев" => `(¬ IsMulCommutative $x)
  | .group, "линейный" => `(IsLinearGroup.{$groupU:level, $fieldV:level} $x)
  | .group, "разрешимый" =>
    if let some n := bound then `(Subgroup.derivedSeries $x $(Syntax.mkNumLit (toString n)) = ⊥)
    else `(Group.IsSolvable $x)
  | .subgroup _, "нормальный" => `(Subgroup.Normal $x)
  | .subgroup _, "неединичный" | .subgroup _, "нетривиальный" => `($x ≠ ⊥)
  | .subgroup _, "собственный" => `($x ≠ ⊤)
  | _, _ => throwError "modifier «{mod}» does not describe {x}"

/- Typed denotations of formula islands. A carrier denotes its top subgroup in
a commutator, but its type between cardinality bars. A product remembers both
ordered factors and their common ambient group. -/
private inductive Value where
  | carrier (term : Term) (ambient : Option String)
  | subgroup (ambient : String) (term : Term)
  | number (term : Term)
  | product (ambient : String) (left right : Term)
  deriving Inhabited

private def asCarrier : Value → P Term
  | .carrier t _ | .subgroup _ t => pure t
  | _ => throwError "expected a group carrier"

private def asSubgroup : Value → P (String × Term)
  | .subgroup a t => pure (a, t)
  | .carrier t (some a) => do return (a, ← `((⊤ : Subgroup $t)))
  | _ => throwError "expected a subgroup of a named group"

private def valueOf (r : Ref) : Value := match r.sort with
  | .group => .carrier r.id (some r.name)
  | .subgroup a => .subgroup a r.id
  | .number => .number r.id

private def commonAmbient (a b : String) : P Unit := do
  unless a == b do throwError "incompatible ambient groups {a} and {b}"

private def mathTokens (s : String) : List String := Id.run do
  let mut out := #[]
  let mut word := ""
  for c in s.toList do
    if c.isAlpha then word := word.push c
    else
      if !word.isEmpty then out := out.push word
      word := ""
      if !c.isWhitespace then out := out.push c.toString
  if !word.isEmpty then out := out.push word
  return out.toList.flatMap fun w =>
    if w.toList.all Char.isUpper then w.toList.map Char.toString else [w]

private partial def mathAtom : P Value := do
  let mut w ← pop
  if w == "\\" then
    expectWords ["operatorname", "{"]
    w ← pop
    expect "}"
  match w with
  | "Aut" => return .carrier (← `(MulAut $(← asCarrier (← mathAtom)))) none
  | "|" =>
    let t ← asCarrier (← mathAtom)
    expect "|"
    return .number (← `(Nat.card $t))
  | "[" =>
    let (a, l) ← asSubgroup (← mathAtom)
    expect ","
    let (b, r) ← asSubgroup (← mathAtom)
    expect "]"
    commonAmbient a b
    return .subgroup a (← `(⁅$l, $r⁆))
  | _ => return valueOf (← resolve w)

private def mathSide : P Value := do
  let lhs ← mathAtom
  if letter (← peek) then
    let (a, l) ← asSubgroup lhs
    let (b, r) ← asSubgroup (← mathAtom)
    commonAmbient a b
    return .product a l r
  return lhs

private def comparison : P Term := do
  let input ← formulaText
  let resumeAt := (← get).words
  modify fun c => { c with words := mathTokens input }
  let lhs ← mathSide
  let op ← pop
  let rhs ← mathSide
  unless (← get).words.isEmpty do throwError "trailing input in formula {input}"
  modify fun c => { c with words := resumeAt }
  match lhs, op, rhs with
  | .number l, "=", .number r => `($l = $r)
  | .number l, "<", .number r => `($l < $r)
  | .carrier _ (some a), "=", .product b l r => do
    commonAmbient a b
    `(Factors $l $r)
  | l, "<", r =>
    let (a, x) ← asSubgroup l
    let (b, y) ← asSubgroup r
    commonAmbient a b
    `($x < $y)
  | _, _, _ => throwError "ill-typed comparison in {input}"

/-- A series adjective classifies the links of the series on each subject.
Conjoined subjects distribute over the same reading of the object. -/
private def series (subjects : List Ref) (inPremise : Bool) : P (List (List Term)) := do
  let np ← nounPhrase .instr
  unless np.head == "ряд" && np.within.isNone && np.prime.isNone do
    throwError "обладать expects an instrumental series description"
  if np.respective && !inPremise then throwError "соответственно needs a preceding alternative"
  (np.mods :: np.alternative.toList).mapM fun mods => do
    subjects.mapM fun r => do
      let t ← asCarrier (valueOf r)
      match mods with
      | ["композиционный"] => `(HasCompositionSeries $t)
      | ["главный"] => `(HasPrincipalSeries $t)
      | _ => throwError "unknown series description {mods}"

private def names : P (List String) := do
  let mut out := #[← symbol]
  while ← accept "и" do out := out.push (← symbol)
  return out.toList

private def seriesQuestion : P Term := do
  let plural ← accept "будут"
  unless plural do expect "будет"
  expect "ли"
  let subjects ← names
  unless plural == (subjects.length > 1) do throwError "number disagreement with будет/будут"
  expect "обладать"
  let conclusions ← series (← subjects.mapM resolve) false
  expectWords [",", "если"]
  let factors ← names
  expect (if factors.length > 1 then "обладают" else "обладает")
  let premises ← series (← factors.mapM resolve) true
  unless premises.length == conclusions.length do throwError "unpaired series alternatives"
  conjunction (← (premises.zip conclusions).mapM fun (ps, qs) => do implications ps (← conjunction qs))

/-- In the instrumental predicate, максимальный ranges over subgroups satisfying
the *other* modifiers of the noun. The unrestricted lattice has IsCoatom. -/
private def classifiedAs (r : Ref) (np : NP) : P Term := do
  let .subgroup a := r.sort | throwError "expected a subgroup subject"
  unless np.head == "подгруппа" && np.alternative.isNone do throwError "expected a subgroup predicate"
  if let some g := np.within then commonAmbient a g
  let mods := np.mods.erase "максимальный"
  let properties (s : Ref) := mods.mapM (attributeProp s.sort s.id ·)
  let ps ← properties r
  if !np.mods.contains "максимальный" then return ← conjunction ps
  let n := r.id
  if ps.isEmpty then return ← `(IsCoatom $n)
  let other : Ref := ⟨"_larger", .subgroup a⟩
  let m := other.id
  let ty := mkIdent (.mkSimple a)
  let all ← implications (← properties other) (← `($n < $m → $m = ⊤))
  conjunction (ps ++ [← `($n ≠ ⊤), ← `(∀ ($m : Subgroup $ty), $all)])

private def condition : P Term := do
  let r ← resolve (← symbol)
  let neg ← accept "не"
  expect "является"
  let p ← classifiedAs r (← nounPhrase .instr)
  if neg then `(¬ $p) else pure p

private def orderModifiers (group : Ref) : P (List Term) := do
  let np ← nounPhrase .gen
  plain np
  unless np.head == "порядок" && !np.mods.isEmpty do
    throwError "expected a qualified order in the genitive"
  let t ← asCarrier (valueOf group)
  let order ← `(порядок $t)
  np.mods.mapM (attributeProp .number order ·)

private def agreement (np : NP) (c : Case) (r : Reading) (rc : Case) : P Unit := do
  -- Move the two case slices onto the same number/gender/animacy coordinates.
  let lhs := np.agr >>> (12 * c.ctorIdx)
  let rhs := r.agr >>> (12 * rc.ctorIdx)
  if lhs &&& rhs &&& 0xfff == 0 then throwError "«{r.lemma}» disagrees with «{np.head}»"

private def degreeBound (np : NP) : P (Option Nat) := do
  unless ← accept "(" do return none
  unless np.mods.contains "разрешимый" do throwError "derived length qualifies a solvable group"
  expectWords ["ступени", "разрешимости", "не", "больше"]
  let w ← pop
  let some n := w.toNat? | throwError "expected a natural bound on derived length"
  expect ")"
  return some n

private def withoutObject (r : Ref) : P Term := do
  let obj ← nounPhrase .gen
  plain obj
  let t ← asCarrier (valueOf r)
  let x := mkIdent `_object
  let (ty, facts) ← match obj.head with
    | "подгруппа" => do
      let ps ← obj.mods.mapM (attributeProp (.subgroup r.name) x ·)
      pure (← `(Subgroup $t), ps)
    | "инволюция" | "автоморфизм" => do
      let ps ← obj.mods.mapM fun mod => do
        unless mod == "неединичный" do throwError "unknown element modifier «{mod}»"
        `($x ≠ 1)
      if obj.head == "инволюция" then pure (t, (← `(orderOf $x = 2)) :: ps)
      else pure (← `(MulAut $t), ps)
    | _ => throwError "unsupported complement of без: {obj.head}"
  `(∀ ($x : $ty), ¬ $(← conjunction facts))

/-- Introduce the prime parameter before the carrier of a p-group. For a prime
already in scope the noun contributes the primality guard to this phrase. -/
private def introduce (np : NP) (c : Case) (ns : List String) :
    P (List Ref × List Term) := do
  plain np
  let mut ps := #[]
  let mut prime := none
  if let some s := np.prime then
    let p ← match ← ref? s with
      | some p => pure p
      | none => bindRef s .number
    unless p.sort == .number do throwError "a p-group index must denote a number"
    ps := ps.push (← attributeProp p.sort p.id "простой")
    prime := some p
  let sort ← match np.head with
    | "группа" => pure SortOf.group
    | "число" => pure SortOf.number
    | "подгруппа" => do
      if (← reading? (← peek) "noun" .gen).any (·.lemma == "группа") then
        bareHead (← nounPhrase .gen) "группа"
        let g ← symbol
        if let some existing ← ref? g then
          unless existing.sort == .group do throwError "{g} does not denote a group"
        else discard <| bindRef g .group
        pure (.subgroup g)
      else pure (.subgroup (← ambient))
    | _ => throwError "cannot quantify over «{np.head}»"
  let bound ← degreeBound np
  let rs ← ns.mapM (bindRef · sort)
  for r in rs do
    if let some p := prime then ps := ps.push (← `(IsPGroup $(p.id) $(r.id)))
    for m in np.mods do ps := ps.push (← attributeProp r.sort r.id m bound)
  if ← accept "без" then
    let [r] := rs | throwError "ambiguous subject of без"
    ps := ps.push (← withoutObject r)
  if (← reading? (← peek) "adj" .gen).isSome ||
      (← reading? (← peek) "noun" .gen).any (·.lemma == "порядок") then
    let [r] := rs | throwError "ambiguous subject of the order modifier"
    for p in ← orderModifiers r do ps := ps.push p
  if ← nextIs [",", "для"] then
    expectWords [",", "для"]
    let rel ← inflect "adj" .gen
    unless rel.lemma == "который" do throwError "expected a relative pronoun"
    agreement np c rel .gen
    ps := ps.push (← comparison)
  if (← peek) == "," then
    let ws := (← get).words
    if (← reading? (ws[1]?.getD "") "adj" c).any (·.lemma == "содержащий") then
      expect ","
      agreement np c (← inflect "adj" c) c
      let obj ← resolve (← symbol)
      let (a, inner) ← asSubgroup (valueOf obj)
      for s in rs do
        let (b, outer) ← asSubgroup (valueOf s)
        commonAmbient a b
        ps := ps.push (← `($inner ≤ $outer))
  return (rs, ps.toList)

private def subjectName : P String := do
  if (← peek).startsWith "$" then symbol else return s!"_subject{(← get).refs.size}"

private def existence : P Term := do
  let plural ← accept "существуют"
  unless plural do expect "существует"
  expect "ли"
  let np ← nounPhrase .nom
  checkNumber np .nom (if plural then .pl else .sg)
  let (_, facts) ← introduce np .nom [← subjectName]
  quantify true (← get).refs (← conjunction facts)

private def action : P Term := do
  let det ← inflect "adj" .nom
  unless det.lemma == "каждый" do throwError "expected a universal determiner"
  let np ← nounPhrase .nom
  agreement np .nom det .nom
  checkNumber np .nom .sg
  let ([actor], assumptions) ← introduce np .nom [← subjectName]
    | throwError "expected one actor"
  let outer := (← get).refs
  expectWords ["может", "точно", "действовать", "как"]
  bareHead (← nounPhrase .nom) "группа"
  let aut ← nounPhrase .gen
  bareHead aut "автоморфизм"
  checkNumber aut .gen .pl
  let obj ← nounPhrase .gen
  let ([target], facts) ← introduce obj .gen [← subjectName]
    | throwError "expected one action target"
  let a ← asCarrier (valueOf actor)
  let t ← asCarrier (valueOf target)
  let q ← conjunction (facts ++ [← `(FaithfulAutomorphisms $a $t)])
  let q ← quantify true ((← get).refs.extract outer.size) q
  quantify false outer (← implications assumptions q)

private def supposition : P Term := do
  expect "пусть"
  let mut assumptions := #[]
  repeat
    let ns ← names
    expect "—"
    let possessive ← accept "ее" <||> accept "её"
    let owner ← if possessive then some <$> ambient else pure none
    let np ← nounPhrase .nom
    checkNumber np .nom (if ns.length > 1 then .pl else .sg)
    let (subjects, facts) ← introduce np .nom ns
    if let some a := owner then
      unless subjects.all (·.sort == .subgroup a) do throwError "unresolved possessive ее"
    assumptions := assumptions ++ facts.toArray
    if ← accept "и" then assumptions := assumptions.push (← comparison)
    if ← accept "." then break
    expect ","
    discard <| accept "а"
  let q ← if ← accept "верно" then do
    expectWords ["ли", ",", "что"]
    let q ← comparison
    if ← accept "," then
      expect "если"
      pure (← implications [← condition] q)
    else pure q
  else seriesQuestion
  quantify false (← get).refs (← implications assumptions.toList q)

private def sentence : P Term := do
  if ← accept "доказать" then expectWords [",", "что"]
  let (q, stop) ← match ← peek with
    | "существует" | "существуют" => pure (← existence, "?")
    | "пусть" => pure (← supposition, "?")
    | _ => pure (← action, ".")
  expect stop
  unless (← get).words.isEmpty do throwError "trailing Russian text at «{← peek}»"
  return q

private def declareQuestion (name : Ident) (source : String) : CommandElabM Unit := do
  let (q, _) ← sentence.run { words := proseTokens source }
  withScope (fun s => { s with levelNames := fieldV.getId :: groupU.getId :: s.levelNames }) do
    elabCommand (← `(command| def $name : Prop := $q))

/-- Elaborate a new question directly from a Russian string literal. -/
elab "русская_задача " name:ident source:str : command =>
  declareQuestion name source.getString

/-- The printed label supplies only a declaration name. Sentence parsing starts
after the label and receives neither the name nor the number. -/
private def entries (text : String) : List (String × String) := Id.run do
  let mut rows := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then continue
    let title :: number :: body := line.splitOn " " | continue
    let name := title ++ "_" ++ ((number.dropEnd 1).toString.replace "." "_")
    rows := rows.push (name, String.intercalate " " body)
  return rows.toList

private def transcription := include_str "../../texts/kourovka_sharp_ru.och"

/-- Read the requested prefix of the transcription. The remaining entries
introduce further group-theoretic vocabulary. -/
elab "русские_задачи " "первые " count:num : command => do
  let rows := entries transcription
  if rows.length < count.getNat then throwError "too few entries in the transcription"
  for (name, source) in rows.take count.getNat do
    declareQuestion (mkIdent (.mkSimple name)) source

/-- A minimal edit of an attested input goes back through the same command
elaborator. A stale or ambiguous edit is an error. -/
elab "русский_вариант " name:ident " из " original:ident " заменив " before:str " на " after:str : command => do
  let some source := (entries transcription).lookup (original.getId.toString false)
    | throwError "unknown transcription label {original}"
  let [l, r] := source.splitOn before.getString | throwError "edit must have exactly one site"
  declareQuestion name (l ++ after.getString ++ r)

русские_задачи первые 7

русский_вариант «СредиНормальных» из «Задача_11_115» заменив "максимальной" на "максимальной нормальной"
русский_вариант «БезНечётности» из «Задача_16_63» заменив " нечётного порядка" на ""
русский_вариант «Абелевы» из «Задача_16_78» заменив "неабелевы" на "абелевы"

universe u v

theorem «действие_iff» : «Задача_5_39».{u} ↔ «Коуровка_5_39».{u} := Iff.rfl
theorem «следствие_iff» : «Следствие_5_39».{u} ↔ «Коуровка_5_39_разрешимая».{u} := Iff.rfl
theorem «периодические_iff» : «Задача_8_52».{u} ↔ «Коуровка_8_52».{u} := Iff.rfl
theorem «ряды_iff» : «Задача_16_30».{u} ↔ «Коуровка_16_30».{u} := Iff.rfl
theorem «линейные_iff» : «Задача_16_78».{u,v} ↔ «Коуровка_16_78».{u,v} := Iff.rfl

theorem «коммутаторы_iff» : «Задача_11_115».{u} ↔ «Коуровка_11_115».{u} := by
  unfold «Задача_11_115» «Коуровка_11_115» ShaptalaHypotheses
  simp only [and_imp]
  exact forall_congr' fun X => forall_congr' fun _ => forall_congr' fun N =>
    forall_congr' fun T => by tauto

theorem «нормальная_iff» : «СредиНормальных».{u} ↔
    ∀ (X : Type u) [Group X] (N T : Subgroup X), IsFreeGroup X ∧ ¬ IsCyclic X ∧
      N.Normal ∧ N ≠ ⊥ ∧ T ≠ ⊤ ∧ N ≤ T ∧
      ¬ (N.Normal ∧ N ≠ ⊤ ∧ ∀ M : Subgroup X, M.Normal → N < M → M = ⊤) →
      ⁅T, N⁆ < ⁅(⊤ : Subgroup X), N⁆ := by
  unfold «СредиНормальных»
  simp only [and_imp]
  exact forall_congr' fun X => forall_congr' fun _ => forall_congr' fun N =>
    forall_congr' fun T => by tauto

theorem «порядки_iff» : «Задача_16_63».{u} ↔ «Коуровка_16_63».{u} := by
  simp only [«Задача_16_63», «Коуровка_16_63», and_left_comm]

theorem «без_нечётности_iff» : «БезНечётности».{u} ↔
    ∃ (p : ℕ) (G : Type u) (_ : Group G), p.Prime ∧ IsPGroup p G ∧
      Nontrivial G ∧ Finite G ∧ Nat.card (MulAut G) = Nat.card G := Iff.rfl

theorem «без_нечётности» : «БезНечётности».{0} := by
  obtain ⟨hp, hG, hf, hn, _, he⟩ := «Коуровка_16_63_false_without_odd»
  exact ⟨2, Eight, inferInstance, hp, hG, hn, hf, he⟩

theorem «абелевы_iff» : «Абелевы».{u,v} ↔ ∃ (G : Type u) (_ : Group G),
    IsLinearGroup.{u,v} G ∧ IsMulCommutative G ∧ IsSimpleGroup G ∧
    ∀ x : G, orderOf x ≠ 2 := Iff.rfl

theorem «абелевы» : «Абелевы».{0,0} :=
  ⟨C₃, inferInstance, «Коуровка_16_78_false_without_nonabelian»⟩

/-! Independent inputs exercise head selection and combine the product and
commutator frames with fresh letters and reversed factors. -/
namespace Examples

русская_задача «ПростоеЧисло» "Существует ли простое число $q$?"
example : «ПростоеЧисло» ↔ ∃ q : ℕ, q.Prime := Iff.rfl

русская_задача «ПростойПорядок» "Существуют ли простые группы простого порядка?"
example : «ПростойПорядок».{u} ↔
    ∃ (G : Type u) (_ : Group G), IsSimpleGroup G ∧ (Nat.card G).Prime := Iff.rfl

русская_задача «БезПодгрупп» "Существуют ли группы без неединичных нормальных подгрупп?"
example : «БезПодгрупп».{u} ↔ ∃ (G : Type u) (_ : Group G),
    ∀ N : Subgroup G, ¬ (N ≠ ⊥ ∧ N.Normal) := Iff.rfl

русская_задача «Произведение» "Пусть $U$ и $V$ — подгруппы группы $K$ и $K=VU$. Верно ли, что $[U,V]<[K,V]$?"
example : «Произведение».{u} ↔ ∀ (K : Type u) [Group K] (U V : Subgroup K),
    Factors V U → ⁅U, V⁆ < ⁅(⊤ : Subgroup K), V⁆ := Iff.rfl

/-- error: modifiers disagree with «группа» -/
#guard_msgs in
русская_задача «Несогласованное» "Существует ли простое группа?"

/-- error: unbound mathematical letter H -/
#guard_msgs in
русская_задача «Несвязанное» "Существует ли конечная группа $G$, для которой $|Aut H|=|G|$?"

end Examples
end KourovkaElab
