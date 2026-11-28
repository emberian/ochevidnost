import Ochevidnost.KourovkaRu
import Ochevidnost.Elab

/-! Russian group-theory questions. The grammar consumes the transcription, keeping
formula islands case-sensitive. Agreement uses the same case × number × gender ×
animacy cells as the set-theory frontend. Mathematical names enter scope at their
noun phrases. The two readings of a parenthesized series modifier stay paired
across «соответственно». A quantified noun phrase inside a clause («каждой
конечной группы», «$n$ системных нормализаторов») waits in a store and takes
scope over that clause in surface order. -/

set_option autoImplicit false

namespace KourovkaElab

open Lean Elab Command Ochevidnost.Morphology
open KourovkaRu

universe u v

/-! Denotations of single lemmas that Mathlib does not name. -/

/-- «гиперцентр»: the union of the upper central series. -/
def Hypercenter (G : Type u) [Group G] : Subgroup G := ⨆ k, Subgroup.upperCentralSeries G k

/-- «метабелев»: the second derived subgroup is trivial. -/
def IsMetabelian (G : Type u) [Group G] : Prop := Subgroup.derivedSeries G 2 = ⊥

/-- «силовский»: a maximal p-subgroup for some prime p. -/
def IsSylowSubgroup {G : Type u} [Group G] (S : Subgroup G) : Prop :=
  ∃ p : ℕ, p.Prime ∧ IsPGroup p S ∧ ∀ Q : Subgroup G, IsPGroup p Q → S ≤ Q → Q = S

/-- «рекурсивно перечислимый» of a set of groups. A set of groups is given to an
algorithm by finite presentations: the predicate is on the codes whose letters
are in range and whose presented group belongs to the set. -/
def ClassRE (C : ∀ (G : Type) [Group G], Prop) : Prop :=
  REPred fun c : PresentationCode =>
    (∀ w ∈ c.2, ∀ a ∈ w, a.1 < c.1) ∧ C (PresentedGroup (readWord c.1 '' {w | w ∈ c.2}))

/-- «рекурсивный» of a set of groups, on the same codes. -/
def ClassComputable (C : ∀ (G : Type) [Group G], Prop) : Prop :=
  ComputablePred fun c : PresentationCode =>
    (∀ w ∈ c.2, ∀ a ∈ w, a.1 < c.1) ∧ C (PresentedGroup (readWord c.1 '' {w | w ∈ c.2}))

private inductive SortOf where
  | group | subgroup (ambient : String) | number
  /-- `count` subgroups of `ambient`, indexed by `Fin count`. -/
  | family (count ambient : String)
  deriving BEq, Inhabited

private structure Ref where
  name : String
  sort : SortOf
  deriving Inhabited

private def Ref.id (r : Ref) : Ident := mkIdent (.mkSimple r.name)

private structure Context where
  words : List String
  refs : Array Ref := #[]
  /-- Quantified noun phrases of the open clause, outermost first: existential
  or universal, the letters bound, and their restrictions. -/
  store : Array (Bool × Array Ref × List Term) := #[]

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
   ("ряд", "ряд", "аргумент", "аргумент"),
   ("этот", "эт", "один", "одн")] ++
  (["гиперцентр", "центр", "коммутант", "нормализатор"].map
    fun l => (l, l, "аргумент", "аргумент")) ++
  (["конечный", "бесконечный", "нетривиальный", "неединичный", "счётный",
    "свободный", "нормальный", "собственный", "максимальный", "разрешимый",
    "линейный", "порождённый", "определённый", "композиционный", "главный",
    "натуральный", "нильпотентный", "системный", "представимый", "перечислимый",
    "рекурсивный"].map
    fun l => (l, (l.dropEnd 2).toString, "новый", "нов")) ++
  (["нециклический", "периодический", "силовский"].map
    fun l => (l, (l.dropEnd 2).toString, "русский", "русск"))

/-- Adjectives in -ев (абелев) have short nominatives and the full oblique endings. -/
private def possessive : List (String × String) :=
  [("", "новый"), ("а", "новая"), ("о", "новое"), ("ы", "новые")] ++
  ["ого", "ому", "ым", "ом", "ой", "ую", "ых", "ыми"].map fun e => (e, "нов" ++ e)

private def readings (env : Environment) (w : String) : List Reading := Id.run do
  let mut rs := (analyze env w).toList
  let mut candidates := models
  if w == "порядок" then candidates := ("порядок", "порядок", "аргумент", "аргумент") :: candidates
  else if w.startsWith "порядк" && w != "порядк" then
    candidates := ("порядок", "порядк", "аргумент", "аргумент") :: candidates
  else if w == "этот" then candidates := ("этот", "этот", "один", "один") :: candidates
  for (lexeme, stem, model, base) in candidates do
    if w.startsWith stem then
      for r in analyze env (base ++ (w.drop stem.length).toString) do
        if r.lemma == model && r.agr != 0 then rs := ⟨lexeme, r.pos, r.agr⟩ :: rs
  for l in ["абелев", "неабелев", "метабелев"] do
    for (ending, form) in possessive do
      if w == l ++ ending then
        for r in analyze env form do
          if r.lemma == "новый" then rs := ⟨l, r.pos, r.agr⟩ :: rs
  -- такой declines like простой, with и for ы after the velar.
  if w.startsWith "так" then
    let ending := (w.drop 3).toString
    unless ending.startsWith "ы" do
      let ending := if ending.startsWith "и" then "ы" ++ (ending.drop 1).toString else ending
      for r in analyze env ("прост" ++ ending) do
        if r.lemma == "простой" && r.agr != 0 then rs := ⟨"такой", r.pos, r.agr⟩ :: rs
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

/-- An adverb forms one modifier with the adjective or participle it governs. -/
private def adverbs : List (String × List String) :=
  [("конечно", ["порождённый", "определённый", "представимый"]),
   ("рекурсивно", ["перечислимый"])]

private def adjectives (c : Case) : P (List String × Agr) := do
  let mut mods := #[]
  let mut cells : Agr := -1
  repeat
    let adverb ← peek
    let governed := adverbs.lookup adverb
    if governed.isSome then discard pop
    let some r ← reading? (← peek) "adj" c | do
      if governed.isSome then throwError "{adverb} requires a participle"
      break
    discard pop
    if let some allowed := governed then
      unless allowed.contains r.lemma do throwError "unexpected {adverb} before {r.lemma}"
    mods := mods.push (if governed.isSome then adverb ++ " " ++ r.lemma else r.lemma)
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

/-- A count is a numeral or the letter of a number in scope. -/
private def countTerm (s : String) : Term :=
  if s.toNat?.isSome then Syntax.mkNumLit s else mkIdent (.mkSimple s)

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
        | .family n a => `(Fin $(countTerm n) → Subgroup $(mkIdent (.mkSimple a)))
        | _ => `(ℕ)
      if existential then `(∃ ($x:ident : $ty), $q) else `(∀ ($x : $ty), $q)

private def attributeProp (sort : SortOf) (x : Term) (mod : String) (bound : Option Nat := none) :
    P Term := do
  match sort, mod with
  | .number, "простой" | .group, "простой" => `(простой $x)
  | .number, "нечётный" => `(Odd $x)
  -- Russian usage: the natural numbers begin with one.
  | .number, "натуральный" => `(0 < $x)
  | .group, "счётный" => `(Countable $x)
  | .group, "конечный" => `(Finite $x)
  | .group, "бесконечный" => `(Infinite $x)
  | .group, "нетривиальный" => `(Nontrivial $x)
  | .group, "конечно порождённый" => `(Group.FG $x)
  | .group, "конечно определённый" | .group, "конечно представимый" =>
    `(Group.IsFinitelyPresented $x)
  | .group, "нильпотентный" => `(Group.IsNilpotent $x)
  | .group, "метабелев" => `(IsMetabelian $x)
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
  | .subgroup _, "силовский" => `(IsSylowSubgroup $x)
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
  -- A family has no letter in the text, so no formula can mention it.
  | .family .. => .carrier r.id none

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

/-- Run a noun phrase that binds letters and leave its quantifier in the store. -/
private def stored (existential : Bool) (act : P (Ref × List Term)) : P Ref := do
  let before := (← get).refs.size
  let (r, facts) ← act
  modify fun c => { c with store := c.store.push (existential, c.refs.extract before, facts) }
  return r

/-- Close a clause: stored quantifiers take scope in surface order, and their
letters leave the scope of the surrounding text. -/
private def closeClause (base : Nat) (body : Term) : P Term := do
  let q ← (← get).store.foldrM (init := body) fun (existential, rs, facts) q => do
    if existential then quantify true rs (← conjunction (facts ++ [q]))
    else quantify false rs (← implications facts q)
  modify fun c => { c with store := #[], refs := c.refs.extract 0 base }
  return q

private def determiners : List String := ["каждый", "любой", "некоторый", "этот"]

private def determiner? (c : Case) : P (Option Reading) := do
  let some r ← reading? (← peek) "adj" c | return none
  return if determiners.contains r.lemma then some r else none

/-- The group a functional noun or a kind of subgroups is taken in: quantified
(«каждой конечной группы»), anaphoric («этой группы») or named («группы $G$»). -/
private def groupArgument (c : Case) : P Ref := do
  let det ← determiner? c
  if det.isSome then discard pop
  let np ← nounPhrase c
  checkNumber np c .sg
  unless np.head == "группа" do throwError "expected a group, found «{np.head}»"
  let some det := det | do
    bareHead np "группа"
    let r ← resolve (← symbol)
    unless r.sort == .group do throwError "{r.name} does not denote a group"
    return r
  agreement np c det c
  if det.lemma == "этот" then
    bareHead np "группа"
    let some r := (← get).refs.toList.reverse.find? (·.sort == .group)
      | throwError "«{det.lemma}» has no antecedent group"
    return r
  stored (det.lemma == "некоторый") do
    let ([r], facts) ← introduce np c [← subjectName] | throwError "expected one group"
    return (r, facts)

private def groupFollows (c : Case) : P Bool := do
  return (← determiner? c).isSome || (← reading? (← peek) "noun" c).any (·.lemma == "группа")

/-- A kind of subgroups: the head noun with its modifiers. «Системный нормализатор»
is one term; a bare «нормализатор» would need the subgroup it normalizes. -/
private def subgroupKind (np : NP) (a : String) (x : Term) : P (List Term) := do
  plain np
  if np.prime.isSome then throwError "unexpected prime index on «{np.head}»"
  match np.head with
  | "подгруппа" => np.mods.mapM (attributeProp (.subgroup a) x ·)
  | "нормализатор" =>
    unless np.mods.contains "системный" do throwError "«нормализатор» needs its argument"
    return (← `(IsSystemNormalizer $x)) ::
      (← (np.mods.erase "системный").mapM (attributeProp (.subgroup a) x ·))
  | head => throwError "«{head}» is not a kind of subgroups"

/-- Nouns that send a group to one of its subgroups. -/
private def functions : List (String × Name) :=
  [("гиперцентр", ``Hypercenter), ("центр", ``Subgroup.center), ("коммутант", ``commutator)]

/-- The genitive plural after «пересечение». A count ($n$ or a numeral) introduces
a family of that many subgroups of the kind, existentially and with repetitions
allowed. «Всех» takes every subgroup of the kind. -/
private def intersection : P Value := do
  let w ← peek
  let count ← if w.startsWith "$" then do
      let r ← resolve (← symbol)
      unless r.sort == .number do throwError "{r.name} does not count anything"
      pure (some r.name)
    else if w.toNat?.isSome then some <$> pop
    else pure none
  let all ← if count.isSome then pure none else some <$> inflect "adj" .gen
  if let some det := all then
    unless det.lemma == "весь" do throwError "expected a count or «всех» after the intersection"
  let np ← nounPhrase .gen
  checkNumber np .gen .pl
  if let some det := all then agreement np .gen det .gen
  let owner ← if ← groupFollows .gen then groupArgument .gen else resolve (← ambient)
  let g := owner.id
  let some count := count | do
    let x := mkIdent `_member
    let kind ← conjunction (← subgroupKind np owner.name x)
    return .subgroup owner.name (← `(sInf {$x:ident : Subgroup $g | $kind}))
  let i := mkIdent `_i
  let family ← stored true do
    let s ← bindRef s!"_family{(← get).refs.size}" (.family count owner.name)
    let kinds ← subgroupKind np owner.name (← `($(s.id) $i))
    let facts ← if kinds.isEmpty then pure [] else pure [← `(∀ $i:ident, $(← conjunction kinds))]
    return (s, facts)
  return .subgroup owner.name (← `(⨅ $i:ident, $(family.id) $i))

/-- A subgroup named by a letter, by a functional noun with its group, or as an intersection. -/
private def subgroupTerm (c : Case) : P Value := do
  if (← peek).startsWith "$" then return valueOf (← resolve (← symbol))
  let np ← nounPhrase c
  bareHead np np.head
  checkNumber np c .sg
  if let some f := functions.lookup np.head then
    let g ← groupArgument .gen
    return .subgroup g.name (← `($(mkIdent f) $(g.id)))
  if np.head == "пересечение" then return ← intersection
  throwError "«{np.head}» does not name a subgroup"

/-- A clause: a formula, or «X совпадает с Y» between two subgroups of one group. -/
private def clause : P Term := do
  let w ← peek
  if w.startsWith "$" && !letter ((w.drop 1).dropEnd 1).toString then return ← comparison
  let base := (← get).refs.size
  let lhs ← subgroupTerm .nom
  expectWords ["совпадает", "с"]
  let rhs ← subgroupTerm .instr
  let (a, l) ← asSubgroup lhs
  let (b, r) ← asSubgroup rhs
  commonAmbient a b
  closeClause base (← `($l = $r))

/-- «Существует ли N [такой, что S]»: the noun phrase binds the letter, and the
agreeing «такой» adds the clause to its restrictions. -/
private def existence : P Term := do
  let plural ← accept "существуют"
  unless plural do expect "существует"
  expect "ли"
  let np ← nounPhrase .nom
  checkNumber np .nom (if plural then .pl else .sg)
  let (_, facts) ← introduce np .nom [← subjectName]
  let mut facts := facts
  if let some such ← reading? (← peek) "adj" .nom then
    if such.lemma == "такой" then
      discard pop
      agreement np .nom such .nom
      expectWords [",", "что"]
      facts := facts ++ [← clause]
  quantify true (← get).refs (← conjunction facts)

/-- «Множество» with a genitive plural: the class of the groups so described. -/
private def classOf : P Term := do
  let members ← nounPhrase .gen
  checkNumber members .gen .pl
  unless members.head == "группа" do throwError "expected a set of groups"
  let base := (← get).refs.size
  let (_, facts) ← introduce members .gen ["_member"]
  let [r] := ((← get).refs.extract base).toList | throwError "a set of groups has one parameter"
  modify fun c => { c with refs := c.refs.extract 0 base }
  let g := r.id
  `(fun ($g : Type) [Group $g] => $(← conjunction facts))

/-- «Является ли S P-ым»: the instrumental predicate agrees with the subject. -/
private def predicateQuestion : P Term := do
  expectWords ["является", "ли"]
  let subject ← nounPhrase .nom
  bareHead subject "множество"
  checkNumber subject .nom .sg
  let cls ← classOf
  let (mods, cells) ← adjectives .instr
  if mods.isEmpty then throwError "expected an instrumental predicate, found «{← peek}»"
  agreement subject .nom ⟨String.intercalate " " mods, "adj", cells⟩ .instr
  conjunction (← mods.mapM fun
    | "рекурсивно перечислимый" => `(ClassRE $cls)
    | "рекурсивный" => `(ClassComputable $cls)
    | mod => throwError "«{mod}» does not describe a set of groups")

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
    | "является" => pure (← predicateQuestion, "?")
    | "верно" =>
      expectWords ["верно", "ли", ",", "что"]
      pure (← clause, "?")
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

/-- Read every entry of the transcription. The stated count is checked against
the file, so an added or lost entry is an error here. -/
elab "русские_задачи " "всего " count:num : command => do
  let rows := entries transcription
  unless rows.length == count.getNat do
    throwError "the transcription has {rows.length} entries, not {count.getNat}"
  for (name, source) in rows do
    declareQuestion (mkIdent (.mkSimple name)) source

/-- A minimal edit of an attested input goes back through the same command
elaborator. A stale or ambiguous edit is an error. -/
elab "русский_вариант " name:ident " из " original:ident " заменив " before:str " на " after:str : command => do
  let some source := (entries transcription).lookup (original.getId.toString false)
    | throwError "unknown transcription label {original}"
  let [l, r] := source.splitOn before.getString | throwError "edit must have exactly one site"
  declareQuestion name (l ++ after.getString ++ r)

русские_задачи всего 9

русский_вариант «СредиНормальных» из «Задача_11_115» заменив "максимальной" на "максимальной нормальной"
русский_вариант «БезНечётности» из «Задача_16_63» заменив " нечётного порядка" на ""
русский_вариант «Абелевы» из «Задача_16_78» заменив "неабелевы" на "абелевы"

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

/-! 17.39 and 17.124. The first reading coincides with the hand-written one term
by term. In the second the Russian keeps «конечно представимых» as a condition
on the presented group; the hand-written statement omits it, and the comparison
is the proof that a group given by a code is finitely presented. -/

theorem «системные_iff» : «Задача_17_39».{u} ↔ «Коуровка_17_39».{u} := Iff.rfl

theorem presented_finitelyPresented (c : PresentationCode) :
    Group.IsFinitelyPresented (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) := by
  have : Finite (readWord c.1 '' {w | w ∈ c.2}) := ((List.finite_toSet c.2).image _).to_subtype
  infer_instance

theorem «перечислимость_iff» : «Задача_17_124» ↔ «Коуровка_17_124» := by
  have h (c : PresentationCode) :
      ((∀ w ∈ c.2, ∀ a ∈ w, a.1 < c.1) ∧
        Group.IsFinitelyPresented (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) ∧
        IsMetabelian (PresentedGroup (readWord c.1 '' {w | w ∈ c.2}))) ↔
      ((∀ w ∈ c.2, ∀ a ∈ w, a.1 < c.1) ∧
        Subgroup.derivedSeries (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) 2 = ⊥) :=
    and_congr_right fun _ => and_iff_right (presented_finitelyPresented c)
  exact ⟨fun hp => REPred.of_eq hp h, fun hq => REPred.of_eq hq fun c => (h c).symm⟩

/-! One-word edits of the two sentences. -/

русский_вариант «Некоторой» из «Задача_17_39» заменив "каждой" на "некоторой"
русский_вариант «Нильпотентной» из «Задача_17_39» заменив "разрешимой" на "нильпотентной"
русский_вариант «БезРазрешимости» из «Задача_17_39» заменив "конечной разрешимой" на "конечной"
русский_вариант «ПростоЧисло» из «Задача_17_39» заменив "натуральное число" на "число"
русский_вариант «ТриНормализатора» из «Задача_17_39» заменив "пересечением $n$" на "пересечением 3"
русский_вариант «АбелевыхГрупп» из «Задача_17_124» заменив "метабелевых" на "абелевых"
русский_вариант «Порождённых» из «Задача_17_124» заменив "представимых" на "порождённых"
русский_вариант «Рекурсивным» из «Задача_17_124» заменив "рекурсивно перечислимым" на "рекурсивным"

theorem «некоторой_iff» : «Некоторой».{u} ↔ ∃ n : ℕ, 0 < n ∧
    ∃ (G : Type u) (_ : Group G), Finite G ∧ Group.IsSolvable G ∧
      ∃ S : Fin n → Subgroup G, (∀ i, IsSystemNormalizer (S i)) ∧
        (⨆ k, Subgroup.upperCentralSeries G k) = ⨅ i, S i := Iff.rfl

/-- With «некоторой» the question is settled by the trivial group; with «каждой» it is open. -/
theorem «некоторой» : «Некоторой».{u} := by
  refine ⟨1, Nat.one_pos, PUnit, inferInstance, inferInstance, inferInstance,
    fun _ => ⊤, fun _ => ⟨fun _ => ⊥, fun p => ?_, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  have h : p.val = 1 := by simpa using p.property.2
  exact absurd h p.property.1.ne_one

theorem «нильпотентной_iff» : «Нильпотентной».{u} ↔ ∃ n : ℕ, 0 < n ∧
    ∀ (G : Type u) [Group G], Finite G → Group.IsNilpotent G →
      ∃ S : Fin n → Subgroup G, (∀ i, IsSystemNormalizer (S i)) ∧
        (⨆ k, Subgroup.upperCentralSeries G k) = ⨅ i, S i := Iff.rfl

theorem «без_разрешимости_iff» : «БезРазрешимости».{u} ↔ ∃ n : ℕ, 0 < n ∧
    ∀ (G : Type u) [Group G], Finite G →
      ∃ S : Fin n → Subgroup G, (∀ i, IsSystemNormalizer (S i)) ∧
        (⨆ k, Subgroup.upperCentralSeries G k) = ⨅ i, S i := Iff.rfl

/-- Dropping an adjective strengthens the universal question. -/
theorem «без_разрешимости_imp» (h : «БезРазрешимости».{u}) : «Задача_17_39».{u} :=
  let ⟨n, hn, hall⟩ := h
  ⟨n, hn, fun G _ hf _ => hall G hf⟩

/-- The positivity comes from the word «натуральное» alone. -/
theorem «просто_число_iff» : «ПростоЧисло».{u} ↔ ∃ n : ℕ, SystemBound.{u} n := Iff.rfl

theorem «три_нормализатора_iff» : «ТриНормализатора».{u} ↔ ∃ n : ℕ, 0 < n ∧ SystemBound.{u} 3 :=
  Iff.rfl

theorem «абелевых_iff» : «АбелевыхГрупп» ↔ REPred fun c : PresentationCode =>
    (∀ w ∈ c.2, ∀ a ∈ w, a.1 < c.1) ∧
    Group.IsFinitelyPresented (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) ∧
    IsMulCommutative (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) := Iff.rfl

theorem «порождённых_iff» : «Порождённых» ↔ REPred fun c : PresentationCode =>
    (∀ w ∈ c.2, ∀ a ∈ w, a.1 < c.1) ∧
    Group.FG (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) ∧
    Subgroup.derivedSeries (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) 2 = ⊥ := Iff.rfl

theorem «рекурсивным_iff» : «Рекурсивным» ↔ ComputablePred fun c : PresentationCode =>
    (∀ w ∈ c.2, ∀ a ∈ w, a.1 < c.1) ∧
    Group.IsFinitelyPresented (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) ∧
    Subgroup.derivedSeries (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) 2 = ⊥ := Iff.rfl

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

/-! Sentences outside the corpus recombine the rules of 17.39 and 17.124: other
functional nouns and kinds of subgroups, «всех» in place of a count, a named
group, a formula after «такая, что», and other classes and predicates. -/

русская_задача «ЦентрИСиловские» "Существует ли натуральное число $n$ такое, что центр каждой конечной группы совпадает с пересечением $n$ силовских подгрупп этой группы?"
example : «ЦентрИСиловские».{u} ↔ ∃ n : ℕ, 0 < n ∧ ∀ (G : Type u) [Group G], Finite G →
    ∃ S : Fin n → Subgroup G, (∀ i, IsSylowSubgroup (S i)) ∧
      Subgroup.center G = ⨅ i, S i := Iff.rfl

русская_задача «ВсеНормализаторы» "Верно ли, что гиперцентр любой конечной разрешимой группы совпадает с пересечением всех системных нормализаторов этой группы?"
example : «ВсеНормализаторы».{u} ↔ ∀ (G : Type u) [Group G], Finite G → Group.IsSolvable G →
    (⨆ k, Subgroup.upperCentralSeries G k) = sInf {S : Subgroup G | IsSystemNormalizer S} :=
  Iff.rfl

русская_задача «КоммутантИЦентр» "Существует ли конечная нильпотентная группа $G$ такая, что коммутант группы $G$ совпадает с пересечением 2 собственных нормальных подгрупп?"
example : «КоммутантИЦентр».{u} ↔ ∃ (G : Type u) (_ : Group G),
    Finite G ∧ Group.IsNilpotent G ∧ ∃ S : Fin 2 → Subgroup G,
      (∀ i, S i ≠ ⊤ ∧ (S i).Normal) ∧ commutator G = ⨅ i, S i := Iff.rfl

русская_задача «ТакаяЧто» "Существует ли конечная группа $G$ такая, что $|\\operatorname{Aut}G|=|G|$?"
example : «ТакаяЧто».{u} ↔ ∃ (G : Type u) (_ : Group G),
    Finite G ∧ Nat.card (MulAut G) = Nat.card G := Iff.rfl

русская_задача «РекурсивныеНильпотентные» "Является ли множество конечно порождённых нильпотентных групп без инволюций рекурсивным?"
example : «РекурсивныеНильпотентные» ↔ ComputablePred fun c : PresentationCode =>
    (∀ w ∈ c.2, ∀ a ∈ w, a.1 < c.1) ∧
    Group.FG (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) ∧
    Group.IsNilpotent (PresentedGroup (readWord c.1 '' {w | w ∈ c.2})) ∧
    ∀ x : PresentedGroup (readWord c.1 '' {w | w ∈ c.2}), ¬ orderOf x = 2 := Iff.rfl

/-- error: «такой» disagrees with «группа» -/
#guard_msgs in
русская_задача «ТакоеГруппа» "Существует ли конечная группа $G$ такое, что $|G|=|G|$?"

/-- error: «этот» has no antecedent group -/
#guard_msgs in
русская_задача «БезАнтецедента» "Верно ли, что центр этой группы совпадает с пересечением 2 подгрупп этой группы?"

/-- error: «рекурсивно перечислимый» disagrees with «множество» -/
#guard_msgs in
русская_задача «Несогласованное_сказуемое» "Является ли множество абелевых групп рекурсивно перечислимой?"

/-- error: «нормализатор» needs its argument -/
#guard_msgs in
русская_задача «ПростоНормализаторы» "Верно ли, что центр каждой конечной группы совпадает с пересечением 2 нормализаторов этой группы?"

/-- error: number disagreement on «нормализатор» -/
#guard_msgs in
русская_задача «ОдинНормализатор» "Верно ли, что центр каждой конечной группы совпадает с пересечением 2 системного нормализатора этой группы?"

/-- error: modifiers disagree with «группа» -/
#guard_msgs in
русская_задача «Несогласованное» "Существует ли простое группа?"

/-- error: unbound mathematical letter H -/
#guard_msgs in
русская_задача «Несвязанное» "Существует ли конечная группа $G$, для которой $|Aut H|=|G|$?"

end Examples
end KourovkaElab
