import Lean
import Ochevidnost.MorphologyData

/-! Russian lexical readings and scoped word introductions.

A set bit denotes one complete case × number × gender × animacy tuple.
Intersection therefore preserves correlations even for syncretic forms.
Words attested only as glosses have no agreement evidence. A missing word
has no reading. A definition can extend this index locally by naming an
attested inflectional model for a newly introduced word.
-/
namespace Ochevidnost.Morphology
open Lean Elab Command

inductive Case where | nom | gen | dat | acc | instr | prep
  deriving Repr, BEq, DecidableEq
inductive Number where | sg | pl
  deriving Repr, BEq, DecidableEq
inductive Gender where | masc | fem | neut
  deriving Repr, BEq, DecidableEq
inductive Animacy where | inanimate | animate
  deriving Repr, BEq, DecidableEq

abbrev Agr := BitVec 72

def cell (c : Case) (n : Number) (g : Gender) (a : Animacy) : Agr :=
  (1 : Agr) <<< (((c.ctorIdx * 2 + n.ctorIdx) * 3 + g.ctorIdx) * 2 + a.ctorIdx)

def hasCase (agr : Agr) (c : Case) : Bool :=
  agr &&& ((0xfff : Agr) <<< (c.ctorIdx * 12)) != 0

structure Reading where
  lemma : String
  pos : String
  agr : Agr
  deriving Repr, BEq, Inhabited

/-- Ignore stress and capitalization. Preserve the orthographic letter ё. -/
def normalize (word : String) : String :=
  let lower := word.map fun c =>
    if c == 'Ё' then 'ё'
    else if 'А' ≤ c && c ≤ 'Я' then Char.ofNat (c.toNat + 32)
    else c.toLower
  ((lower.replace "́" "").replace "ё" "ё").replace "й" "й"

private abbrev Index := Std.HashMap String (Array Reading)

private def insertReading (idx : Index) (form : String) (r : Reading) : Index :=
  idx.alter form fun hits => some ((hits.getD #[]).push r)

private def unpack (entry : String) : String × Agr :=
  match entry.splitOn ":" with
  | [form] => (form, 0)
  | [form, idx] => (form, Data.masks[idx.toNat!]!)
  | _ => panic! "invalid generated Drussky entry"

private def dictionary : Index := Id.run do
  let mut index : Index := {}
  for row in Data.rows.splitOn "\n" do
    let lemma :: pos :: entries := row.splitOn " " | panic! "invalid generated Drussky row"
    for entry in entries do
      let (form, agr) := unpack entry
      index := insertReading index form ⟨lemma, pos, agr⟩
  return index

private initialize localWords : SimpleScopedEnvExtension (String × Reading) Index ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun index (form, reading) => insertReading index form reading
  }

/-- Includes all homographs. No suffix prediction takes place on lookup. -/
def analyze (env : Environment) (word : String) : Array Reading :=
  let key := normalize word
  dictionary[key]?.getD #[] ++ (localWords.getState env)[key]?.getD #[]

def requireWord {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m]
    (word : String) : m (Array Reading) := do
  let hits := analyze (← getEnv) word
  if hits.isEmpty then throwError "unknown Russian word '{word}'"
  return hits

private def cyrillic (c : Char) : Bool := 0x400 ≤ c.toNat && c.toNat ≤ 0x52f

private def wordChar (c : Char) : Bool :=
  cyrillic c || c.isAlpha || c == '́' || c == '̈' || c == '̆'

/-- Spelling-only check. Keep internal hyphens and adjacent Latin letters,
so a mixed-script misspelling cannot be accepted as two shorter words. -/
private def checkSpellingWith (known : String → Bool) (prose : String) : Except String Unit := do
  let check (word : String) := do
    if word.toList.any cyrillic && !known (normalize word) then
      throw s!"unknown Russian word '{word}'"
  let mut math := false
  for part in prose.splitOn "$" do
    if !math then
      let mut word := ""
      let mut hyphen := false
      for c in part.toList do
        if wordChar c then
          word := (if hyphen then word.push '-' else word).push c
          hyphen := false
        else if (c == '-' || c == '‐' || c == '‑') && !word.isEmpty && !hyphen then
          hyphen := true
        else
          check word
          word := ""
          hyphen := false
      check word
    math := !math
  unless math do throw "unterminated delimited formula"

/-- Check every Cyrillic word outside paired dollar delimiters. A source-only
spelling (including printed е for ё) licenses no inflection or lemma reading. -/
def checkSpelling (env : Environment) (prose : String) : Except String Unit :=
  let localIndex := localWords.getState env
  checkSpellingWith (fun form => dictionary.contains form || localIndex.contains form) prose

private def compatible (lemma signature : String) : Bool :=
  let last := lemma.toList.getLast?.getD ' '
  let hard (c : Char) := "бвдзлмнпрстф".contains c
  match signature with
  | "hard" => hard last
  | "velar" => "кгх".contains last
  | "а" | "о" => lemma.endsWith signature && hard ((lemma.dropEnd 1).toString.toList.getLast?.getD ' ')
  | "ой" => lemma.endsWith signature && hard ((lemma.dropEnd 2).toString.toList.getLast?.getD ' ')
  | _ => lemma.endsWith signature

private def introduce (pos lemma model : String) : CommandElabM Unit := do
  let lemma := normalize lemma
  unless !lemma.isEmpty && lemma.toList.all (fun c => c == 'ё' || ('а' ≤ c && c ≤ 'я')) do
    throwError "expected a Russian citation form"
  if (analyze (← getEnv) lemma).any (fun r => r.lemma == lemma && r.pos == pos && r.agr != 0) then
    throwError "the inflection of '{lemma}' is already known"
  let model := normalize model
  for row in Data.models.splitOn "\n" do
    let [name, modelPos, stem, signature] := row.splitOn " " | unreachable!
    if name == model && modelPos == pos then
      unless compatible lemma signature do
        throwError "'{lemma}' has an incompatible ending for the paradigm of '{model}'"
      let endingLength := model.length - stem.length
      let newStem := (lemma.dropEnd endingLength).toString
      for (form, readings) in dictionary do
        for r in readings do
          if r.lemma == model && r.pos == modelPos && r.agr != 0 then
            let inflected := newStem ++ (form.drop stem.length).toString
            localWords.add (inflected, ⟨lemma, pos, r.agr⟩) .local
      return
  throwError "unsupported {pos} paradigm model '{model}'"

/-- Called only for the noun introduced by a Russian definition command. -/
def introduceNoun (lemma model : String) : CommandElabM Unit := introduce "noun" lemma model

/-- Called only for the adjective introduced by a Russian definition command. -/
def introduceAdjective (lemma model : String) : CommandElabM Unit := introduce "adj" lemma model

private def readingMask (word : String) : Agr :=
  (dictionary[normalize word]?.getD #[]).foldl (fun m r => m ||| r.agr) 0

run_cmd do
  let accusative (adj noun : String) := hasCase (readingMask adj &&& readingMask noun) .acc
  unless accusative "все" "элементы" && !accusative "всех" "элементы" &&
      accusative "всех" "учеников" && !accusative "все" "учеников" do
    throwError "plural accusative failed to distinguish animate and inanimate objects"
  unless accusative "новый" "элемент" && !accusative "нового" "элемент" &&
      accusative "нового" "ученика" && !accusative "новый" "ученика" do
    throwError "masculine singular accusative agreement failed"
  unless hasCase (readingMask "одного" &&& readingMask "элемента") .gen &&
      hasCase (readingMask "содержащего" &&& readingMask "множества") .gen &&
      !hasCase (readingMask "содержащей" &&& readingMask "множества") .gen do
    throwError "genitive agreement failed under the relative clause"
  unless readingMask "всё" != readingMask "все" &&
      (readingMask "новых" &&& cell .prep .pl .neut .animate) != 0 &&
      (readingMask "порождёнными" &&& cell .instr .pl .fem .inanimate) != 0 do
    throwError "agreement mask lost distinct readings"
  for (word, lemma) in [("всё", "весь"), ("нёс", "нести"), ("ЧЁТНЫХ", "чётный"),
                        ("порождёнными", "порождённый")] do
    unless (dictionary[normalize word]?.getD #[]).any (·.lemma == lemma) do throwError "lost reading for {word}"
  unless readingMask "четных" == 0 && readingMask "чётных" != 0 &&
      !dictionary.contains "порожденными" do throwError "ё and е were conflated"
  unless hasCase (readingMask "сумм") .gen && !dictionary.contains "сумем" do
    throwError "incorrect genitive plural of сумма"
  let check := checkSpellingWith dictionary.contains
  unless (check "ТЕОРЕТИКО‑МНОЖЕСТВЕННЫЕ понятия $A_α$; все и всё.").isOk &&
      (check "четных чисел").isOk && !(check "теоретико-мноежственные").isOk &&
      !(check "элементoв").isOk && !(check "понятие тттмножества").isOk &&
      !(check "понятие $A").isOk do throwError "chapter spelling check failed"

end Ochevidnost.Morphology
