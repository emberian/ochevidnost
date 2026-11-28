import Ochevidnost.Syntax

/-! Terms for claims stated in prose. Quantifiers and verbal predicates govern their
arguments. A restatement introduced by «иначе говоря» supplies a second reading of
the same proposition. Lean checks agreement between the two readings. -/

namespace Ochevidnost.Russian.Claims
open Lean Elab Term Ochevidnost.Morphology

private abbrev Reader := StateT (List String) TermElabM

private def pop : Reader String := do
  let w :: ws ← get | throwError "unexpected end of Russian claim"
  set ws
  return w

private def eat (w : String) : Reader Bool := do
  if (← get).head? == some w then
    discard pop
    return true
  return false

private def word (w : String) : Reader Unit := do
  unless ← eat w do throwError "expected «{w}», found «{← pop}»"

private def phrase (s : String) : Reader Unit := (tokens s).forM word

private def math : Reader FormulaExpr := do
  let w ← pop
  unless w.startsWith "$" && w.endsWith "$" && w.length > 2 do
    throwError "expected a delimited formula, found «{w}»"
  match parseFormula ((w.drop 1).dropEnd 1).toString with
  | .error e => throwError "{e}"
  | .ok f => return f

private inductive Quantifier where | all | someObj
  deriving BEq, Inhabited

/-- A determiner and its noun must share an entire nominative agreement cell. -/
private def subject : Reader (Quantifier × String) := do
  let det ← pop
  let noun ← pop
  let env ← getEnv
  for d in analyze env det do
    let q ← match d.lemma with
      | "любой" | "каждый" => pure Quantifier.all
      | "некоторый" => pure Quantifier.someObj
      | _ => continue
    for n in analyze env noun do
      if n.pos == "noun" && hasCase (d.agr &&& n.agr) .nom then return (q, n.lemma)
  throwError "expected an agreeing quantified subject, found «{det} {noun}»"

private def quantify (q : Quantifier) (v : Ident) (ty pred : Term) : Reader Term :=
  match q with
  | .all => `(∀ ($v : $ty), $pred)
  | .someObj => `(Exists (fun ($v : $ty) => $pred))

private def asRole : Reader Ident := do
  phrase "в качестве"
  let head ← pop
  let env ← getEnv
  for r in analyze env head do
    if r.pos == "noun" && hasCase r.agr .gen then
      if let some n := (notionNames.getState env (asyncMode := .local)).get? r.lemma then
        return mkCIdent n
  throwError "no declared relation has the genitive name «{head}»"

private def containment (carrier : Term) : Reader Term := do
  let (q, head) ← subject
  unless head == "множество" do throwError "«содержит» requires a set subject"
  let negative ← eat "не"
  word "содержит"
  let obj ← formulaSyntax (← math)
  let relation ← asRole
  let bound := mkIdent (← mkFreshUserName `container)
  let pred ← `($relation $obj $bound)
  quantify q bound (← `(Set $carrier)) (← if negative then `(¬ $pred) else pure pred)

private def memberOf (elem : Term) : Reader Term := do
  let negative ← eat "не"
  word "принадлежит"
  let set ← math
  let t ← formulaSyntax set
  if negative then `($elem ∉ $t) else `($elem ∈ $t)

/-- The elliptical «и наоборот» reverses source and target of membership
in a set. Its universally bound element is local to each direction. -/
private def pointwise (carrier : Term) : Reader Term := do
  let (q, head) ← subject
  unless head == "элемент" && q == .all do throwError "expected universal element quantifier"
  word "множества"
  let fromSet ← formulaSyntax (← math)
  let x := mkIdent (← mkFreshUserName `element)
  let pred ← memberOf x
  let dom ← `($x ∈ $fromSet)
  let one ← quantify q x carrier (← `($dom → $pred))
  if ← eat "," then
    phrase "и наоборот"
    let reverse ← quantify q x carrier (← `($pred → $dom))
    return ← `($one ∧ $reverse)
  return one

private def equality : Reader Term := do
  word "равенство"
  if ← eat "двух" then word "множеств"
  let f ← math
  unless f matches .binary "=" .. do throwError "expected an equality after «равенство»"
  formulaSyntax f

private def inclusion : Reader Term := do
  let f ← math
  unless f matches .binary "⊂" .. | .binary "⊃" .. | .binary "⊆" .. do
    throwError "expected an inclusion in the list of inclusions"
  formulaSyntax f

private def restatement (carrier : Term) : Reader Term := do
  let lhs ← equality
  phrase "понимается как"
  discard <| eat "тождественное"
  word "равенство"
  phrase ", т. е."
  phrase "оно означает, что"
  let rhs ← pointwise carrier
  let first ← `($lhs ↔ $rhs)
  word "."
  phrase "иначе говоря,"
  let lhs' ← equality
  word "равносильно"
  phrase "тому, что"
  phrase "выполнены оба включения:"
  let a ← inclusion
  word "и"
  let b ← inclusion
  let second ← `($lhs' ↔ $a ∧ $b)
  let p ← elabTerm first (some (mkSort .zero))
  let q ← elabTerm second (some (mkSort .zero))
  unless ← Meta.isDefEq p q do
    -- «оба» has no preferred enumeration order.
    let swapped ← elabTerm (← `($lhs' ↔ $b ∧ $a)) (some (mkSort .zero))
    unless ← Meta.isDefEq p swapped do
      throwError "the stated inclusions disagree with the verbal membership criterion"
  return second

/-- «либо только A, либо только B» requires each alternative to exclude
membership in the other set. The enclosing biconditional supplies the element. -/
private def alternatives (x : Term) : Reader Term := do
  word "либо"
  word "только"
  let a ← formulaSyntax (← math)
  word ","
  phrase "либо только"
  let b ← formulaSyntax (← math)
  `(($x ∈ $a ∧ $x ∉ $b) ∨ ($x ∈ $b ∧ $x ∉ $a))

private def membershipCriterion : Reader Term := do
  word "элемент"
  let x ← formulaSyntax (← math)
  let lhs ← memberOf x
  phrase "тогда и только тогда, когда"
  word "он"
  word "принадлежит"
  let rhs ← alternatives x
  `($lhs ↔ $rhs)

private def parseClaim (carrier : Term) : Reader Term := do
  if ← eat "¹" then word ")"
  let t ← match (← get).head? with
    | some "равенство" => restatement carrier
    | some "элемент" => membershipCriterion
    | _ => containment carrier
  word "."
  unless (← get).isEmpty do throwError "unconsumed claim text «{String.intercalate " " (← get)}»"
  return t

elab (name := claimTerm) "утверждение " "(" carrier:term ")" source:str : term <= expected => do
  let ws := (tokens source.getString).map fun w => if w.startsWith "$" then w else normalize w
  let (t, _) ← (parseClaim carrier).run ws
  elabTerm t expected

end Ochevidnost.Russian.Claims

namespace Ochevidnost.Russian.Claims.Checks
open Ochevidnost.Russian

private def relation (a b : Set Nat) : Prop := ∀ x, x ∈ a → x ∈ b
run_cmd notionNames.add ("подмножество", ``relation) .local
run_cmd bindSymbol "⊂" ``relation

example (T : Set Nat) :
    (утверждение (Nat) "Некоторое множество не содержит $T$ в качестве подмножества.") ↔
      ∃ s : Set Nat, ¬ relation T s := Iff.rfl

variable (T U V : Set Nat)

/-- error: expected an agreeing quantified subject, found «каждый множество» -/
#guard_msgs (error, drop info) in
#check утверждение (Nat) "Каждый множество содержит $T$ в качестве подмножества."

example :
    (утверждение (Nat) "Равенство $U = V$ понимается как равенство, т. е. оно означает, что любой элемент множества $U$ принадлежит $V$, и наоборот. Иначе говоря, равенство $U = V$ равносильно тому, что выполнены оба включения: $V ⊂ U$ и $U ⊂ V$.") ↔
    (U = V ↔ relation V U ∧ relation U V) := Iff.rfl

/-- error: the stated inclusions disagree with the verbal membership criterion -/
#guard_msgs (error, drop info) in
#check утверждение (Nat) "Равенство $U = V$ понимается как равенство, т. е. оно означает, что любой элемент множества $U$ принадлежит $V$, и наоборот. Иначе говоря, равенство $U = V$ равносильно тому, что выполнены оба включения: $U ⊂ V$ и $U ⊂ V$."

end Ochevidnost.Russian.Claims.Checks
