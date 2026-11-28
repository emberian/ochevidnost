import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Tauto
import Mathlib.Data.Set.Lattice.Indexed
import Ochevidnost.Syntax

/-! Russian terms and proof steps elaborated in their local mathematical context. -/

namespace Ochevidnost.Russian
open Lean Meta Elab Term Tactic Parser

private def mathematicalHead (stx : Syntax) : TermElabM (Expr × Expr) := do
  let head ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← whnf (← instantiateMVars (← inferType head))
  if type.hasExprMVar then
    throwErrorAt stx "the Russian term requires a head of known type"
  return (head, type)

/-- A type carrying a group structure and a natural-number element select
different predicates. The predicates are resolved by Lean's local instances. -/
elab "простой " arg:term:arg : term <= expected => do
  let (head, type) ← mathematicalHead arg
  let name ← if type.isSort then pure ``IsSimpleGroup
    else if ← isDefEq type (mkConst ``Nat) then pure ``Nat.Prime
    else throwErrorAt arg "«простой» expects a natural number or a group type"
  let value ← if type.isSort then mkAppOptM name #[some head, none] else mkAppM name #[head]
  Term.ensureHasType expected value

/-- The order of a group is the cardinality of its carrier. In the element
reading it is the least positive exponent giving the identity, or zero. -/
elab "порядок " arg:term:arg : term <= expected => do
  let (head, type) ← mathematicalHead arg
  let carrier := if type.isSort then head else type
  let _ ← synthInstance (← mkAppM ``Group #[carrier])
  Term.ensureHasType expected (← mkAppM (if type.isSort then ``Nat.card else ``orderOf) #[head])

section
variable {G : Type*} [Group G]
example (n : ℕ) : (простой n) ↔ Nat.Prime n := Iff.rfl
example : (простой G) ↔ IsSimpleGroup G := Iff.rfl
example : (порядок G) = Nat.card G := rfl
example (g : G) : (порядок g) = orderOf g := rfl
end

/-- Unfold only the mathematical vocabulary declared by this document. -/
private def solveStep : TacticM Unit := withMainContext do
  let rules := Fidelity.localDefinitions (← getEnv) ++ #[``Set.ext_iff, ``Set.mem_ofPred_eq, ``Set.mem_univ,
    ``true_and, ``and_true, ``not_exists, ``Classical.not_forall]
  let defs : TSyntaxArray ``Parser.Tactic.simpLemma ← rules.mapM fun n =>
    `(Parser.Tactic.simpLemma| $(mkIdent n):term)
  evalTactic (← `(tactic|
    (classical
     try simp only [$defs,*] at *
     all_goals first | assumption | tauto | grind)))

/-- An unproved set identity in the text is checked pointwise. -/
@[tactic_parser] def setEvidence := leading_parser "очевидность_множеств"

@[tactic setEvidence] def elabSetEvidence : Tactic := fun _ => do
  try evalTactic (← `(tactic| apply Set.ext; intro x)) catch _ => pure ()
  solveStep

private inductive Claim where
  | formula (f : FormulaExpr)
  | side (left : Bool)
  | both (p q : Claim)
  | either (p q : Claim)
  | neg (p : Claim)
  | each (i : String) (p : Claim)
  deriving Inhabited

private def mathIsland (w : String) : Except String FormulaExpr := do
  unless w.startsWith "$" && w.endsWith "$" && w.length > 2 do
    throw s!"expected a delimited formula, found «{w}»"
  parseFormula ((w.drop 1).dropEnd 1).toString

private def member (x : String) (set : FormulaExpr) : Claim :=
  .formula (.binary "∈" (.var x) set)

/-- In «каждому из дополнений S ∖ Aᵢ», the suffix on the family member supplies
the bound index. A second free index needs an explicit disambiguation. -/
private def indices : FormulaExpr → List String
  | .app f (.var i) => i :: indices f
  | .binary _ l r | .app l r => indices l ++ indices r
  | .prefixOp _ a => indices a
  | .indexed _ i a => (indices a).filter (· != i)
  | _ => []

private def quantifiedMember (x : String) (w : String) (negative : Bool) : Except String Claim := do
  let set ← mathIsland w
  let [i] := (indices set).eraseDups | throw s!"expected one family index in {w}"
  let p := member x set
  return .each i (if negative then .neg p else p)

private def sideRef : List String → Option Claim
  | ["множеству", ",", "стоящему", "в", side, "части", "равенства", "(", n, ")"] =>
    if n.toNat?.isSome && ["левой", "правой"].contains side then some (.side (side == "левой"))
    else none
  | [side, "часть", "рассматриваемого", "равенства"] =>
    if ["левую", "правую"].contains side then some (.side (side == "левую")) else none
  | _ => none

private def joinedMembers (x : String) : List String → Except String Claim
  | [a] => return member x (← mathIsland a)
  | a :: "или" :: rest => return .either (member x (← mathIsland a)) (← joinedMembers x rest)
  | bad => throw s!"expected coordinated sets, found «{String.intercalate " " bad}»"

/-- Dative and prepositional objects of the membership verb, also used when
the second coordinate elides its subject or its verb. -/
private def membershipObject (x : String) (negative : Bool) (words : List String) :
    Except String Claim := do
  match words with
  | ["каждому", "из", "дополнений", w] | ["каждому", "из", "множеств", w]
  | ["каждое", w] => return ← quantifiedMember x w negative
  | ["ни", "в", "одно", "из", "множеств", w] =>
    unless negative do throw "ни в одно requires a negative predicate"
    return ← quantifiedMember x w true
  | _ =>
    let p ← match sideRef words with
      | some p => pure p
      | none => match words with
        | "по" :: "крайней" :: "мере" :: "в" :: "одно" :: "из" :: "множеств" :: rest
        | "хотя" :: "бы" :: "одному" :: "из" :: "множеств" :: rest
        | "их" :: "сумме" :: rest | "объединение" :: rest => joinedMembers x rest
        | rest => joinedMembers x rest
    return if negative then .neg p else p

private def parseAtom (x : String) (input : List String) : Except String Claim := do
  let mut ws := input
  if ws.head? == some "элемент" then ws := ws.drop 1
  if let some h := ws.head? then
    if h.startsWith "$" then
      let f ← mathIsland h
      if f == .var x then ws := ws.drop 1
      else
        match f with
        | .binary rel _ _ =>
          if ["∈","∉","∋","∌"].contains rel && ws.length == 1 then return .formula f
        | _ => pure ()
  let negative := ws.head? == some "не"
  if negative then ws := ws.drop 1
  match ws with
  | "входит" :: "в" :: rest => ws := rest
  | "входит" :: rest | "принадлежит" :: rest => ws := rest
  | _ => pure ()
  membershipObject x negative ws

/-- Coordinated propositions and coordinated objects both permit an elided
subject. Punctuation in «и, кроме того, ...» scopes the second proposition. -/
private partial def parseClaim (x : String) (ws : List String) : Except String Claim := do
  let (p, conj) := ws.span (· != "и")
  if !conj.isEmpty then
    let rest := conj.drop 1
    let rest := if rest.take 4 == [",","кроме","того",","] then rest.drop 4 else rest
    return .both (← parseClaim x p) (← parseClaim x rest)
  let (p, disj) := ws.span (· != "или")
  if !disj.isEmpty then
    return .either (← parseAtom x p) (← parseClaim x (disj.drop 1))
  parseAtom x ws

private def discourse (ws : List String) : List String :=
  match ws with
  | "это" :: "означает" :: "," :: "что" :: rest | "но" :: "тогда" :: rest
  | "таким" :: "образом" :: "," :: rest | "следовательно" :: "," :: rest
  | "тогда" :: rest => rest
  | _ => ws

private inductive Join where | infer | explain
  deriving Inhabited, BEq

/-- Split discourse at sentence boundaries, explanatory appositions, and
explicit inference connectives. A $…$ formula is always a single token. -/
private def fragments (ws : List String) : List (Join × List String) :=
  go ws .infer [] where
    go : List String → Join → List String → List (Join × List String)
      | [], j, acc => if acc.isEmpty then [] else [(j, acc.reverse)]
      | "," :: "т" :: "." :: "е" :: "." :: rest, j, acc =>
        (j, acc.reverse) :: go rest .explain []
      | "и" :: "потому" :: rest, j, acc | "," :: "а" :: "тогда" :: rest, j, acc
      | ";" :: rest, j, acc | "." :: rest, j, acc =>
        (j, acc.reverse) :: go rest .infer []
      | w :: rest, j, acc => go rest j (w :: acc)

private structure ProofBranch where
  point : String
  source : Claim
  steps : List (Join × Claim)

private def parseBranch (ws : List String) : Except String ProofBranch := do
  let (_, first) :: rest := fragments ws | throw "empty proof direction"
  let "пусть" :: premise := first | throw "a proof direction begins with пусть"
  let some w := premise.find? (·.startsWith "$") | throw "missing point in the premise"
  let f ← mathIsland w
  let x ← match f with
    | .binary "∈" (.var x) _ | .var x => pure x
    | _ => throw "expected a point or a membership hypothesis"
  let start ← parseClaim x premise
  let mut prev := start
  let mut steps := #[]
  for (j, raw) in rest do
    let mut next ← parseClaim x (discourse raw)
    -- In “P и Q, т. е. R”, R apposes Q. The P conjunct is still in scope.
    if j == .explain then
      if let .both left _ := prev then next := .both left next
    steps := steps.push (j, next)
    prev := next
  return ⟨x, start, steps.toList⟩

private def claimTerm (point : Ident) (lhs rhs : Term) : Claim → TacticM Term
  | .formula f => formulaSyntax f
  | .side left => `($point ∈ $(if left then lhs else rhs))
  | .both p q => do `($(← claimTerm point lhs rhs p) ∧ $(← claimTerm point lhs rhs q))
  | .either p q => do `($(← claimTerm point lhs rhs p) ∨ $(← claimTerm point lhs rhs q))
  | .neg p => do `(¬ $(← claimTerm point lhs rhs p))
  | .each i p => do `(∀ $(mkIdent (.mkSimple i)), $(← claimTerm point lhs rhs p))

private def proveBranch (b : ProofBranch) (lhs rhs : Term) : TacticM Unit := do
  let point := mkIdent (.mkSimple b.point)
  let mut assumptionId := mkIdent (← mkFreshUserName `premise)
  let assumeType ← claimTerm point lhs rhs b.source
  evalTactic (← `(tactic| intro $assumptionId:ident))
  evalTactic (← `(tactic| change $assumeType at $assumptionId:ident))
  for (join, step) in b.steps do
    let claim ← claimTerm point lhs rhs step
    let next := mkIdent (← mkFreshUserName `step)
    -- Elaborate each implication with only its predecessor as a proof
    -- hypothesis. In particular the last line cannot go back to the first.
    withMainContext do
      let ty ← Tactic.elabTermEnsuringType claim (some (mkSort .zero))
      let h ← getFVarFromUserName assumptionId.getId
      let source ← inferType h
      let link ← if join == .explain then mkAppM ``Iff #[source, ty] else mkArrow source ty
      let witness ← mkFreshExprSyntheticOpaqueMVar link
      let result ← if join == .explain then mkAppM ``Iff.mp #[witness, h] else pure (mkApp witness h)
      let cont ← (← getMainGoal).assert next.getId ty result
      -- A restatement must work in both directions, even without knowing
      -- that the preceding proposition happens to hold in this inclusion.
      replaceMainGoal [← witness.mvarId!.clear h.fvarId!, cont]
    try focus solveStep
    catch e => throwError "could not justify {claim} from the previous step:\n{e.toMessageData}"
    evalTactic (← `(tactic| intro $next:ident))
    evalTactic (← `(tactic| clear $assumptionId:ident))
    assumptionId := next
  evalTactic (← `(tactic| exact $assumptionId:ident))

/-- A textbook extensionality argument. Both directions must name their actual
hypotheses, every stated intermediate proposition is proved, and the last
proposition must itself inhabit the target. -/
@[tactic_parser] def bookProof := leading_parser "книжное_доказательство " >> strLit

@[tactic bookProof] def elabBookProof : Tactic := fun stx => withMainContext do
  let proof : StrLit := ⟨stx[1]⟩
  let ws := (tokens proof.getString).map fun w =>
    if w.startsWith "$" then w else Morphology.normalize w
  let (forward, back) := ws.span (· != "обратно")
  let "обратно" :: "," :: reverse := back | throwError "missing reverse inclusion"
  let a ← match parseBranch forward with
    | .ok a => pure a
    | .error msg => throwError "{msg}"
  let b ← match parseBranch reverse with
    | .ok b => pure b
    | .error msg => throwError "{msg}"
  unless a.point == b.point do throwError "the two directions must use the same arbitrary point"
  let some (_, lhs, rhs) := (← whnf (← getMainTarget)).eq? | throwError "expected an equality of sets"
  let lhs ← Term.exprToSyntax lhs
  let rhs ← Term.exprToSyntax rhs
  let x := mkIdent (.mkSimple a.point)
  evalTactic (← `(tactic| apply Set.ext; intro $x:ident; constructor))
  focus (proveBranch a lhs rhs)
  focus (proveBranch b lhs rhs)

-- The equality still holds after inserting the false intermediate claim.
-- A proof tactic that skips the paragraph would accept the first script.
example {X : Type} (A B : Set X) : A = A := by
  fail_if_success книжное_доказательство "Пусть $x ∈ A$. Тогда $x ∈ B$. Таким образом, $x ∈ A$. Обратно, пусть $x ∈ A$."
  книжное_доказательство "Пусть $x ∈ A$. Тогда $x ∈ A$. Обратно, пусть $x ∈ A$."

end Ochevidnost.Russian
