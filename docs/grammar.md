# Controlled Mathematical Russian (`Язык очевидности`): Grammar and Elaboration Rules

> **Historical document: the retired Rust prototype.** This file specifies the grammar of the wave-one front end, a Rust crate (`src/`: lexer, morphology, parser, a Lean text emitter and a floating-point refuter). That crate has been removed from the repository. Its emitter contained canned output blocks and silent fallbacks, and the Lean text it produced was never compiled. Nothing here describes the current system: Russian text is now read inside Lean (`lean/Ochevidnost/Syntax.lean`, `Claims.lean`, `Elab.lean`, `Formula.lean`, `Document.lean`), with different commands and a different morphology table. Constructions specified below, such as `Проза. … Конец прозы.` and the Ch. II definition frames, have no Lean-side counterpart. The crate is last present at commit `1fc8d71` (`git show 1fc8d71:src/elaborate.rs`).

This document specifies the lexical, morphological, syntactic, and Lean 4 elaboration rules of **Язык очевидности** (`.och`), the controlled fragment of Russian mathematical prose implemented in `ochevidnost`.

---

## 1. Design Invariants

1. **Zero unnatural case alterations:** Every phrase accepted by `.och` is grammatically well-formed standard Russian mathematical prose as printed in Kolmogorov–Fomin (*Наука* / *Физматлит*). Authors never write uninflected stems or artificial English word order.
2. **Dynamic Russian lexicon (ForTheL's principle, adapted to Russian inflection):** Defining a new mathematical concept in Russian (*«Метрическим пространством называется...»*, *«Назовем пересечением множеств $A$ и $B$...»*, *«Подмножества ..., отличные от ..., называются собственными»*) immediately synthesizes the full 12-cell noun paradigm or 24-cell adjective paradigm and registers its case-governed argument slots for all subsequent sentences.
3. **Grammatical case drives semantic binding:** Because Russian has no articles (`a`/`the`) and permits OVS inversion, grammatical case + preposition + morphological agreement determine whether a noun phrase introduces a carrier type, a universally quantified variable, a structure projection, a newly defined symbol, a bundled `with`-enrichment, or an ambient section context.
4. **Explicit prose boundary:** Historical or motivational paragraphs sit in `Проза. ... Конец прозы.` (or `#` line comments) and elaborate to Lean doc-comments `/-- ... -/`. Every non-prose sentence in a `.och` file must parse unambiguously and elaborate to kernel-checked Lean 4 declarations without `sorry`.

---

## 2. Lexical and Formula Layer

### 2.1 Text Normalization and Tokens

- **Cyrillic words (`Word`):** Lowercased for morphological lookup with acute stress marks (`U+0301`, as in `Drussky` resources) stripped and `ё` canonicalized to `е` (`нечётных` $\mapsto$ `нечетных`, `всё` $\mapsto$ `все`), while preserving original surface spelling for diagnostics and docstrings. Hyphenated mathematical compounds (`n-мерным`, `σ-алгебры`, `теоретико-множественные`) are lexed as single compound tokens whose inflection sits on the final segment (`-мерным` $\mapsto$ `AdjHard`, `instr-sg.m/n`).
- **Inline mathematical spans (`$...$`):** Parsed by a dedicated precedence-climbing expression/formula parser into typed `MathExpr` and `MathRel` nodes before Russian clause analysis:
  - Variables and subscripted identifiers: `x`, `X`, `ρ`, `x_k`, `A_α`, `ℝ`, `ℝ^n`, `ℝ_1^n`, `∅`.
  - Tuples and application: `(X, ρ)`, `(x_1, ..., x_n)`, `ρ(x, y)`, `f(x)`.
  - Operators: `+`, `-`, `·`/`*`, `/`, `^`, `|u|` (`abs`), `√(u)` / `\sqrt{u}`, `\sum_{k=1}^{n} u`, `∪`, `∩`, `\`, `△`.
  - Piecewise definitions (`cases`): `\cases{ e_1, если c_1 ; e_2, если c_2 }` $\mapsto$ `if c_1 then e_1 else e_2`.
  - Relations and chains: `=`, `≠`, `<`, `≤`/`⩽`, `>`, `≥`/`⩾`, `∈`, `∉`, `⊆`, `⊂`, `⊇`, `⊃`, `↔`, `→`. Chains `a ≤ b ≤ c` desugar to `a ≤ b ∧ b ≤ c` (just as in SAD's `s_chain`).

### 2.2 Morphological Feature Bundles

Every Russian word token resolves to a non-empty set of `MorphForm` records:

```text
CaseMask   ⊆ { Nom, Gen, Dat, Acc, Instr, Prep }   -- 6-bit mask
NumMask    ⊆ { Sg, Pl }                            -- 2-bit mask
GenderMask ⊆ { Masc, Fem, Neut }                   -- 3-bit mask
```

Agreement predicate `agrees(mod, head)` holds iff:
$$(mod.\mathrm{cases} \cap head.\mathrm{cases} \neq \emptyset) \;\land\; (mod.\mathrm{nums} \cap head.\mathrm{nums} \neq \emptyset) \;\land\; \bigl(\mathrm{Pl} \in (mod.\mathrm{nums} \cap head.\mathrm{nums}) \lor (mod.\mathrm{genders} \cap head.\mathrm{genders} \neq \emptyset)\bigr)$$
and narrows the head's `(CaseMask, NumMask, GenderMask)` by intersection! For example:
- `метрического` (`Gen·Sg·Masc|Neut`) + `пространства` (`Gen·Sg·Neut | Nom·Pl·Neut | Acc·Pl·Neut`) $\implies$ **`Gen·Sg·Neut`** uniquely.
- `пару` (`Acc·Sg·Fem`) in apposition `Само метрическое пространство, т. е. пару (X, ρ)` narrows `метрическое пространство` (`Nom|Acc·Sg·Neut`) to **`Acc·Sg`** uniquely.

---

## 3. EBNF of Controlled Mathematical Russian

### 3.1 Document and Section Macrostructure

```ebnf
Document      ::= { TopItem } ;

TopItem       ::= ProseBlock
                | ConventionDecl
                | DefinitionSec
                | AxiomSec
                | TheoremSec ;

ProseBlock    ::= ("Проза" | "Замечание") "." { RawText } ("Конец прозы." | "□") ;

DefinitionSec ::= ["Определение" [Label] "."] DefSentence { FollowUpDecl } ;
AxiomSec      ::= "Аксиома" [Label] "." Statement "." ;
TheoremSec    ::= ("Теорема" | "Лемма" | "Предложение" | "Следствие"
                  | "Пример" | "Упражнение") [Label] "."
                  { AssumeSent | LetSent } GoalSent [ProofBlock] ;

ProofBlock    ::= ("Доказательство." | "Действительно,")
                  { ProofStep }
                  ("□" | "Конец доказательства." | "Доказано." | "Что и требовалось доказать.") ;
```

### 3.2 Definitions and Dynamic Vocabulary Extension

```ebnf
DefSentence   ::= BundleDef
                | PassiveNotionDef
                | ActiveNotionDef
                | AdjPropertyDef ;

(* Kolmogorov-Fomin Ch. II p. 54 [S7]: *)
BundleDef     ::= NP[instr] "называется" "пара" MathTuple ","
                  "состоящая" "из" CarrierFieldSpec "и" OpFieldSpec
                  ["," "подчиненной" ["следующим"] [Numeral[dat]] "аксиомам" ":"
                   AxiomItem { AxiomItem }] "." ;

CarrierFieldSpec ::= ["некоторого"] ("множества" | "пространства") [ParenAlias] MathVar
                     [Noun[gen,pl] [ParenAlias]] ;

OpFieldSpec      ::= Noun[gen] ["," "т. е." { Adj[gen] [","] } Noun[gen] MathApp
                     ["," "определенной" "для" ("любых" | "всех") VarList "из" MathVar]] ;

AxiomItem     ::= ItemNum MathFormula
                  [("тогда и только тогда, когда" | "если и только если") MathFormula]
                  ["(" NP[nom] ")"] ("," | ";" | ".") ;

(* Passive inverted definition: <Instr> называется <Nom> ... *)
PassiveNotionDef ::= NP[instr] ("называется" | "называются") NP[nom]
                     ["," PtcpModifier | "такое, что" Statement | "если" Statement] "." ;

(* Active cohortative definition: Назовем <Instr> <Acc> / Если ..., то называем <Acc> <Instr> *)
ActiveNotionDef  ::= ["Если" Statement "," "то"] ["мы"] ("называем" | "назовем")
                     ( MathVar NP[instr] ["и" "пишем" MathFormula]
                     | NP[instr] NP[acc] ) "." ;

(* Adjectival property definition: KF Ch. I p. 17 [KF-I.17.11] *)
AdjPropertyDef   ::= NP[nom] ["," AdjOrPtcpClause ","]
                     ("называется" | "называются") Adj[instr] "." ;
```

### 3.3 Conventions, Notation, and Coercions

```ebnf
ConventionDecl ::= PreTypeDecl | AliasNotationDecl | CoercionDecl ;

(* KF Ch. I p. 17 [3] & Ch. II p. 54 [S8]: *)
PreTypeDecl    ::= NP[acc] ["мы"] "будем" "обозначать"
                   ( ["прописными" | "малыми"] "буквами" VarList
                   | [", как правило,"] "одной" "буквой" ":" MathEq ) "." ;

(* KF Ch. I p. 17 [4, 9] & Ch. II p. 56 [4, 7]: *)
AliasNotationDecl ::= "Утверждение" "«" Clause "»" ["символически"] "записывается" "так" ":" MathFormula "."
                    | ["Мы" "будем"] ("обозначать" | "обозначим")
                      ( ["его" | NP[acc]] "символом" MathExpr
                      | "через" MathVar NP[acc] ) "." ;

(* KF Ch. II p. 54 [S9]: *)
CoercionDecl   ::= ["В случаях, когда недоразумения исключены,"]
                   ["мы"] "будем" ["зачастую"] "обозначать" NP[acc]
                   "тем" "же" "символом" "," "что" "и" ["сам"] NP[acc] "." ;
```

### 3.4 Noun Phrases, Quantifiers, and Participial Modifiers

```ebnf
NP[c]          ::= [Determiner[c]] { Adj[c] [","] } HeadNoun[c] [SymBinding]
                   { AdnominalGen | GovernedPP }
                   ["," PtcpClause[c] | "," RelClause] ;

Determiner[c]  ::= "любой"[c] | "каждый"[c] | "всякий"[c]        (* ∀ *)
                 | "некоторый"[c] | "какой-нибудь"[c]            (* ∃ / binder *)
                 | "произвольный"[c]                             (* section ∀ *)
                 | "пустой"[c] | "сам"[c] | "этот"[c] | "данный"[c] ;

PtcpClause[c]  ::= Ptcp[c] { GovernedPP | AdnominalGen } { "и" Ptcp[c] { GovernedPP } } ;

RelClause      ::= ["для"] "которого"[*] Statement
                 | "из" "которых" Verb Phrase ;
```

### 3.5 Proof Steps

```ebnf
ProofStep      ::= "Пусть" Clause { ("," | ";" | "и") Clause } "."
                 | ("Положим" | "Полагая") MathEqList ["," ("получаем" | "имеем") Clause] "."
                 | "Положив" ["для" NP[gen]] MathEq "," ["мы"] "получим" [", очевидно,"] NP[acc] "."
                 | ("Возьмем" | "Выберем" | "Рассмотрим") NP[acc] ["такой, что" Statement] "."
                 | ("Покажем" | "Проверим" | "Докажем") "," "что" Statement "." ProofBlock
                 | "Справедливость" NP[gen] ["для" MathExpr] "очевидна" "."
                 | "Обратно" "," "пусть" Clause "."
                 | "Случай" MathFormula "." { ProofStep } "□"
                 | [DiscourseConn] Statement [Justification] "." ;

DiscourseConn  ::= "Тогда" | "Но" ["тогда"] | "Следовательно," | "Таким образом,"
                 | "Отсюда" | "Значит," | "Кроме того," | "Тем самым" ;

Justification  ::= "(" ("очевидно" | "по определению" | ("в силу" | "по" | "из") RefList) ")"
                 | "по самому своему определению"
                 | "в силу" NP[gen]
                 | "сразу следует из" NP[gen] ;
```

---

## 4. Formal Elaboration Judgements (`Γ ⊢ S ⇝ Δ ; Γ'`)

Let $\Gamma = (\mathcal{L}, \mathcal{V}, \mathcal{C}, \mathcal{G})$ be the elaboration state:
- $\mathcal{L}$: dynamic Russian lexicon (paradigm entries + syntactic slots + Lean identifiers),
- $\mathcal{V}$: active variable typing context ($v : \tau$),
- $\mathcal{C}$: active coercions and typeclass instances,
- $\mathcal{G}$: current proof thesis stack (inside `Доказательство.` blocks).

### 4.1 Carrier vs Subset Stratification Rule

When elaborating `множество X` (lemma `множество`):
1. If an ambient carrier sort $U : \mathrm{Type}$ is active in $\mathcal{V}$ via pre-typing (`Множества будем обозначать буквами A, B, C` inside set-algebra mode) or explicit `подмножество множества U`, then $A, B, C$ elaborate to **`Set U`**.
2. Otherwise (e.g., `[S7]` *«состоящая из некоторого множества $X$ элементов»*, or *«для элементов произвольного множества $X$»*), `X` elaborates to a **universe carrier binder `(X : Type)`**, and `элемент x множества X` / `x из X` elaborates to **`(x : X)`**!

### 4.2 Left-Adjective Splitting on Functions (`[S7]` Rule)

Given a function field declaration `{Adj₁, …, Adj_k} функции f(x₁, …, x_m)` with domain types $\tau_1, \dots, \tau_m$:
- **Codomain-fixing adjectives** (`действительной` $\mapsto \mathbb{R}$, `комплексной` $\mapsto \mathbb{C}$, `целочисленной` $\mapsto \mathbb{Z}$) determine the codomain type $\sigma$.
- **Totality adjectives** (`однозначной`) confirm functional arrow typing $\tau_1 \to \dots \to \tau_m \to \sigma$ (as opposed to a multivalued relation).
- **Predicate-refining adjectives** (`неотрицательной` $\mapsto \lambda r, 0 \le r$; `положительной` $\mapsto \lambda r, 0 < r$; `непрерывной` $\mapsto \mathrm{Continuous}\;f$) emit **bundled `Prop` fields / hypotheses**:
  $$\forall (x_1 : \tau_1) \dots (x_m : \tau_m),\; P_{\mathrm{Adj}}(f\;x_1\;\dots\;x_m)$$

### 4.3 Ontological Guard Rule (Totalized Partial Operations)

Before emitting any declaration or proof step containing an expression $e$:
- For every subexpression $\sqrt{u}$ in $e$, emit `have _ochev_sqrt : 0 ≤ u := by ochevidno` under the directed local binders of $u$'s position $\pi$ (implementing Paskevich's directed local image $\langle\!\vert 0 \le u \vert\!\rangle^F_\pi$ directly inside Lean 4!).
- For every subexpression $u / v$ in $e$, emit `have _ochev_div : v ≠ 0 := by ochevidno`.

### 4.4 Proof Step & Thesis Reduction Rule

Inside `Доказательство.` of a goal $\forall \vec{x},\; P \to Q$ or $A = B$:
1. `Пусть x ∈ LHS` on a set-equality goal `LHS = RHS` triggers `ext x; constructor` (when followed by `Обратно, пусть x ∈ RHS`), binding `hx : x ∈ LHS` in the forward branch and `hx : x ∈ RHS` in the converse branch!
2. `Полагая a_k = y_k - x_k, b_k = z_k - y_k` emits `let a : Fin n → ℝ := fun k => y k - x k` and `let b : Fin n → ℝ := fun k => z k - y k`, followed by `have : ... := by ochevidno` for the stated algebraic consequence `z_k - x_k = a_k + b_k`.
3. Every intermediate affirmation `Тогда φ.` elaborates to `have h_step_i : φ := by ochevidno [active_hyps...]` and adds `h_step_i` to the local context for subsequent steps, finishing the goal with `ochevidno` at `□`.
