# Working Ancestors: Glushkov's Evidence Algorithm, ForTheL/SAD, and Naproche

This note records what was checked directly against primary sources and source code before fixing the controlled Russian grammar for `ochevidnost`.

## Primary Sources Read in Full

1. **V. M. Glushkov (1970)**, excerpt from «Некоторые проблемы теории автоматов и искусственного интеллекта» (*Кибернетика*, 1970, № 2, с. 3–13; English translation *Cybernetics and Systems Analysis* 6(2):17–27, 1970), verified verbatim against the manifesto page [`nevidal.org/manifest.ru.html`](http://www.nevidal.org/manifest.ru.html) (HTTP `Last-Modified: Tue, 03 Mar 2015`; original Kiev/Paris SAD project site).
2. **A. Lyaletski and K. Verchinine (2010)**, *Evidence Algorithm and System for Automated Deduction: A Retrospective View*, [`arXiv:1005.4447v1`](https://arxiv.org/abs/1005.4447) (24 May 2010, 17 pp.) — **read in full**.
3. **A. Paskevich (2007)**, *The syntax and semantics of the ForTheL language* (Université Paris XII & Kiev National Taras Shevchenko University, December 2007, 70 pp., [`nevidal.org/download/forthel.pdf`](http://nevidal.org/download/forthel.pdf), excerpted from the English draft of Paskevich's PhD thesis *Méthodes de formalisation des connaissances et des raisonnements mathématiques: aspects appliqués et théoriques*) — **read in full**.
4. **SAD 2.3-25 ("Alice") source distribution** (A. Paskevich, 2008-08-27, [`nevidal.org/download/sad-2.3-25.tar.gz`](http://www.nevidal.org/download/sad-2.3-25.tar.gz)) — core compiler and verifier modules **read in full**: `doc/design.txt`, `Alice/Parser/Base.hs`, `Alice/ForTheL/Base.hs`, `Alice/ForTheL/Pattern.hs`, `Alice/ForTheL/Phrase.hs`, `Alice/ForTheL/Intro.hs`, `Alice/ForTheL/Text.hs`, `Alice/Core/Verify.hs`, `Alice/Core/Check.hs`, `Alice/Core/Info.hs`, `Alice/Core/Reason.hs`, `Alice/Core/Thesis.hs`, `Alice/Core/Unfold.hs`.
5. **M. Cramer, B. Fisseni, P. Koepke, D. Kühlwein, B. Schröder, and J. Veldman (2010)**, *The Naproche Project: Controlled Natural Language Proof Checking of Mathematical Texts*, CNL 2009, LNAI 5972, pp. 170–186 — **read in full**.
6. **S. Frerix and P. Koepke (2019)**, *Making Set Theory Great Again: The Naproche-SAD Project*, AITP 2019 extended abstract — **read in full**.
7. **A. De Lon, P. Koepke, A. Lorenzen, A. Marti, M. Schütz, and M. Wenzel (2021)**, *The Isabelle/Naproche Natural Language Proof Assistant*, CADE-28, LNAI 12699, pp. 614–624 — **read in full**.

---

## 1. Glushkov's 1970 Programme and Russian TL / САД (1962–1992)

Glushkov's Evidence Algorithm (*Алгоритм очевидности*, АО) split automated deduction into three interacting components (`arXiv:1005.4447`, §1; `manifest.ru.html`):

1. **Formal natural mathematical language**: a controlled mathematical Russian (`TL` — *Theory Language*, developed by Kaluzhnin, Kostyrko, Letichevsky, Verchinine, and Zhezherun, 1970–1980) structured into nested text blocks (chapters, definitions, axioms, theorems, proofs) governed by "trip rules" (logical precedence).
2. **Information environment (*информационная база*)**: definitions of concepts, properties, and procedures for constructing and testing examples/counterexamples. Notice that Glushkov's 1970 criterion explicitly pairs proof steps with **refuting examples**:
   > «Для практических применений алгоритма очевидности важное значение имеет достижение такого уровня его развития, при котором средняя длина доказательства (вместе с построением опровергающих примеров) сравняется со средней длиной доказательств, необходимых в учебниках и монографиях, а потом — и в специальных статьях.»
3. **Evolving evidence engine (*алгоритм очевидности*)**: a basic inference engine ("prover") reinforced by an extensible "reasoner" (definition unfolding, auxiliary-goal generation, bounded-quantifier handling, monotonic paramodulation, relevance situations).

### Kostyrko's Core Representation Insight (1970)

Instead of flattening every $n$-ary relation into $R(t_1, \dots, t_n)$, Kostyrko and Verchinine distinguished a subject $t_1$ from a parametrized *notion* $N(t_2, \dots, t_n)$ connected by a class-membership copula $\varepsilon$:
$$t_1\;\varepsilon\;N(t_2, \dots, t_n)$$
(e.g., $H\;\varepsilon\;\mathrm{Subgroup}(G)$). Every quantifier in TL is bounded by a notion. Zhezherun and Verchinine observed (`arXiv:1005.4447`, §3.1) that the first-order formula image of a TL statement acts as an interlingual semantic invariant between Russian and English mathematical prose once surface morphology and word order are stripped—and built a working Russian–English translator on ES-series (IBM 360/370) mainframes in PL/I.

When the Kiev team dispersed between 1982 (Glushkov's death) and 1991, the Russian morphological and syntactic frontend of САД (*Система автоматизации дедукции*, named by Glushkov in 1980) was lost (`arXiv:1005.4447`, §§3.3, 4: *"Of course, a lot of functionality of the previous implementation has not been transferred into the new system"*).

---

## 2. Concrete Architecture of ForTheL and SAD 2.3-25 ("Alice")

Paskevich's C (1999–2001) and Haskell (`Alice`, 2001–2008) re-implementation replaced Russian TL with English **ForTheL** (*FORmal THEory Language*). Reading `forthel.pdf` alongside `Alice/` exposes its exact data structures, algorithmic costs, and architectural limits.

### 2.1 Dynamic Lexicon and Parser State (`Alice/Parser/Base.hs`, `Alice/ForTheL/Base.hs`)

- **Parser Monad (`CPM a c`)**: Continuation-passing backtracking parser monad threading `PState FState` (`psOffs`, `psLine`, `psRest :: [Token]`, `psDone :: [Token]`) with lazy alternation `mplus` and longest-offset error reporting (`maxerr`).
- **Dynamic Grammar State (`FState`)**: All open-class mathematical vocabulary lives in twelve pattern lists updated *during* parsing whenever a `Signature`, `Definition`, or `Let ... stand for ...` alias is read:
  - Word-level primitives (`[Prim]`, where `type Prim = ([Patt], [Formula] -> Formula)` and `data Patt = Wd [String] | Sm String | Vr | Nm`):
    - `adj_expr` (adjectives: `prime`, `equal to Vr`)
    - `ver_expr` (verbs: `converges`, `divides Vr`, `belongs to Vr`)
    - `ntn_expr` (class nouns and definite function nouns, unified internally by encoding definite functions `the f of x` as notions on equality `v = f(x)`!)
    - `snt_expr` (symbolic class relations like `x << S` derived when `decl [] nf` shows the first variable is *described*)
  - Symbolic operator/relation tables split by fixity (`cfn_expr` closed, `lfn_expr` prefix, `rfn_expr` postfix, `ifn_expr` infix; and `cpr_expr`, `lpr_expr`, `rpr_expr`, `ipr_expr` for relations).
  - Pre-typed variable table `tvr_expr :: [([String], Formula)]` (`Let S, T denote sets`, `Alice/ForTheL/Intro.hs:pretvr`), which implicitly injects assumption blocks `TB obl` for any undeclared free variable `v` appearing in a statement if `v` has a registered default notion!
  - Inflectional equivalence classes `str_syms :: [[String]]` declared manually by `[set/sets]` or `[subset/-s]`.

### 2.2 Derived Syntactic Primitives

From a single base pattern, `Alice/ForTheL/Base.hs` synthesizes three derived constructions on the fly:
1. **Left unary attributes (`prim_un_adj`)**: Any 0-argument adjective in `adj_expr` (`Vr ∉ pt`) can appear pre-nominally (`even prime natural number n`).
2. **Multi-subject predicates (`prim_m_adj`, `prim_m_ver`)**: Any predicate whose first `Vr` slot follows a preposition (and is not followed by `and`), such as `parallel to Vr` or `disjoint with Vr`, yields an $m$-predicate (`l, m are parallel`, `A, B, C are pairwise disjoint`) expanded via `Tag DMS` (adjacent chain $t_i \sim t_{i+1}$, $O(k)$ atoms) or `Tag DMP` (all pairs $t_i \sim t_j$ for $i < j$, $O(k^2)$ atoms).
3. **Possessive `has`-predicates (`prim_of_ntn`)**: Any notion or definite noun whose first `Vr` slot follows `of` (`divisor Nm of Vr`, `domain Nm of Vr`) automatically supports `N has a prime divisor p` and `every set of a finite cardinality`, inverted by putting the possessor back into the `of`-slot (`∃p, DivisorOf(p, N) ∧ isPrime(p)`).

### 2.3 Quantifier Scoping, Local Validity, and the Calculus of Text Correctness (CTC)

1. **In-situ Quantifiers (`qu_notion :: FTL MTerm`)**: Quantified noun phrases (`every member M of some committee C`) are parsed directly inside term positions as pairs `(Formula -> Formula, [Formula])`, accumulating a quantifier-prefix continuation `q` that lifts outside atomic predicates before right-attributes (`such that ...`) are lowered (`Alice/ForTheL/Phrase.hs:80-84`, `181-196`).
2. **Directed Local Images (`forthel.pdf`, §2.2.2)**: To type-check ("ontologically check") partial operations like $\frac{xy}{x}$ inside $\forall x (x \in \mathbb{R}^+ \supset \dots)$ *without* skolemizing or splitting the formula, Paskevich defines the **directed local image** $\langle\!\vert U \vert\!\rangle^F_\pi$, which collects only textual-predecessor guards along the path $\pi$ (converting both $\forall x$ and $\exists x$ binders along $\pi$ into $\forall x$). Theorem 2.2.12 proves that replacing a subformula by a locally equivalent one preserves all directed local properties at outer positions.
3. **Ontological Checker & Evidence Collector (`Alice/Core/Check.hs`, `Alice/Core/Info.hs`)**:
   - Every term/atom node `Trm` carries an annotation list `trInfo :: [Formula]` with tags: `DEQ` (definitional expansion), `DIM` (implicational/sortal evidence literals accumulated by forward matching via `trigger`), `DOR` (negative/disjunctive literals).
   - `fillDef` walks each formula left-to-right, matching every symbol against preceding `Signature`/`Definition` headers (`Tag DHD`). It first tries `rapid gs` (0-cost syntactic lookup in `trInfo` literals) and only invokes the `Reasoner` (`testDef True`, default 1s timeout, depth 3) when `rapid` cannot discharge a domain guard.
4. **Thesis Reduction & Reasoner (`Alice/Core/Verify.hs`, `Alice/Core/Thesis.hs`, `Alice/Core/Reason.hs`)**:
   - `vLoop` implements CTC (`Γ ⊢_G Δ`): assumptions strip matching universal/implicational prefixes of the current `thesis` (`splitTh`, `tmInst`), affirmations wipe proved conjuncts (`tmWipe`), `Case H` branches prove `H ⊃ G` and leave `G ∨ H` as the residual thesis (so exhaustive cases leave `G ∨ H_1 ∨ … ∨ H_k`, proved purely propositionally!).
   - `reason` splits goals (`splitG`), checks `reduce` against `trInfo` evidence, calls the external FOL ATP (`Moses`, `SPASS`, `E`, `Vampire`, `Prover9`) via TPTP/DFG export, and on failure unfolds one layer of local `DEQ` definitions (`Alice/Core/Unfold.hs`) up to depth `IIdpth` (default 7).

---

## 3. Naproche (2009) and Isabelle/Naproche (2018–2021)

Reading both generations of Naproche clarifies an essential architectural fact that secondary summaries often blur:

1. **Naproche 1.0 (Bonn/Duisburg-Essen, 2008–2013; Cramer et al. 2010)** used a Prolog DCG parser to build **Proof Representation Structures (PRSs)**—an extension of Kamp & Reyle's Discourse Representation Structures (DRSs) adding `math_id(d, m)` (binding discourse referents $d_i$ to symbolic terms/formulas $m_j$), `holds(d)`, dynamic assumption boxes $A \Rightarrow B$ retracted by `thus`/`qed`, and exclusive disjunctions `><(A_1, …, A_n)`. PRSs solved dynamic cross-sentential anaphora ("Let $n$ be an integer. Suppose it is even. Then $n = 2k$...") cleanly via DRS accessibility.
2. **Naproche-SAD / Isabelle/Naproche (2017–2021; Frerix, Koepke, De Lon, Schütz, Wenzel)** abandoned the Prolog PRS implementation in favor of extending Paskevich's Haskell SAD (`ForTheL` + `.ftl.tex` LaTeX dialect + Kelley–Morse set-comprehension terms `{x | φ}`) and wiring it as a TCP server into Isabelle/PIDE (`forthel_file`).
3. **Crucial limitation verified in primary source (`De Lon et al. 2021`, pp. 615, 622)**:
   > *"From the perspective of logic, there is no connection of Naproche with Isabelle/Sledgehammer or any other Isabelle/HOL tools."* (p. 615)
   > *"A lot of technical Isabelle infrastructure is re-used by Isabelle/Naproche, but there is presently no connection to Isabelle/HOL..."* (p. 622)

   Isabelle/Naproche reuses Isabelle/jEdit's UI and process manager to invoke external untrusted FOL provers (`E Prover 2.5`, `SPASS`, `Vampire`) over untyped TPTP obligations with soft-type predicates (`aNaturalNumber(W0)`). **It has no kernel proof reconstruction and cannot import Isabelle/HOL's library.** Every formalization in Naproche must axiomatize sets, numbers, functions, and algebra from scratch (and as De Lon et al. note on p. 617, authors have to insert commented-out `Contradiction` probes to check whether their ad-hoc axioms are inconsistent!).

---

## 4. Architectural Consequences for `ochevidnost` (Russian → Lean 4 + Mathlib)

Moving from English ForTheL/Naproche-SAD (untyped FOL + external ATP) to **Controlled Mathematical Russian elaborating to Lean 4 + Mathlib** changes four foundational invariants at once:

| Dimension | ForTheL / Isabelle-Naproche | `ochevidnost` (Russian → Lean 4 + Mathlib) |
| :--- | :--- | :--- |
| **Surface Morphology** | Analytic English: fixed SVO order, prepositions (`of`, `to`, `with`, `in`), manual `[set/-s]` token groups, articles `a`/`the` distinguish class vs definite function. | Synthetic Russian: **no articles**, free constituent order (esp. inverted definitions `<Inst> называется <Nom>`), 6 cases × 2 numbers × 3 genders + participles carry grammatical role and agreement. |
| **Target Foundation** | Untyped 1-sorted FOL (`x ε N(p)` soft predicates); no kernel proof object; axioms written per file. | **Calculus of Inductive Constructions (Lean 4)** + **Mathlib**: types (`Type u`), `Sort`-valued propositions (`Prop`), bundled structures (`MetricSpace`), typeclasses (`[MetricSpace X]`), subtypes/`Set X`, coercions (`CoeSort`, `Subtype.val`). |
| **Ontological Check** | Separate runtime FOL obligations (`Γ ⊢ ⟨|guard|⟩`) sent to `E Prover` before proving. | **Unified with Lean 4 elaboration & typeclass synthesis**: well-typedness is enforced by the Lean kernel; partial operations (`x / y`, `Set` membership, subtype projections) either elaborate via total Mathlib conventions or synthesize explicit proof arguments (`by ochevidno`). |
| **Information Base & Evidence Engine** | ~100–300 lines of local FOL axioms; untrusted TPTP prover (`E`/`SPASS`). | **Mathlib** as Glushkov's *информационная база*; Lean's kernel confirms every step via a deterministic budgeted `ochevidno` tactic portfolio (plus finite counterexample/refutation search on failure). |

### Specific SAD Failure Modes We Must Not Inherit

1. **Exponential Backtracking in `CPM` (`Alice/Parser/Base.hs`)**: SAD's naive `mplus` parser combinators re-parse `term` across every pattern in `ntn_expr`/`adj_expr`/`ver_expr`. With Russian case syncretism (e.g., *функции* is simultaneously `gen-sg`, `dat-sg`, `prep-sg`, `nom-pl`, `acc-pl` of *функция*), naive backtracking blows up on nested genitive chains (*множество всех непрерывных действительных функций*). We need **morphological feature-unification (case/number/gender bitmasks)** plus memoized chart/packrat or typed-earley parsing.
2. **Article-Dependence (`a` vs `the` in `Pattern.hs:153-168`)**: ForTheL tells a class noun (`a divisor of x` → relation `aDivisorOf(v, x)`) apart from a definite function (`the gcd of x and y` → equality `v = fGcd(x, y)`) solely by the English article `a/an` vs `the`! Russian has **no articles**. In Russian mathematical prose, functionality/uniqueness is signaled either lexically/semantically (the head noun was defined via `единственный` or functional equation `C = A ∪ B` / `ρ(x, y)`), syntactically (appositive symbolic binding `пара (X, ρ)`, `символом ∅`), or by Instrumental vs Nominative frame in definitions (`Суммой множеств A и B называется множество C = A ∪ B`).
3. **Flat Untyped Universe (`x ε Set`) vs Lean Universe/Carrier Stratification**: In Lean 4 + Mathlib, «множество $X$» in Chapter II of Kolmogorov–Fomin («Метрическим пространством называется пара $(X, \rho)$, состоящая из некоторого множества $X$ элементов...») denotes the **carrier type** `(X : Type u)` (so points have type `x y : X` and $\rho : X \to X \to \mathbb{R}$), whereas «подмножество $A$ множества $X$» (or Chapter I's boolean operations $A \cup B, A \cap B, A \setminus B$ inside a fixed ambient $S$) denotes `(A B : Set X)`! A Russian-to-Lean elaborator must distinguish **sortal carrier nouns** (`множество X` with no ambient superset → `X : Type _`, vs `подмножество A множества X` / `множество точек в X` → `A : Set X`) by tracking carrier scope in the discourse context.
