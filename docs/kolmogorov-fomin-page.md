# First Hard Problem: Controlled Mathematical Russian on One Real Page of Колмогоров–Фомин

## 1. Primary Text Checked

**Primary source:** А. Н. Колмогоров, С. В. Фомин, *Элементы теории функций и функционального анализа*, 7-е изд., М.: ФИЗМАТЛИТ, 2009, ISBN 978-5-9221-0266-7 (reprinting the canonical 6th Nauka edition of 1989).

We inspect **the entire first page of Глава II («Метрические и топологические пространства», § 1 «Понятие метрического пространства», п. 1 «Определение и основные примеры», с. 54)** verbatim from the typeset page, and cross-check it against **the first page of Глава I («Элементы теории множеств», § 1 «Понятие множества. Операции над множествами», с. 17)** and **the facing continuation page (с. 55)** so that proof steps, pre-typing conventions, and explicit uses of *«очевидно»* are accounted for alongside structural definitions.

### 1.1 Verbatim Text of Page 54 (Глава II, first page)

```text
ГЛАВА II
МЕТРИЧЕСКИЕ И ТОПОЛОГИЧЕСКИЕ ПРОСТРАНСТВА

§ 1. Понятие метрического пространства

1. Определение и основные примеры.
[S1] Одной из важных операций анализа является предельный переход.
[S2] В основе этой операции лежит тот факт, что на числовой прямой определено
     расстояние от одной точки до другой.
[S3] Многие фундаментальные факты анализа не связаны с алгебраической природой
     действительных чисел (т. е. с тем, что они образуют поле), а опираются
     лишь на понятие расстояния.
[S4] Обобщая представление о действительных числах как о множестве, в котором
     введено расстояние между элементами, мы приходим к понятию метрического
     пространства — одному из важнейших понятий современной математики.
[S5] Ниже мы изложим основные факты теории метрических пространств и их
     обобщения — топологических пространств.
[S6] Результаты этой главы существенны для всего дальнейшего изложения.

[S7] Определение. Метрическим пространством называется пара (X, ρ), состоящая
     из некоторого множества (пространства) X элементов (точек) и расстояния,
     т. е. однозначной, неотрицательной, действительной функции ρ(x, y),
     определенной для любых x и y из X и подчиненной следующим трем аксиомам:
     [A1] 1) ρ(x, y) = 0 тогда и только тогда, когда x = y,
     [A2] 2) ρ(x, y) = ρ(y, x) (аксиома симметрии),
     [A3] 3) ρ(x, z) ⩽ ρ(x, y) + ρ(y, z) (аксиома треугольника).

[S8] Само метрическое пространство, т. е. пару (X, ρ), мы будем обозначать,
     как правило, одной буквой:
         R = (X, ρ).

[S9] В случаях, когда недоразумения исключены, мы будем зачастую обозначать
     метрическое пространство тем же символом, что и сам «запас точек» X.

[S10] Приведем примеры метрических пространств.
[S11] Некоторые из этих пространств играют в анализе весьма важную роль.
```

### 1.2 Supplementary Sentence Forms from Page 55 (Immediate Continuation) and Page 17 (Глава I, first page)

Because page 54 opens a chapter, its formal core is a bundled structure definition (`[S7]` + `[A1]–[A3]`) plus two notation/coercion declarations (`[S8]`, `[S9]`). On the immediately facing page (с. 55) and on the opening page of Chapter I (с. 17), Kolmogorov and Fomin deploy the remaining core sentence forms of Russian textbook mathematics:

- **`[KF-I.17.3]` Pre-typing declaration:** *«Множества мы будем обозначать прописными буквами $A, B, \dots$, а их элементы — малыми $a, b, \dots$»*
- **`[KF-I.17.4]` Symbolic relation synonym:** *«Утверждение «элемент $a$ принадлежит множеству $A$» символически записывается так: $a \in A$ (или $A \ni a$); запись $a \notin A$ (или $A \not\ni a$) означает, что элемент $a$ не принадлежит $A$.»*
- **`[KF-I.17.5]` Conditional relational definition:** *«Если все элементы, из которых состоит $A$, входят и в $B$ (причем случай $A = B$ не исключается), то мы называем $A$ подмножеством множества $B$ и пишем $A \subset B$.»*
- **`[KF-I.17.10]` Universal proposition:** *«Любое множество содержит $\varnothing$ в качестве подмножества.»*
- **`[KF-I.17.11]` Plural predicate definition with adjective complement:** *«Подмножества некоторого множества, отличные от него самого и от $\varnothing$, называются собственными.»*
- **`[KF-II.55.1]` Gerundive construction (`Положив ... мы получим, очевидно, ...`):** *«1. Положив для элементов произвольного множества $\rho(x, y) = \begin{cases} 0, & \text{если } x = y, \\ 1, & \text{если } x \neq y, \end{cases}$ мы получим, очевидно, метрическое пространство. Его можно назвать пространством изолированных точек.»*
- **`[KF-II.55.2]` Bundled `с + Inst` instance claim:** *«2. Множество действительных чисел с расстоянием $\rho(x, y) = |x - y|$ образует метрическое пространство $\mathbb{R}^1$.»*
- **`[KF-II.55.4–9]` Explicit obviousness split + proof goal + `Пусть` + `Полагая`:** *«Справедливость аксиом 1) и 2) для $\mathbb{R}^n$ очевидна. Покажем, что в $\mathbb{R}^n$ выполнена и аксиома треугольника. Пусть $x = (x_1, \dots, x_n), y = (y_1, \dots, y_n), z = (z_1, \dots, z_n)$; тогда аксиома треугольника записывается в виде ... Полагая $y_k - x_k = a_k, z_k - y_k = b_k$, получаем $z_k - x_k = a_k + b_k$, а неравенство (2) принимает при этом вид ... Но это неравенство сразу следует из известного неравенства Коши–Буняковского ...»*

---

## 2. Classification of Every Sentence Form on Page 54 (and Facing Forms)

A controlled mathematical Russian language (`Язык очевидности`, `.och`) must make an explicit, non-cheating decision on prose commentary vs formal declarations:

1. **Expository / Motivational Prose (`[S1]–[S6]`, `[S10]–[S11]`):** Meta-mathematical prose explaining *why* a definition is introduced or *what* will appear later in the chapter. Following Isabelle/Naproche's `.ftl.tex` convention (`De Lon et al. 2021`, §5.2), expository paragraphs sit outside formal blocks (or in `Замечание.` / prose blocks) and elaborate to Lean doc-comments `/-- ... -/`. We **never** pretend to extract formal axioms from historical/motivational remarks like `[S3]` (*«Многие фундаментальные факты анализа не связаны с алгебраической природой действительных чисел...»*). Even so, Section 3.1 below records the syntactic form of `[S1]–[S6]` and `[S10]–[S11]` so not a single sentence on page 54 is skipped.
2. **In-Scope Controlled Russian Sentence Forms (Elaborated to Lean 4):**

| Form ID | Russian Sentence Template | Page Witness | Lean 4 Target Construct |
| :--- | :--- | :--- | :--- |
| **F1. Structure / Notion Definition (`<Inst> называется <Nom>`)** | `<NP:instr> называется <NP:nom>, состоящая из <NP:gen> и <NP:gen>, подчиненной аксиомам: 1) ...` | `[S7]` (p. 54) | `structure` / `class` declaration + dynamic lexicon registration of `<NP:instr>` head |
| **F2. Inverted Active Definition (`называем <Acc> <Inst>`)** | `Если <Stmt>, то мы называем <Var:acc> <NP:instr> [и пишем <SymRel>]` | `[KF-I.17.5]` (p. 17), `Назовем ...` (p. 18) | `def` (`Prop` or term) + dynamic lexicon registration + `notation` / `scoped infix` |
| **F3. Adjectival Property Definition (`<Nom-pl> ... называются <Adj:instr-pl>`)** | `<NP:nom>, <ParticipleClause>, называются <Adj:instr>` | `[KF-I.17.11]` (p. 17) | Unary predicate `def IsProper ... : Prop` + dynamic adjective primitive |
| **F4. Enumerated Axiom / Property Clause** | `k) <Formula> тогда и только тогда, когда <Formula> [(<NP:nom>)]` | `[A1]–[A3]` (p. 54) | Named `Prop` field inside enclosing `structure`/`class` (with Russian label alias, e.g. `аксиома_симметрии`) |
| **F5. Pre-Typing / Variable Sort Convention** | `<NP:acc-pl> мы будем обозначать [прописными\|малыми] буквами <Vars>` / `<NP:acc> будем обозначать одной буквой: <Var> = <Tuple>` | `[S8]` (p. 54), `[KF-I.17.3]` (p. 17) | Updates parser `PreTypedVars` table (`variable (X : Type _)`, `R : MetricSpaceBundle`) |
| **F6. Coercion / Abuse-of-Notation Declaration** | `... мы будем [зачастую] обозначать <NP₁:acc> тем же символом, что и <NP₂:acc> <Var>` | `[S9]` (p. 54) | Emits `instance : CoeSort MetricSpaceBundle (Type u)` (or unbundles `[MetricSpace X]` in subsequent sections) |
| **F7. Symbolic Synonym Declaration** | `Утверждение «<Phrase>» символически записывается так: <Sym>` / `Обозначим <NP:acc> символом <Sym>` | `[KF-I.17.4, 9]` (p. 17), p. 56 | Macro/pattern entry in dynamic `SymRel` / `SymConst` table |
| **F8. Universal / Instance Proposition (`образует` / `содержит`)** | `<NP:nom> [с <NP:instr>] образует <NP:acc>` / `Любое <NP:nom> <Verb> <NP:acc>` | `[KF-II.55.2]` (p. 55), `[KF-I.17.10]` (p. 17) | `def` / `instance` / `theorem` constructing a structure value or proving `∀ x : T, P x` |
| **F9. Assumption & Local Let-Binding (`Пусть` / `Положив` / `Полагая`)** | `Пусть <Bindings>; тогда <Stmt>` / `Полагая <Eqs>, получаем <Stmt>` | `[KF-II.55.1, 6, 7]` (p. 55), p. 18 | `intro` / section `variable` binders (`Пусть`) and local `let` / `set` definitions (`Полагая` / `Положив`) |
| **F10. Subgoal & Obviousness Judgement (`Покажем, что` / `очевидна` / `следует из`)** | `Справедливость <NP:gen> очевидна.` / `Покажем, что <Stmt>.` / `Но это ... следует из <NP:gen>.` | `[KF-II.55.4, 5, 8]` (p. 55) | `have : <Goal> := by ochevidno` / `suffices` subproof block / `by ochevidno [<LemmaRef>]` |

---

## 3. Sentence-by-Sentence and Noun-Phrase Analysis of Page 54

### 3.1 Expository Sentences (`[S1]–[S6]`, `[S10]–[S11]`)

Even in the expository opening paragraph, Russian case frames follow completely regular grammatical patterns that also appear inside formal proofs:

- **`[S1]`**: *«Одной из важных операций анализа является предельный переход.»*
  - *Одной из важных операций анализа* (`instr-sg.f` of `один` + `из` + `gen-pl` `операций` + adnominal `gen-sg` `анализа`) governed by copula *является* ("is") + subject *предельный переход* (`nom-sg.m`). Note the **inverted Russian copular order**: `Predicate(Instr) + является + Subject(Nom)`.
- **`[S2]`**: *«В основе этой операции лежит тот факт, что на числовой прямой определено расстояние от одной точки до другой.»*
  - Embedded formal-shaped clause: `на числовой прямой` (`на` + `prep-sg.f`: ambient domain $\mathbb{R}$) + short passive participle `определено` (`neut-sg`, agreeing with `расстояние`) + `расстояние` (`nom-sg.n`) + `от одной точки` (`от` + `gen-sg.f`: first argument) + `до другой` (`до` + `gen-sg.f`: second argument).
- **`[S3]`**: *«Многие фундаментальные факты анализа не связаны с алгебраической природой действительных чисел (т. е. с тем, что они образуют поле), а опираются лишь на понятие расстояния.»*
  - Embedded algebraic clause `они образуют поле`: `они` (`nom-pl`, anaphoric to `действительных чисел` = $\mathbb{R}$) + `образуют` + `поле` (`acc-sg.n` → `Field ℝ`).
- **`[S4]`–`[S6]`, `[S10]`–`[S11]`**: Discourse framing (`Обобщая ... мы приходим к понятию метрического пространства`, `Ниже мы изложим...`, `Приведем примеры метрических пространств`).

### 3.2 Complete Morphological & Lean-Binding Trace of `[S7]`, `[A1]–[A3]`, `[S8]`, `[S9]`

Here is **every noun phrase** in the formal heart of page 54 (`[S7]` through `[S9]`), with its exact Russian morphological cell and how it binds to a Lean 4 term.

#### Sentence `[S7]` (The Definition of Metric Space)

> *Определение. Метрическим пространством называется пара $(X, \rho)$, состоящая из некоторого множества (пространства) $X$ элементов (точек) и расстояния, т. е. однозначной, неотрицательной, действительной функции $\rho(x, y)$, определенной для любых $x$ и $y$ из $X$ и подчиненной следующим трем аксиомам:*

| # | Russian Noun Phrase / Participial Head | Lemma & Gender | Case · Num | Governor / Trigger | Lean 4 Binding & Semantic Role |
| :- | :--- | :--- | :--- | :--- | :--- |
| 1 | *Метрическим пространством* | `метрическое пространство` (n, `-ство`) | `instr-sg` | `называется` (valency: `Nom` + `Instr`) | **Definiendum (`structure` / notion head)**: introduces new structure `MetricSpaceBundle` (Russian notion key `метрическое пространство`). Because it is in **Instrumental**, it is unambiguously the *new name*, even though it precedes the verb! |
| 2 | *пара $(X, \rho)$* | `пара` (f, decl1) + appositive tuple $(X, \rho)$ | `nom-sg` | Grammatical subject of `называется` | **Definiens carrier skeleton**: unpacks positional projections `X` (field 1) and `ρ` (field 2) of the defined bundle. |
| 3 | *состоящая из ...* | `состоять` (act. pres. ptcp `состоящий`) | `nom-sg.f` | Agrees in `(nom, sg, f)` with `пара` | **Record-field destructor**: `состоящая из A и B` elaborates `A` and `B` as consecutive dependent fields of the record `(X, ρ)`. |
| 4 | *некоторого множества (пространства) $X$* | `множество` (n) [parenthetical alias `пространство` (n)] + var `X` | `gen-sg` | Preposition `из` (`состоять из + Gen`) | **Type-universe field binder**: `(X : Type u)`. Parenthetical `(пространства)` registers lexical synonym `пространство` $\mapsto$ carrier `X` within this theory scope. |
| 5 | *элементов (точек)* | `элемент` (m) [parenthetical alias `точка` (f)] | `gen-pl` | Adnominal Genitive on `множества X` | **Element-sort alias registration**: registers `элемент [множества X]` and `точка [пространства X]` in the dynamic lexicon as carrier-membership typing `(_ : X)`. |
| 6 | *расстояния* | `расстояние` (n, `-ие`) | `gen-sg` | Coordinated under `состоящая из ... и + Gen` | **Named projection alias**: binds Russian definite/possessed noun `расстояние` (and later `с расстоянием ρ`) to field `ρ`. |
| 7 | *т. е. однозначной, неотрицательной, действительной функции $\rho(x, y)$* | `функция` (f, `-ия`) + 3 left `gen-sg.f` adjectives + app `ρ(x, y)` | `gen-sg` | Apposition (`т. е.`) to `расстояния`, preserving `gen-sg`! | **Function field type + bundled positivity invariant**:<br>• `однозначной функции ρ(x, y)` + `действительной` $\mapsto$ total function field `ρ : X → X → ℝ` (in CIC, single-valuedness `однозначной` is absorbed by function typing `→`, rather than a relation `Set (X × X × ℝ)`).<br>• `неотрицательной` (non-type-level value restriction on codomain `ℝ`) $\mapsto$ generates implicit positivity field `dist_nonneg : ∀ x y : X, 0 ≤ ρ x y`! |
| 8 | *определенной для любых $x$ и $y$ из $X$* | Pass. past ptcp `определенный` (`gen-sg.f`) + `для` + `любых` (`gen-pl`) + `x, y` + `из` + `X` (`gen`/indecl) | `gen-sg.f` ptcp; `gen-pl` quantifier; `из + Gen` | Agrees in `(gen, sg, f)` with `функции`! | **Domain binder resolution**: fixes the domain arity of `ρ` to `(x : X) → (y : X) → ℝ`, and scopes universal variables `(x y : X)` across the coordinated participle's axioms! |
| 9 | *и подчиненной следующим трем аксиомам:* | Pass. past ptcp `подчиненный` (`gen-sg.f`) + `следующим трем аксиомам` (`dat-pl`) | `gen-sg.f` ptcp; `dat-pl` object | Agrees in `(gen, sg, f)` with `функции`; `подчиненный + Dat` | **Axiom-field block opener**: attaches the enumerated propositions `[A1]–[A3]` (quantified over the active domain variables `x, y, z : X` of `ρ`) as `Prop` fields of `MetricSpaceBundle`. |

> **Look at morphological agreement doing real disambiguation work in `[S7]`:**
> Between `множества X` (`gen-sg.n`), `элементов` (`gen-pl.m`), `расстояния` (`gen-sg.n`), and `функции ρ(x, y)` (`gen-sg.f`), **only `функции` is feminine singular (`gen-sg.f`)**! Both participles `определенной` (`gen-sg.f`) and `подчиненной` (`gen-sg.f`) carry feminine singular endings `-ой`, which **grammatically forces** them to attach to `функции ρ(x, y)` and forbids attaching them to `множества` (neuter `-ого`), `расстояния` (neuter `-ого`), or `элементов` (plural `-ых`). In English ForTheL ("a function $\rho(x, y)$ defined for all $x, y$ in $X$ and subject to..."), participial attachment is purely positional; in Russian, `(case, number, gender)` agreement resolves the attachment deterministically.

#### Clauses `[A1]–[A3]` (The Three Metric Space Axioms)

| Clause | Verbatim Text | NP / Case Features | Lean 4 Field Elaboration |
| :--- | :--- | :--- | :--- |
| **`[A1]`** | `1) ρ(x, y) = 0 тогда и только тогда, когда x = y,` | Biconditional `тогда и только тогда, когда`; `x, y` inherit sort `X` from `ρ : X → X → ℝ` | `eq_of_dist_eq_zero : ∀ x y : X, ρ x y = 0 ↔ x = y` |
| **`[A2]`** | `2) ρ(x, y) = ρ(y, x) (аксиома симметрии),` | Parenthetical label: `аксиома` (`nom-sg.f`) + `симметрии` (`gen-sg.f`, Genitive of specification) | `dist_comm : ∀ x y : X, ρ x y = ρ y x` (aliased in Russian lexicon as `аксиома_симметрии`) |
| **`[A3]`** | `3) ρ(x, z) ⩽ ρ(x, y) + ρ(y, z) (аксиома треугольника).` | Fresh variable `z` unified to sort `X` by 2nd arg of `ρ(x, z)`; label `аксиома` (`nom-sg.f`) + `треугольника` (`gen-sg.m`) | `dist_triangle : ∀ x y z : X, ρ x z ≤ ρ x y + ρ y z` (aliased as `аксиома_треугольника`) |

*(Crucial Mathematical Audit on `[S7]` + `[A1]–[A3]`!)* Look closely at *неотрицательной* in `[S7]`: on page 54, Kolmogorov and Fomin build $\rho(x, y) \ge 0$ directly into the adjective *неотрицательной* modifying *функции* (though as exercises in metric space courses note, $\rho(x, y) \ge 0$ is actually derivable from `[A1]–[A3]` via $0 = \rho(x, x) \le \rho(x, y) + \rho(y, x) = 2\rho(x, y)$!). If an elaborator dropped Russian left-adjectives on function codomains, it would silently change whether `dist_nonneg` is a structure obligation or a derived lemma. Our elaborator **must** translate every semantic left-adjective (`неотрицательной`) into an explicit Lean obligation (`∀ x y : X, 0 ≤ ρ x y`), and our evidence engine can also prove the redundancy theorem!

#### Sentences `[S8]` and `[S9]` (Bundled Naming vs Carrier Coercion)

| # | Verbatim Phrase | Case · Num | Syntactic Trigger | Lean 4 Elaboration |
| :- | :--- | :--- | :--- | :--- |
| **`[S8]`** | *Само метрическое пространство, т. е. пару $(X, \rho)$,* | `acc-sg.n` (`пространство`), `acc-sg.f` (`пару` — **unambiguous `acc-sg` `-у`!**) | Direct object of transitive `будем обозначать` | Identifies target sort `MetricSpaceBundle` (note `пару` in Accusative `-у` proves `метрическое пространство` here is `acc-sg`, not `nom-sg`!). |
| **`[S8]`** | *одной буквой: $R = (X, \rho)$.* | `instr-sg.f` (`одной буквой`) | Means/instrument of `обозначать + Acc + Instr` | Registers pre-typed variable convention `R : MetricSpaceBundle` and constructor equation `R = ⟨X, ρ, ...⟩`. |
| **`[S9]`** | *В случаях, когда недоразумения исключены,* | `в` + `prep-pl.m` (`случаях`); `nom-pl.n` (`недоразумения`) + short pass. ptcp `исключены` (`pl`) | Pragmatic discourse guard ("when unambiguous") | Checked by Lean's typeclass/coercion coherence checker (an ambiguous coercion fails Lean elaboration rather than silently corrupting proofs). |
| **`[S9]`** | *обозначать метрическое пространство тем же символом, что и сам «запас точек» $X$.* | `метрическое пространство` (`acc-sg.n`), `тем же символом` (`instr-sg.m`), `сам «запас точек» X` (`acc-sg.m` + `gen-pl.f`) | Comparative identity frame `обозначать <Acc₁> тем же символом, что и <Acc₂>` | Generates `instance : CoeSort MetricSpaceBundle (Type u) := ⟨MetricSpaceBundle.X⟩` (and bridges to Mathlib's unbundled `[MetricSpace X]` class!). |

---

## 4. Complete Case-to-Lean Term Binding Specification

Across Russian mathematical prose, a noun phrase $\mathrm{NP} = [\text{Det/Quant}]\;\{\text{Adj}^*\}\;\text{HeadNoun}\;[\text{SymNames}]\;\{\text{GenNP} \mid \text{PP} \mid \text{PtcpClause}\}$ carries a morphological feature bundle `(case, number, gender, animacy)`. Unlike English ForTheL—which relies on fixed word order and articles `a`/`the`—Russian maps `(preposition?, governor, case)` to **typed binding operators in Lean 4**:

### 4.1 The Six Cases and Their Lean 4 Elaborations

| Russian Case | Bare (Prepositionless) Syntactic Contexts | Prepositional Contexts | Lean 4 Term / Binder Elaboration |
| :--- | :--- | :--- | :--- |
| **1. Именительный (Nominative)** | • Subject of assertion (`Любое множество A содержит ...`, `Множество ℝ¹ образует ...`)<br>• Definiens subject in inverted passive definition (`<Inst> называется пара (X, ρ)`)<br>• Bound introduction after `Пусть` (`Пусть X — множество`, `Пусть элемент x принадлежит A`)<br>• Existential subject (`Существует точка x ∈ X`) | *(Never governed by non-idiomatic prepositions; idiomatic `что за` absent in math prose)* | • `Пусть <Nom>`: **Context / `intro` binder** `(x : T)` or hypothesis `(hx : x ∈ A)`<br>• Quantified subject (`Любое / Каждое / Всякое <Nom>`): **Universal Π-binder** `∀ (x : T), ...`<br>• Existential (`Существует <Nom>`): **Sigma / `Exists`** `∃ (x : T), ...`<br>• Passive `называется` subject: **Definiens carrier / underlying type** of the new `def`/`structure` |
| **2. Родительный (Genitive)** | • **Adnominal type/container parameter** (`элемент множества X`, `подмножество множества B`, `пространство функций`)<br>• **Adnominal projection / possession** (`метрика пространства R`, `левая часть равенства`)<br>• **Subject of negated existence** (`не существует точки x`, `множество не содержит ни одного элемента`)<br>• **Paucal/cardinal numeral complement** (`два элемента`, `трех аксиом`, `любого числа множеств`) | • `для` + `любого / каждого / всех` + `Gen`: **Universal quantifier** (`для любых x и y из X`)<br>• `из` + `Gen`: **Carrier/domain source** (`x из X` $\mapsto$ `x : X` or `x ∈ X`; `состоящая из A и B` $\mapsto$ product/record fields)<br>• `от` + `Gen` [`до` + `Gen`]: **Function/operator argument** (`зависящий от ε`, `расстояние от x до y`, `отличные от ∅` $\mapsto$ `≠ ∅`)<br>• `без` + `Gen`: **Restriction / nonzero guard** (`множество без нуля`, `делится без остатка`)<br>• `в силу` / `из` + `Gen`: **Proof justification (`by`)** (`в силу неравенства (4)` $\mapsto$ `by ochevidno [ineq_4]`) | **Three distinct Genitive elaboration modes** selected by head-noun signature:<br>1. **Parameter application**: if head noun $H$ has signature `H : Param → Sort*` (e.g. `Set α`, `элемент X`), adnominal `Gen` fills `Param` (`Set B`, `x : X`).<br>2. **Field projection**: if head noun $f$ is a functional projection of structure $S$ (`расстояние пространства R`), adnominal `Gen` elaborates to `R.ρ`.<br>3. **Quantifier / Negation scope**: `для всех <Gen>` $\mapsto$ `∀ (x : T), ...`; `не существует <Gen>` $\mapsto$ `¬ ∃ (x : T), ...` |
| **3. Дательный (Dative)** | • **2nd argument of relational adjectives/participles/verbs**:<br>  – `принадлежит множеству A` $\mapsto$ `x ∈ A`<br>  – `равен / равна / равно нулю` $\mapsto$ `... = 0`<br>  – `подчиненной аксиомам` $\mapsto$ record `Prop` fields<br>  – `изоморфно пространству Y` $\mapsto$ `X ≃ᵢ Y`<br>  – `удовлетворяющие условию (P)` $\mapsto$ `{x // P x}` or `hx : P x`<br>  – `соответствует элемент y` $\mapsto$ relational/functional image | • `к` + `Dat`: **Limit / convergence / application target** (`сходится к точке a` $\mapsto$ `Tendsto u atTop (nhds a)`; `применим теорему к x` $\mapsto$ `thm x`)<br>• `по` + `Dat`: **Proof tactic / induction / definition / index** (`по определению` $\mapsto$ `rfl`/unfold; `по индукции` $\mapsto$ `induction`; `сумма по всем k` $\mapsto$ `∑ k, ...`) | **Governed argument slot** of a registered relational verb/adjective/participle (`DatSlot` in lexicon frame), or **proof-method / big-operator index** under `по + Dat` |
| **4. Винительный (Accusative)** | • **Direct object of imperative / cohortative constructions**:<br>  – `Рассмотрим множество X` / `Возьмем точку x` $\mapsto$ `let`/`obtain`/`intro`<br>  – `Покажем / Докажем равенство ...` $\mapsto$ `have` subgoal<br>• **Definiens target in active `назовем <Inst> <Acc>`** (`Назовем пересечением ... множество ...`) or object in `называем <Acc> <Inst>` (`называем A подмножеством`)<br>• **Object of `образует` / `содержит`** (`образует метрическое пространство`) | • `в` + `Acc`: **Codomain / target of mapping or inclusion** (`отображение X в Y` $\mapsto$ `X → Y`; `входят в B` $\mapsto$ `∈ B`; `в виде` $\mapsto$ rewrite target)<br>• `на` + `Acc`: **Division / surjective target / group action** (`делится на 6` $\mapsto$ `6 ∣ n`; `отображение на Y` $\mapsto$ `Surjective f`)<br>• `через` + `Acc`: **Symbolic `let`-binding** (`Обозначим через l₂ пространство ...` $\mapsto$ `def l2 := ...`) | • Cohortative `Рассмотрим / Возьмем <Acc>`: **Witness/context introduction**<br>• `в + Acc` vs `в + Prep`: **Directional codomain (`X → Y`)** vs **Locative ambient context**!<br>• `через + Acc`: **Identifier binding** (`def`/`let` LHS) |
| **5. Творительный (Instrumental)** | • **Definitional predicate nominal (`называется` / `является` / `служит` + `Instr`)**:<br>  – `Метрическим пространством называется пара (X, ρ)`<br>  – `называются собственными`<br>  – `точками которого служат последовательности`<br>• **Symbolic notation / formula means (`обозначать` / `определим` + `Instr`)**:<br>  – `обозначать символом ∅`<br>  – `определим расстояние формулой ρ₁(x,y) = ...`<br>• **Algebraic transformation means**: `заменой переменных` | • **`с` / `со` + `Instr`**: **Bundled structure / Sigma / `with`-enrichment** (`множество ℝ с расстоянием ρ(x, y) = \|x - y\|` $\mapsto$ `{ X := ℝ, ρ := fun x y => \|x - y\|, ... }`!)<br>• **`между` + `Instr`**: **Symmetric binary domain** (`расстояние между элементами x и y` $\mapsto$ symmetric `X → X → ℝ`)<br>• `над` + `Instr` / `под` + `Instr`: **Base ring/field or operation domain** (`векторное пространство над полем K` $\mapsto$ `[Field K] [Module K V]`; `операции над множествами`) | **Three signature roles unique to Russian Instrumental:**<br>1. **New-Symbol Marker (`DefHead`)** under `называется`/`назовем`: solves Russian free-word-order definitions without articles!<br>2. **Structure Bundler (`с + Instr`)**: pairs a carrier (`Nom`/`Acc`) with an operation or metric (`Instr`) to construct a Lean structure/instance.<br>3. **Definitional RHS (`формулой <Eq>`)**: supplies the body of a `def`. |
| **6. Предложный / Местный (Prepositional / Locative)** | *(Always governed by a preposition: `в/во`, `на`, `при`, `о/об`)* | • **`в` + `Prep`**: **Ambient space / structure context** (`в метрическом пространстве X`, `в ℝⁿ выполнена аксиома треугольника` $\mapsto$ lifts `[MetricSpace X]` or instantiates at `ℝⁿ`!) + `в качестве + Gen` (`в качестве подмножества` $\mapsto$ role/coercion as subset)<br>• **`на` + `Prep`**: **Domain of function/relation/restriction** (`функция, определенная на сегменте [a, b]` $\mapsto$ `(t : Set.Icc a b) → ℝ`; `на числовой прямой`)<br>• **`при` + `Prep`**: **Side-condition / hypothesis / filter** (`при x = y` $\mapsto$ `h : x = y → ...`; `при этом` $\mapsto$ under current `let` substitution; `при n → ∞` $\mapsto$ `atTop`)<br>• `о` + `Prep`: **Theorem/lemma topic** (`теорема о вложенных шарах`) | • `в + Prep`: **Section/typeclass context** (`variable {X : Type*} [MetricSpace X]`)<br>• `на + Prep`: **Function domain type** (`Domain → Codomain`)<br>• `при + Prep`: **Implicational guard / `if-then-else` branch** |

### 4.2 Contrast: Why Russian Case Frames Beat English Articles on Two Hard Points—and Lose on One

1. **Win 1 — Free-word-order definitions (`[S7]` p. 54 vs `Назовем` p. 18):**
   In English ("A pair $(X, \rho)$ is called a metric space" vs "A metric space is a pair $(X, \rho)$"), `is` is symmetric on surface NPs, so ForTheL (`forthel.pdf`, §1.3.6) *forbids* writing the definiens on the left and relies on `a/an` + fixed LHS position. In Russian, Kolmogorov and Fomin freely alternate all three orders on pages 17–19 and 54–56:
   - `[S7]` (p. 54): ***Метрическим пространством* (`Instr`) называется *пара $(X, \rho)$* (`Nom`)** (OVS inverted!)
   - `[KF-I.17.5]` (p. 17): **мы называем *$A$* (`Acc`) *подмножеством множества $B$* (`Instr`)**
   - Page 18: **Назовем *пересечением $C = A \cap B$ множеств $A$ и $B$* (`Instr`) *множество, состоящее из...* (`Acc`)**
   In **all three word orders**, the **Instrumental NP is the definiendum** (the newly introduced lexical primitive) and the Nominative/Accusative NP is the definiens!
2. **Win 2 — Directional Codomain (`в + Acc`) vs Ambient Space (`в + Prep`)**:
   English "a continuous mapping of $X$ in $Y$" vs "in a space $X$" overloads `in`; Russian splits `отображение X в множество Y` (`в + Acc` = codomain `Y`) from `в пространстве X` (`в + Prep` = ambient context) morphologically whenever the noun distinguishes Accusative from Prepositional (e.g. `в прямую` vs `в прямой`, `в область` vs `в области`), and by governor subcategorization (`отображение ... в` vs clause-initial `В ...`) when syncretic (`в множество` vs `в множестве` — still distinct in `-о` vs `-е`!).
3. **Loss / Hazard — Absence of Articles + Case Syncretism**:
   Russian has no `a` vs `the` (`множество` can mean `a set`, `the set`, or `Set`), and several high-frequency mathematical declensions have **heavy cell syncretism**:
   - `-ия` nouns (*функция*, *операция*, *симметрия*, *индукция*): `gen-sg = dat-sg = prep-sg = nom-pl = acc-pl = функции` (5-way syncretism!).
   - `-ие` nouns (*множество* has `gen-sg = nom-pl = acc-pl = множества`; *расстояние*, *отображение*, *пересечение*, *объединение*, *определение*, *условие* have `nom-sg = acc-sg = расстояние` and `gen-sg = nom-pl = acc-pl = расстояния`!).
   - Inanimate masculine/neuter nouns & adjectives: `nom-sg = acc-sg` (*метрическое пространство*, *элемент*, *шар*).
   Section 6 details the exact bitmask data structure and failure modes for resolving this syncretism.

---

## 5. What «Очевидно» Means on Pages 54–56 and 17–19

Glushkov's 1970 programme defines a mathematical text verifier by two moving parts: the **information environment** (here, Lean 4 + Mathlib + preceding definitions in the textbook) and the **evidence engine** (*алгоритм очевидности*), which fills the exact deductive gap a mathematically literate reader fills at the word *«очевидно»* (or at an unmarked step) — and **constructs a refuting counterexample** when a conjectured step is false.

Inspecting pages 54–56 and 17–19 of Kolmogorov–Fomin reveals **five concrete classes of "obvious" gaps** that occur in real Soviet textbook prose:

| Gap Class | Concrete Witness in Колмогоров–Фомин | What the Human Reader Does Silently | What `ochevidno` Must Run in Lean 4 |
| :--- | :--- | :--- | :--- |
| **E1. Presupposition / Domain Guard (SAD's Ontological Check)** | p. 55 eq. (1): $\rho(x, y) = \sqrt{\sum_{k=1}^n (y_k - x_k)^2}$; p. 54 `[S9]` writing $x \in R$ for $R = (X, \rho)$ | Notes $(y_k - x_k)^2 \ge 0 \implies \sum (y_k - x_k)^2 \ge 0$ so $\sqrt{\cdot}$ is real and nonnegative; projects carrier $R.X$ automatically. | Lean `CoeSort` synthesis + `positivity` / `Finset.sum_nonneg` (`fun k _ => sq_nonneg _`). (Note Mathlib's `Real.sqrt` is total with `sqrt x = 0` for $x \le 0$, so proving `0 ≤ ∑ ...` is needed when applying `Real.sq_sqrt`!) |
| **E2. Finite Case-Split + Linear Arithmetic** | p. 55 Ex. 1 (`[KF-II.55.1]`): Discrete metric $\rho(x, y) = 0$ if $x = y$ else $1$: *«мы получим, очевидно, метрическое пространство»* | Splits on `x = y`, `y = z`, `x = z` ($2^3 = 8$ cases) and checks $0 \le 1$, $1 \le 1 + 1$, $0 = 0 \iff x = y$. | Unfold local `ρ`, `split_ifs` + `subst_vars` + `linarith` / `norm_num` + `decide`. |
| **E3. Algebraic Ring / Absolute-Value / Norm Normalization** | p. 55 Ex. 2 (`ℝ¹`, $|x - y|$) & Ex. 3 (`ℝⁿ`: *«Справедливость аксиом 1) и 2) для $\mathbb{R}^n$ очевидна»*, plus Lagrange identity footnote) | Uses $(y_k - x_k)^2 = (x_k - y_k)^2$, `abs_sub_comm`, `abs_sub_le`, sum of nonnegative squares $= 0 \iff \forall k, y_k - x_k = 0 \iff x = y$. | Unfold local definitions, `ext`, `simp` with `[sub_eq_zero, sq_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg]`, `ring`, `abs_sub_comm`, `abs_sub_le`. |
| **E4. Monotone Nonlinear Lift (`a² ≤ b² ∧ 0 ≤ b ⊢ a ≤ b`)** | p. 56 lines 1–4: deducing $\sqrt{\sum (a_k+b_k)^2} \le \sqrt{\sum a_k^2} + \sqrt{\sum b_k^2}$ from $\sum (a_k+b_k)^2 \le (\sqrt{\sum a_k^2} + \sqrt{\sum b_k^2})^2$ | Takes square roots of both sides knowing RHS $\ge 0$. | `Real.sqrt_le_iff` / `nlinarith` + `positivity`. |
| **E5. Extensionality & First-Order Set/Subtype Tableau** | p. 17 (`∅ ⊆ A`), p. 18–19 (`(A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C)`), p. 19 Exercise (`A △ B = (A ∪ B) \ (A ∩ B)`) | Applies set extensionality (`∀ x, x ∈ LHS ↔ x ∈ RHS`) and propositional truth-table reasoning on `∈`. | `ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, symmDiff_def]; tauto` / ` grind` / `aesop`. |

### Glushkov's Other Half: Refuting Examples on Failure

When `ochevidno` fails to close a goal $G$ within its tactic budget (e.g., if a user omits an axiom or writes a false triangle inequality like $\rho(x, y) = (x - y)^2$ on $\mathbb{R}$!), the engine must not merely print `unsolved goals`. For goals quantifying over finite sets, numbers, vectors (`Fin n → ℝ` restricted to small integer grid $\{-2, -1, 0, 1, 2\}$), or abstract carriers $X$ (instantiated at `Fin 1`, `Fin 2`, `Fin 3`), a bounded **refutation pass** tests concrete witnesses:
- Example: if someone claims *«Множество действительных чисел с расстоянием $\rho(x, y) = (x - y)^2$ образует метрическое пространство»*, `ochevidno` fails on `dist_triangle` (`(x - z)^2 ≤ (x - y)^2 + (y - z)^2`) and the refuter immediately exhibits $x = 0, y = 1, z = 2$: $(0 - 2)^2 = 4 \not\le (0 - 1)^2 + (1 - 2)^2 = 2$!

---

## 6. Concrete Data Structures, Algorithmic Costs, and Failure Modes

To implement `ochevidnost` without Swift runtime dependencies or exponential backtracking, we fix the concrete data structures, complexity bounds, and failure modes upfront.

### 6.1 Concrete Data Structures

1. **Packed Morphological Feature Bitmasks (`MorphTag`, 32 bits, `Copy`):**
   - `CaseMask: u8` — 6-bit mask (`NOM = 1<<0`, `GEN = 1<<1`, `DAT = 1<<2`, `ACC = 1<<3`, `INSTR = 1<<4`, `PREP = 1<<5`). Representing syncretism as a bitmask collapses 5 duplicate parse items for *функции* into **one** token carries `GEN|DAT|PREP` (sg, f) and `NOM|ACC` (pl, f)!
   - `NumMask: u8` — 2-bit mask (`SG = 1<<0`, `PL = 1<<1`).
   - `GenderMask: u8` — 3-bit mask (`MASC = 1<<0`, `FEM = 1<<1`, `NEUT = 1<<2`).
   - `PosKind: u8` — `Noun | Adj | ShortAdj | ParticipleAct | ParticiplePass | Verb | Pron | Num | Prep | Conj | Particle | MathSym`.
   - Agreement unification inside an NP (`Adj` + `Noun`, or `Noun` + `ParticipleClause`) is a single bitwise `AND` + non-zero check:
     `(a.cases & b.cases) != 0 && (a.nums & b.nums) != 0 && (c_is_pl || (a.genders & b.genders) != 0)` — **$O(1)$ CPU cycles (3 bit-ops)**.

2. **Two-Tier Russian Mathematical Lexicon (`Lexicon`):**
   - **Tier 1 (Static Closed + Core Math Table, HashMap / FST):** Exact unstressed `ё→е`-normalized surface forms (`HashMap<SmolStr, SmallVec<[MorphAnalysis; 2]>>`) seeded from `Drussky`'s `paradigms.json` / closed-class tables plus irregular mathematical verbs/nouns/adjectives (*быть*, *являться*, *называться*, *состоять*, *принадлежать*, *содержать*, *следовать*, *образует*, *положив*, *полагая*, *пусть*, *множество*, *пространство*, *функция*, *расстояние*, *точка*, *элемент*, *пара*, *аксиома*, *неравенство*, *равенство*, *число*, *подмножество*, *пересечение*, *объединение*, *разность*, *дополнение*, etc.), paired with a **deterministic Russian paradigm generator (`ParadigmClass`)** (`Decl1Hard`, `Decl1Soft`, `Decl1Iya`, `Decl2HardM`, `Decl2NeuterO`, `Decl2NeuterIe`, `Decl2Stvo`, `Decl3Fem`, `AdjHard`, `AdjSoft`, `AdjVelar`, `AdjOj`) that synthesizes all 12 noun cells or 24 adjective cells whenever a **new** term is defined mid-text!
   - **Tier 2 (Dynamic Mathematical Primitives, `DynamicEnv`):** Mirrors and upgrades SAD's `FState`:
     - `NotionEntry`: `{ head_lemma: String, pre_adjs: Vec<String>, slots: Vec<CaseSlot>, kind: NotionKind, lean_ident: String }` where `NotionKind` distinguishes `CarrierSort` (`Type u`), `StructureBundle` (`structure`), `SubSort { parent }` (`Set T` or `Subtype`), `DefiniteFun` (term-producing), and `PropNoun` (`аксиома треугольника`).
     - `PredEntry`: `{ head_lemma: String, pos: PredPos, slots: Vec<CaseSlot>, lean_template: LeanTemplate }` where each `CaseSlot` specifies `(prep: Option<&'static str>, required_case: CaseMask, role: ArgRole)`.
     - `PreTypedVars`: `HashMap<String, LeanTypeExpr>` (`Let A, B denote sets` / `[KF-I.17.3]` / `[S8]`).
     - `Coercions`: `Vec<CoercionRule>` (`[S9]`: bundle `R` $\hookrightarrow$ carrier `R.X`).

3. **Token Stream with Embedded Math AST (`Token`):**
   - Inline math spans `$...$` or Unicode math runs (`ρ(x, y) = 0`, `A ∪ B`, `x ∈ X`, `(X, ρ)`) are lexed into structured `MathExpr` trees (`Var`, `App`, `Tuple`, `BinOp`, `RelChain`, `SetBuilder`, `Cases`, `BigSum`, `Sqrt`, `Abs`, `Norm`, `Subscript`) **before** Russian clause parsing, preventing mathematical commas `(X, ρ)` or `x = (x_1, …, x_n)` from colliding with Russian participial-clause commas!

4. **Discourse & Elaboration Context (`ElabCtx`):**
   - `section_vars: IndexMap<String, BinderSpec>` — variables introduced by `Пусть` or `variable` conventions.
   - `local_lets: IndexMap<String, LeanExpr>` — local abbreviations introduced by `Положив` / `Полагая` / `Обозначим через`.
   - `active_thesis: Option<LeanExpr>` — current goal inside a `Доказательство. ... □` block (supporting CTC-style thesis reduction on `Пусть` and `Покажем, что`).
   - `presuppositions: Vec<Obligation>` — side conditions accumulated from adjectives like `неотрицательной` or partial operations (`Real.sq_sqrt` nonnegativity).

### 6.2 Costs (Time and Memory)

- **Tokenization + Morphological Lookup:** For a token of byte length $|w|$, hash lookup in `surface_forms` is $O(|w|)$; fallback suffix-stripping + paradigm verification tests at most $28$ suffixes in $O(|w|)$. For a textbook chapter (~5,000 words), lexical + morphological analysis takes **$< 2\text{ ms}$** and **$< 2\text{ MB}$ RAM**.
- **Dynamic Paradigm Expansion on New Definitions:** Registering a newly defined notion (`метрическое пространство`, `собственное подмножество`, `евклидово пространство`) synthesizes $12$ noun forms + $24 \times k$ adjective forms = $O(k)$ strings ($< 5\;\mu\text{s}$ per definition).
- **Clause & NP Parsing:** Bounded-depth recursive-descent / chart parser over segmented clauses (split at `;`, `:`, and Russian comma + participial/subordinate triggers `состоящая`, `определенной`, `подчиненной`, `которая`, `где`, `тогда и только тогда, когда`, `если ..., то`, `т. е.`) runs in **$O(m^2 \cdot |P|)$** on clause token length $m$ (typically $m \le 25$) and active matching primitives $|P|$ (indexed by head lemma, so $|P| \le 4$). Parsing a full page (~300 tokens) takes **$< 1\text{ ms}$** on CPU.
- **Lean 4 Kernel + `ochevidno` Tactic Verification:** Dominates total runtime:
  - Cold import of Mathlib `.olean` headers in a warm Lake workspace: **~1.5–3.0 s** per file invocation (`lake env lean <file.lean>`).
  - Per-obligation `ochevidno` portfolio (`rfl` / `simp` / `split_ifs` / `ring` / `linarith` / `positivity` / `aesop` / `grind`): **5 ms – 400 ms** per textbook step; capped with a deterministic per-step heartbeats/timeout budget so a non-evident step fails fast and triggers finite counterexample search (**$< 50\text{ ms}$** over small `Fin k` / integer grids).

### 6.3 Six Concrete Failure Modes and How We Handle Them

1. **FM1 — `ия`/`ие`/`ство` Case Syncretism in Genitive Chains:**
   - *Symptom:* In *«множество всех непрерывных функций»* or *«определение метрического пространства»*, `множество` and `определение` have `NOM | ACC`, while `функций` is `GEN-PL` and `пространства` is `GEN-SG | NOM-PL | ACC-PL`. Naive ambiguity multiplication yields $2 \times 3 = 6$ readings.
   - *Resolution:* An adnominal right-modifier of a bare noun in Russian **must** unify with `GEN` unless governed by an explicit valency frame (`отображение X в Y`, `аксиомам: ...`). Intersecting `пространства`'s mask `GEN_SG | NOM_PL | ACC_PL` (adjusted by `метрического` `GEN_SG_M_N`) yields `{GEN_SG_N}` uniquely!
2. **FM2 — Participial Clause Attachment Ambiguity Across Same-Gender Genitives:**
   - *Symptom:* Unlike `[S7]` on page 54 (where feminine `функции` vs neuter `множества`/`расстояния` disambiguates `определенной` by gender!), in *«подмножество $A$ множества $X$, содержащее точку $x_0$»*, both `подмножество` (`nom/acc-sg.n`) and `множества` (`gen-sg.n`) are neuter singular!
   - *Resolution:* Case still separates them (`содержащее` is `nom/acc-sg.n`, whereas `множества` is `gen-sg.n`, which would require `содержащего`!). True ambiguity arises ONLY when two candidate heads have the **exact same `(case, number, gender)`** (e.g., two chained `gen-sg.n` nouns *«свойство подмножества $A$ пространства $X$, содержащего $x_0$»*). When two candidate heads in the same NP share a non-empty `(case & num & gender)` intersection with a trailing participle and neither is ruled out by sortal typechecking, the parser **emits an explicit attachment-ambiguity error with both spans** (just as ForTheL rejects ambiguous `that`-attachment in `forthel.pdf` p. 6) rather than guessing silently.
3. **FM3 — Bundled `(X, ρ)` vs Mathlib's Unbundled `[MetricSpace X]` Typeclass:**
   - *Symptom:* Kolmogorov and Fomin define a metric space on page 54 as a **bundled pair** $R = (X, \rho)$, then immediately write `[S9]` (*denote the metric space by the same symbol as $X$*) and on page 55 write *«в $\mathbb{R}^n$ выполнена аксиома треугольника»*! In Lean 4, defining a custom `structure MetricSpaceBundle` that is disconnected from Mathlib's `MetricSpace` class would cut off all of Mathlib's topology/analysis library!
   - *Resolution:* Elaborate `[S7]` to a faithful structure `KolmogorovMetricSpace` (matching every field and axiom on page 54 verbatim, with `CoeSort` from `[S9]`) **plus** an automatic, kernel-checked **equivalence bridge (`toMathlibMetricSpace` / `ofMathlibMetricSpace`)** to Mathlib's `MetricSpace X`! Notice how clean that bridge is: Mathlib's `MetricSpace` requires `dist_self`, `dist_comm`, `dist_triangle`, and `eq_of_dist_eq_zero`, all four of which follow immediately from `[A1]–[A3]`! That satisfies statement-fidelity to Kolmogorov–Fomin (zero silent rewriting of the textbook's definition) *and* unlocks full Mathlib interoperability.
4. **FM4 — Implicit Domain/Totality Mismatches (`Real.sqrt`, Division, Subtypes):**
   - *Symptom:* Lean/Mathlib makes `x / 0 = 0` and `Real.sqrt (-1) = 0` total by junk values, whereas Russian textbooks assume partial functions are applied only inside their domain (`однозначной неотрицательной функции`). A theorem proved via junk values can be vacuously or accidentally true, or conversely `Real.sq_sqrt` fails when `0 ≤ x` wasn't recorded.
   - *Resolution:* Every partial constructor (`√u`, `u / v`, `max_{k} ...` over non-empty index set) emits an explicit **ontological check `have _ : <Guard> := by ochevidno`** at its introduction site (exact Lean analogue of SAD's `Γ ⊢ ⟨|guard|⟩`!). If `v ≠ 0` or `0 ≤ u` or `Finset.Nonempty` cannot be proved in the local context, elaboration rejects the sentence even before Lean checks the main theorem!
5. **FM5 — Implicit Multi-Variable Sort Inheritance in Symbolic Lists (`x, y, z`):**
   - *Symptom:* In `[A3]` on page 54, `[S7]` only bound *«для любых $x$ и $y$ из $X$»* — the third point **`z` appears out of nowhere** in `3) ρ(x, z) ⩽ ρ(x, y) + ρ(y, z)`! SAD (`Alice/ForTheL/Base.hs:261`) would reject `[A3]` with `"free undeclared variables: xz"` unless `z` was pre-typed via `Let x, y, z denote elements`!
   - *Resolution:* Type-directed free-variable generalization! Because `ρ` already has elaborated type `X → X → ℝ` from `[S7]`, unifying `ρ(x, z)` infers `(z : X)` uniquely. Any free variable inside an axiom or universal formula whose type is uniquely determined by argument-type unification (or `PreTypedVars`) is bound as an implicit/universal binder `(z : X)` rather than failing or requiring unnatural boilerplate.
6. **FM6 — Russian Numeric Agreement (`2, 3, 4` + `Gen-Sg` vs `5+` + `Gen-Pl` + Case Override):**
   - *Symptom:* In Nominative/Accusative phrases, `два элемента`, `три аксиомы` put the noun in **Genitive singular** while adjectives may appear in `gen-pl` or `nom-pl` (`две различные точки`), whereas in oblique cases (`следующим трем аксиомам` in `[S7]`!) numeral, adjective, and noun **all agree in plural oblique case (`dat-pl`)**!
   - *Resolution:* Dedicated `NumeralNP` rule in the NP grammar: when the numeral is in `NOM | ACC`, `2/3/4` expects `Noun(GEN & SG)` and synthesizes plural semantic cardinality; when the numeral is in `GEN | DAT | INSTR | PREP`, numeral + adjectives + noun unify directly on `(case & PL)`.
