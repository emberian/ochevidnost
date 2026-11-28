# Primary-Source Acquisition & Lean 4 / Mathlib Analysis: Kourovka `♯` Problems and Arnold's Opening Problems

> **Note:** Primary-source acquisition ledger, complete 39-problem Kourovka `♯` audit, Arnold 1956–1959 primary survey, and Russian lexical/syntactic inventory prepared during Wave 1 (against Mathlib v4.35.0) and executed in Wave 2 on Lean 4.36.0 + Mathlib v4.36.0 across `lean/Ochevidnost/{KourovkaRu,KourovkaEn,KourovkaInterlingua,KourovkaElab,KourovkaEndToEnd,ArnoldRu}.lean`.


**Prepared:** 2026-11-28  
**Target Lean / Mathlib Toolchain:** `leanprover/lean4:v4.35.0`, Mathlib4 commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (as pinned in `lean/lakefile.toml` — every Lean identifier and import below was verified directly against raw Mathlib source files at this exact commit).

---

## 1. Primary-Source Acquisition & Verification Ledger

| Corpus / Item | Primary Source & Location | Scope Read & Verification Method | Status / Blocks Encountered |
| :--- | :--- | :--- | :--- |
| **Kourovka Notebook, 21st Issue (English, 2026)** | E. I. Khukhro & V. D. Mazurov (eds.), *Unsolved Problems in Group Theory. The Kourovka Notebook. No. 21*, Sobolev Inst. Math., Novosibirsk, `arXiv:1401.0300v50` (2 Nov 2026). Local: `<paperbin>/khukhro-mazurov-2026-kourovka-notebook-1401.0300v50.{pdf,txt}` (1.4 MB / 848 KB). | **Read in full:** Preface (p. 4) and all **39** `♯`-marked problem entries (lines 1–17,737 scanned programmatically; every `♯` entry and >12 self-contained group-theoretic `♯` problems read word-for-word). | Already in `~/paperbin/` (untouched). |
| **Kourovka Notebook, 18th Issue (Russian, 2014)** | В. Д. Мазуров, Е. И. Хухро (сост.), *Нерешённые вопросы теории групп. Коуровская тетрадь. Издание 18-е, дополненное, включающее Архив решённых задач*, ИМ СО РАН, Новосибирск, 2014 (`https://arxiv.org/pdf/1401.0296v1`, 1.8 MB). Newly archived at `<paperbin>/mazurov-khukhro-2014-kourovskaya-tetrad-18ed-ru-1401.0296v1.{pdf,txt}` (1.8 MB / 967 KB). | **Read in full:** Title/Preface and all **28** `♯`-marked problems originating in Issues 1–18 (`3.20` through `18.68`), giving the editors' **verbatim published Russian wording** for 28 of the 39 `♯` problems. | While `1401.0296v2` was withdrawn as a duplicate of `1401.0300`, **`1401.0296v1` remains live in full Russian PDF/HTML on arXiv**. Direct probes of `https://math.nsc.ru/~alglog/{19,20,21}kt.pdf` and `http://old.math.nsc.ru/~alglog/{19,20}kt.pdf` returned `HTTP 404 Not Found`, and `kourovkanotebookorg.wordpress.com` hosts only English PDFs (`21tkt.pdf`, `21upd.pdf`). Hence Issues 19–21 (`11` of the `39` `♯` problems) have no publicly hosted Russian edition PDF; Russian formulations for `19.56` and `21.40` below are explicitly marked as our faithful Russian formulations checked against `1401.0300v50`. |
| **Arnold's Problems (*Задачи Арнольда*, ФАЗИС, 2000)** | В. И. Арнольд, *Задачи Арнольда*, М.: ФАЗИС, 2000, Х+454 с., ISBN 5-7036-0060-X. Inspected via linearized PDF (`http://www.vixri.ru/d2/Arnold%20V.I.%20_Zadachi%20Arnolda.pdf`, `HTTP 200`, `Accept-Ranges: bytes`, `36,333,259` bytes = 34.6 MB). | **Read visually in full from 300-DPI CCITT Group 4 page streams (~2.5 MB HTTP Range read):** Cover, verso/colophon (p. IV), *Оглавление* (p. V), *Предисловие редактора и издателя* by М. Б. Севрюк & В. Б. Филиппов (pp. VI–VII), *Предисловие автора* by В. И. Арнольд, Гарш, 1999 (pp. VIII–X), **all 1956–1959 problem statements** (Part I *Условия задач*, pp. 1–4, covering `1956-1`, `1958-1`, `1958-2`, `1958-3`, `1959-1`, and `1963-1`..`1963-8`), and **all 1956–1959 commentaries** (Part II *Комментарии*, pp. 145–150). | **Blocks / limits reported plainly:**<br>1. `https://djvu.online/file/DkTy8FvoNXxbC` returned an anti-bot JS/cookie gate (`Enable JavaScript and cookies to continue`); stopped immediately without attempting bypass.<br>2. Full PDF on `vixri.ru` is **36.3 MB (`> 20 MB` cap)**, so it was **not** written to `~/paperbin/` (honoring the `< 20 MB` cap and disk-pressure rule).<br>3. `old.mccme.ru/free-books/` does not host *Задачи Арнольда* (a commercial ФАЗИС volume, not МЦНМО). |
| **Arnold's MCCME Problem Brochure (2004)** | В. И. Арнольд, *Задачи для детей от 5 до 15 лет*, М.: МЦНМО, 2004, 16 с., ISBN 5-94057-183-2 (`https://old.mccme.ru/free-books/izdano/2004/VIA-taskbook.pdf`). Newly archived at `<paperbin>/arnold-2004-zadachi-dlya-detej-5-15-mccme.{pdf,txt}` (173 KB / 35 KB). | **Read in full:** Every line of all 16 pages (Preface + all 77 problems + footnote on Problem 13). | Open HTTP 200 PDF on `old.mccme.ru`; archived cleanly with non-existence guard (`test ! -e`). |

---

## 2. Complete Enumeration of All 39 `♯`-Marked Problems in `arXiv:1401.0300v50`

### 2.1 Reconciliation of `♯` (`U+266F`) Counts in `1401.0300v50.txt`

Across all 17,737 lines of `khukhro-mazurov-2026-kourovka-notebook-1401.0300v50.txt`, the character `♯` occurs **81 times** (one per matching line):
- **1** in the Preface (p. 4, line 110): *"Problems are marked with ♯ in those cases where some Artificial Intelligence (AI) system proposed a solution that has not yet been confirmed by mathematicians."*
- **40** on problem/sub-problem statement headings across **39 distinct problems**:
  - 37 whole-problem headings (`♯ <issue>.<num>.`),
  - 1 sub-problem heading where `a)` is unmarked (`8.54`: `8.54. a)` unmarked, `♯ b)` on line 1326),
  - 1 sub-problem heading where only `b)` remains in the main part (`♯ 15.76. b)` on line 4671),
  - 1 problem (`20.92`) carrying **two** statement `♯` marks: `♯ 20.92.` on the main problem heading (line 8598) **and** `♯ a)` on sub-problem `a)` (line 8609), while `∗ b)` (line 8622) is solved by S. Trappeniers (2024).
- **40** on unverified-AI answer lines across those same **39 distinct problems**: 38 problems carry 1 `♯` answer line each, and Problem `19.9` carries **2** separate `♯` answer lines (`♯ a)` on line 7023 and `♯ b)` on line 7026).

Total: $1 + 40 + 40 = 81$ `♯` glyphs, spanning **exact count = 39 distinct `♯`-marked open problems**.

### 2.2 Master Table of All 39 `♯`-Marked Problems

| # | Problem | `v50` Line | Author(s) | Verbatim Russian in `1401.0296v1`? | Question Type | Mathlib `v4.35.0` Fit |
| :-: | :--- | :-: | :--- | :---: | :--- | :--- |
| 1 | **`3.20`** | 354 | A. I. Kokorin | Yes (L326) | Yes/No (`Prop`) | Needs FO axiomatizability (`FirstOrder.Language`) + pro-orderable groups |
| 2 | **`3.43`** | 366 | B. I. Plotkin | Yes (L334) | Yes/No (`Prop`) | Needs transfinite ascending normal series of length `< μ` |
| 3 | **`4.17`** | 450 | R. Baer | Yes (L420) | Open (*"How to characterize..."*) | Not a closed `Prop`; requires variety theory |
| 4 | **`4.40`** | 498 | Yu. I. Merzlyakov | Yes (L483) | Open (*"How are they situated..."*) | Not a closed `Prop`; wreath product embedding |
| 5 | **`5.39`** | 694 | P. M. Neumann | **Yes (L666)** | **`Prove that` (`Prop`)** | **100% native Mathlib (`Countable`, `Group.FG`, `derivedSeries`, `IsSolvable`, `MulAut`) — Selected (#4)** |
| 6 | **`7.58`** | 1128 | G. G. Yabanzhi | Yes (L1055) | Open (*"Find a criterion..."*) | Not a closed `Prop`; verbal wreath products |
| 7 | **`8.52`** | 1316 | A. Yu. Olshanskii | **Yes (L1232)** | **Yes/No (`Prop`)** | **100% native Mathlib (`PresentedGroup`, `Finite`, `Infinite`, `IsMulTorsion`) — Selected (#3)** |
| 8 | **`8.54b`** | 1326 | A. Yu. Olshanskii | Yes (`8.54 б`, L1240) | Open (*"Describe the identities..."*) | Not a closed `Prop` |
| 9 | **`9.45`** | 1609 | Yu. D. Popov, I. V. Protasov | Yes (L1528) | Open (*"Find necessary and sufficient conditions..."*) | Concepts in Mathlib (`EuclideanSpace`, `AddSubgroup`), but open characterization |
| 10 | **`10.32`** | 1867 | Yu. I. Merzlyakov | Yes (L1807) | Open (*"Find an analogous bound..."*) | Open bound search on `Equiv.Perm (Fin n)` |
| 11 | **`10.43`** | 1947 | V. M. Petechuk | Yes (L1866) | Open (*"Find ... the form of..."*) | Heavy custom definitions + open form request |
| 12 | **`10.44`** | 1976 | V. M. Petechuk | Yes (L1879) | `Prove that` (`Prop`) | Depends on `10.43`'s multi-paragraph "standard homomorphism" setup |
| 13 | **`10.52`** | 2027 | S. V. Rychkov (R. Mines) | Yes (L1921) | Open (*"Find a categorical setting..."*) | Open-ended meta-question |
| 14 | **`11.15`** | 2232 | R. Brandl | Yes (L2104) | Open (*"What about $p > 2$?"*) | Existential form already stated as known; asks for explicit/computable construction |
| 15 | **`11.115`** | 2741 | V. P. Shaptala | **Yes (L2616)** | **Yes/No (`Prop`)** | **100% native Mathlib (`IsFreeGroup`, `IsCyclic`, `Subgroup.Normal`, `IsCoatom`, `⁅T, N⁆`) — Selected (#2)** |
| 16 | **`14.26`** | 3715 | A. I. Budkin | Yes (L3533) | Yes/No (`Prop`) | Needs quasivarieties & direct wreath products |
| 17 | **`15.65`** | 4581 | P. M. Neumann | Yes (L4341) | Yes/No (`Prop`) | Needs finite classical unitary/symplectic/orthogonal matrix families across all $d, q$ |
| 18 | **`15.76b`** | 4671 | B. I. Plotkin | Yes (`15.76 б`, L4408) | Yes/No (`Prop`) | Needs free solvable/metabelian varieties as categories (note: `v50` adds solvable to `18th ed.` metabelian) |
| 19 | **`16.30`** | 5100 | V. A. Vedernikov | Yes (L4789) | Yes/No (`Prop`) | Clean (`A * B = ⊤` + `CompositionSeries`), though principal series of infinite groups needs a 3-line normal-chain predicate |
| 20 | **`16.60`** | 5230 | D. MacHale | Yes (L4967) | Yes/No (`Prop`) | Needs sum of degrees of irreducible complex representations (`FDRep ℂ G` / character theory) |
| 21 | **`16.63`** | 5245 | D. MacHale | **Yes (L4977)** | **Yes/No (`Prop`)** | **100% native Mathlib (`Nat.Prime`, `IsPGroup`, `Nontrivial`, `Odd`, `Nat.card`, `MulAut`) — Selected (#1)** |
| 22 | **`16.78`** | 5335 | B. Poizat | **Yes (L5085)** | **Yes/No (`Prop`)** | **100% native Mathlib (`Field`, `Matrix.GeneralLinearGroup`, `IsSimpleGroup`, `orderOf`) — Selected (#5)** |
| 23 | **`17.22`** | 5553 | G. M. Bergman | Yes (L5407) | Yes/No (`Prop`) | Needs general group varieties & varietal coproducts |
| 24 | **`17.27`** | 5581 | V. V. Bludov, A. M. W. Glass | Yes (L5437) | Yes/No (`Prop`) | Needs amalgamated free products of ordered groups + lattice-orderability |
| 25 | **`17.39`** | 5641 | A. F. Vasil'ev, L. A. Shemetkov | Yes (L5512) | Yes/No + Open | Needs hypercenter & Hall system normalizers of finite solvable groups |
| 26 | **`17.101`** | 5988 | B. I. Plotkin | Yes (L5951) | Yes/No (`Prop`) | Needs category of pairs $(V, G)$ with $V$ a module over $k[G]$ |
| 27 | **`17.124`** | 6121 | V. Shpilrain | Yes (L6092) | Yes/No (`Prop`) | Needs Gödel numbering of finite presentations + `ComputablePred` / r.e. isomorphism classes |
| 28 | **`18.68`** | 6555 | N. V. Maslova, D. O. Revin | Yes (L6570) | Open (*"What are the nonabelian composition factors..."*) | Concepts clean (`IsCoatom`, `Subgroup.IsComplement'`), but open classification question |
| 29 | **`19.1`** | 6943 | M. K. Azarian | No (19th ed., 2018) | Yes/No (`a`, `b`) | Needs topological knot groups of product knots and cable knots (`π₁(S³ \ K)`) |
| 30 | **`19.9`** | 7017 | V. G. Bardakov, M. V. Neshchadim | No (19th ed., 2018) | Yes/No (`a`, `b`) | Needs Brown–Loday non-abelian tensor square $G \otimes G$ & braid groups $B_n$ |
| 31 | **`19.56`** | 7368 | V. S. Monakhov | No (19th ed., 2018) | **Yes/No (`Prop`)** | **100% native Mathlib (`Finite`, `orderOf`, `IsPrimePow`, `Nat.Coprime`, `⁅x, y⁆`, `IsSolvable`) — Selected (#6)** |
| 32 | **`20.7`** | 7817 | J. Belk (Boone–Higman) | No (20th ed., 2022) | Yes/No (`Prop`) | Needs computability of word problem on finitely generated groups |
| 33 | **`20.62`** | 8302 | N. Monod (J. Dixmier) | No (20th ed., 2022) | Yes/No (`Prop`) | Needs uniformly bounded Hilbert-space representations & amenability |
| 34 | **`20.87`** | 8542 | W. J. Shi | No (20th ed., 2022) | Open (*"What are the non-abelian composition factors..."*) | Open classification question |
| 35 | **`20.92a`** | 8598 / 8609 | A. Smoktunowicz | No (20th ed., 2022) | Yes/No (`Prop`) | Self-contained algebra definitions ($\mathbb{F}_p$-braces & pre-Lie algebras), though *"when $p$ is sufficiently large relative to $k$"* requires explicit quantifier $\forall k, \exists P_0, \forall p \ge P_0$ |
| 36 | **`21.35`** | 9235 | Y. Contreras Rojas, V. Grazian, C. Monetta | No (21st ed., 2026) | Yes/No (`Prop`) | Needs multilinear commutator group-words & $p$-nilpotency |
| 37 | **`21.40`** | 9274 | A. Dantas, E. de Melo | No (21st ed., 2026) | **Yes/No (`Prop`)** | **100% native Mathlib (`Matrix.GeneralLinearGroup`, `MulAut`, `MulAction.orbitRel`, `Subgroup.FiniteIndex`, `IsSolvable`) — Included as Bonus (#7)** |
| 38 | **`21.57`** | 9426 | W. Guo, D. O. Revin | No (21st ed., 2026) | Yes/No (`Prop`) | Needs universe-invariant class $\mathfrak{X}$ of odd-order finite groups closed under subgroups, quotients, extensions |
| 39 | **`21.100`** | 9792 | G. Navarro | No (21st ed., 2026) | Yes/No (`Prop`) | Needs irreducible complex characters $\operatorname{Irr}(G)$ |

> **Audit Note across 13 Group-Theoretic `♯` Problems Read in Full (`5.39`, `8.52`, `9.45`, `11.15`, `11.115`, `16.30`, `16.60`, `16.63`, `16.78`, `18.68`, `19.56`, `21.40`, `21.57`):**
> Three tempting group-theoretic entries (`9.45`, `18.68`, `20.87`) use elementary group/subgroup primitives but ask *"Find necessary and sufficient conditions..."* or *"What are the non-abelian composition factors..."* — turning them into closed Lean `Prop`s would require baking a conjectured answer into the statement. Similarly, `16.30` (*composition / principal series of $G = AB$*) and `21.57` (*$\mathfrak{X}$-maximal subgroups*) need small auxiliary definitions for infinite-group principal series or extension-closed classes $\mathfrak{X}$, and `16.60` / `21.100` need complex character tables. By contrast, **`16.63`, `11.115`, `8.52`, `5.39`, `16.78`, `19.56` (plus `21.40`)** are **100% closed yes/no or `Prove that` propositions** whose every single mathematical concept already exists in Mathlib `v4.35.0` with **zero shrinking of hypotheses, universes, or types**.

---

## 3. Six Cleanest, 100% Distortion-Free `♯` Problems (Plus Bonus #7 `21.40`)

> **Important Polarity Convention for Open Yes/No Questions:**  
> Every yes/no problem `P?` in Kourovka is an open question whose truth value (`P` vs `¬ P`) is undecided until a proof is verified. In `.och`, an interrogative declaration (`Вопрос <Label>. Существует ли ... ?` or `Вопрос <Label>. Верно ли, что ... ?`) elaborates to a named `def Kourovka_<id> : Prop := ...` so that a positive resolution proves `theorem Kourovka_<id>_yes : Kourovka_<id>` and a refutation proves `theorem Kourovka_<id>_no : ¬ Kourovka_<id>`, without prejudging the answer or shrinking the statement.

---

### 3.1 Problem `16.63` (D. MacHale, 16th Issue, 2006)

- **Verbatim English (`arXiv:1401.0300v50`, p. 106, lines 5245–5252):**
  > `♯ 16.63.` Is there a non-trivial finite $p$-group $G$ of odd order such that $|\operatorname{Aut} G| = |G|$?  
  > See also Archive 12.77. *D. MacHale*  
  > `♯` Yes, there is (unverified AI solution: A. Kriebel, Preprint, 2026, `https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka_16_63_v1.1.0.pdf`).
- **Verbatim Russian (`arXiv:1401.0296v1`, 18-е изд., 2014, с. 118, lines 4977–4980 — primary Russian edition read in full):**
  > `16.63.` Существует ли нетривиальная конечная $p$-группа $G$ нечётного порядка, для которой $|\operatorname{Aut} G| = |G|$?  
  > См. также 12.77. *Д. Макхэйл (D. MacHale)*
- **`.och`-Ready Controlled Mathematical Russian:**
  ```och
  Вопрос Коуровка_16_63. Существует ли простое число $p$ и нетривиальная конечная $p$-группа $G$ нечётного порядка, для которой $|\operatorname{Aut} G| = |G|$?
  ```
- **Exact Mathlib `v4.35.0` Formulation (Zero Distortion):**
  - *Universe audit:* Every finite group of cardinality $n$ is isomorphic to a group structure on `Fin n : Type 0`; quantifying `G : Type` (`Type 0`) loses zero generality.
  - *`p`-group audit:* In Kourovka, "$p$-group" means $p$ is a prime number (`Nat.Prime p`) and every element of $G$ has $p$-power order (`IsPGroup p G`, defined at `Mathlib/GroupTheory/PGroup.lean:41` as `∀ g : G, ∃ k : ℕ, g ^ p ^ k = 1`). Note that if `p` were not constrained to be prime, `IsPGroup 0 G` is `[simp]`-true for all `G` (`PGroup.lean:98`)! Hence `p.Prime` is mathematically mandatory.
  ```lean
  import Mathlib.GroupTheory.PGroup
  import Mathlib.Algebra.Group.End
  import Mathlib.SetTheory.Cardinal.Finite

  /-- Kourovka Notebook Problem 16.63 (D. MacHale). -/
  def Kourovka_16_63 : Prop :=
    ∃ (p : ℕ) (_ : Nat.Prime p) (G : Type) (_ : Group G) (_ : Finite G),
      Nontrivial G ∧ IsPGroup p G ∧ Odd (Nat.card G) ∧ Nat.card (MulAut G) = Nat.card G
  ```

---

### 3.2 Problem `11.115` (V. P. Shaptala, 11th Issue, 1990)

- **Verbatim English (`arXiv:1401.0300v50`, p. 59, lines 2741–2747):**
  > `♯ 11.115.` Suppose that $X$ is a free non-cyclic group, $N$ is a non-trivial normal subgroup of $X$ and $T$ is a proper subgroup of $X$ containing $N$. Is it true that $[T, N] < [X, N]$ if $N$ is not maximal in $X$? *V. P. Shaptala*  
  > `♯` No, not always (unverified AI solution: M. Kinyon, J. Urban, Preprint, 2026, `https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf`).
- **Verbatim Russian (`arXiv:1401.0296v1`, 18-е изд., 2014, с. 65, lines 2616–2618 — primary Russian edition read in full):**
  > `11.115.` Пусть $X$ — свободная нециклическая группа, $N$ — ее неединичная нормальная подгруппа, а $T$ — собственная подгруппа, содержащая $N$. Верно ли, что $[T, N] < [X, N]$, если $N$ не является максимальной в $X$ подгруппой? *В. П. Шаптала*
- **`.och`-Ready Controlled Mathematical Russian:**
  ```och
  Вопрос Коуровка_11_115. Пусть $X$ — свободная нециклическая группа, $N$ — её неединичная нормальная подгруппа, не являющаяся максимальной подгруппой в $X$, и $T$ — собственная подгруппа группы $X$, содержащая $N$. Верно ли, что $[T, N] < [X, N]$?
  ```
- **Exact Mathlib `v4.35.0` Formulation (Zero Distortion):**
  - *Universe audit:* Quantifying over `(X : Type u)` preserves free groups of arbitrary infinite cardinal rank without shrinking to finitely or countably generated free groups.
  - *Commutator convention audit:* `Subgroup.commutator` (`Mathlib/GroupTheory/Commutator/Basic.lean:146`) defines `⁅H₁, H₂⁆` as `Subgroup.closure { g | ∃ g₁ ∈ H₁, ∃ g₂ ∈ H₂, ⁅g₁, g₂⁆ = g }` where `⁅g₁, g₂⁆ = g₁ * g₂ * g₁⁻¹ * g₂⁻¹`. Because $H_1, H_2$ are closed under inversion and $g_1^{-1} g_2^{-1} g_1 g_2 = \text{⁅}g_1^{-1}, g_2^{-1}\text{⁆}$, the generating sets $\{g_1^{-1} g_2^{-1} g_1 g_2 \mid g_1 \in H_1, g_2 \in H_2\}$ and $\{g_1 g_2 g_1^{-1} g_2^{-1} \mid g_1 \in H_1, g_2 \in H_2\}$ are **identical sets**, so `⁅T, N⁆` is identical to Russian group theory's $[T, N]$.
  - *Maximality audit:* Both the Russian original (*«не является максимальной в $X$ подгруппой»*) and English (*«not maximal in $X$»*) specify maximal proper subgroup in the subgroup lattice `Subgroup X`, which in Mathlib `v4.35.0` is `IsCoatom N` (`N ≠ ⊤ ∧ ∀ K : Subgroup X, N < K → K = ⊤`). (Note: when $N < T < \top$, `¬ IsCoatom N` holds automatically; `¬ IsCoatom N` specifically rules out the degenerate case $T = N$ with $X / N \cong C_p$.)
  ```lean
  import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
  import Mathlib.GroupTheory.SpecificGroups.Cyclic
  import Mathlib.GroupTheory.Commutator.Basic
  import Mathlib.Order.Atoms

  /-- Kourovka Notebook Problem 11.115 (V. P. Shaptala), universe-polymorphic. -/
  def Kourovka_11_115 : Prop :=
    ∀ (X : Type u) [Group X] [IsFreeGroup X], ¬ IsCyclic X →
      ∀ (N : Subgroup X) [N.Normal], N ≠ ⊥ → ¬ IsCoatom N →
        ∀ (T : Subgroup X), N ≤ T → T < ⊤ →
          ⁅T, N⁆ < ⁅(⊤ : Subgroup X), N⁆
  ```

---

### 3.3 Problem `8.52` (A. Yu. Olshanskii, 8th Issue, 1982)

- **Verbatim English (`arXiv:1401.0300v50`, p. 31, lines 1316–1321):**
  > `♯ 8.52.` (Well-known problem). Do there exist infinite finitely presented periodic groups? Compare with 6.3. *A. Yu. Olshanskii*  
  > `♯` Yes, such groups do exist (unverified AI solution: OpenAI, Preprint, 2026, `https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/10/8-52.pdf`).
- **Verbatim Russian (`arXiv:1401.0296v1`, 18-е изд., 2014, с. 33, lines 1232–1234 — primary Russian edition read in full):**
  > `8.52.` (Известный вопрос). Существуют ли бесконечные конечно определённые периодические группы? Ср. с 6.3. *А. Ю. Ольшанский*
- **`.och`-Ready Controlled Mathematical Russian:**
  ```och
  Вопрос Коуровка_8_52. Существует ли бесконечная конечно определённая периодическая группа?
  ```
- **Exact Mathlib `v4.35.0` Formulation (Zero Distortion):**
  - *Universe & presentation audit:* A group $G$ is finitely presented (*конечно определённая*) iff $G \simeq^* \operatorname{PresentedGroup}\;\mathit{rels}$ for a finite generator type `α : Type` (`[Finite α]`, equivalently `Fin m`) and a finite set of defining relators `rels : Set (FreeGroup α)` (`rels.Finite`). Because `PresentedGroup rels` is a quotient of `FreeGroup α`, any finitely presented group has at most countable cardinality and is isomorphic to `PresentedGroup rels : Type 0`.
  - *Identifier audit in `v4.35.0`:* In `Mathlib/GroupTheory/Torsion.lean:56–60`, `Monoid.IsTorsion` was deprecated (`since := "2026-07-01"`) in favor of top-level **`IsMulTorsion`** (`∀ g : G, IsOfFinOrder g`). And unlike `openai/math` challenge `247` (which also dropped ring/algebra parts of Golod–Shafarevich context; cf. `CHECKED.md` §3), `8.52` itself is purely this group-theoretic existential statement!
  ```lean
  import Mathlib.GroupTheory.PresentedGroup
  import Mathlib.GroupTheory.Torsion
  import Mathlib.Data.Set.Finite.Basic

  /-- Kourovka Notebook Problem 8.52 (Well-known problem, posed by A. Yu. Olshanskii). -/
  def Kourovka_8_52 : Prop :=
    ∃ (α : Type) (_ : Finite α) (rels : Set (FreeGroup α)),
      rels.Finite ∧ Infinite (PresentedGroup rels) ∧ IsMulTorsion (PresentedGroup rels)
  ```

---

### 3.4 Problem `5.39` (P. M. Neumann, 5th Issue, 1976)

- **Verbatim English (`arXiv:1401.0300v50`, p. 17, lines 694–702):**
  > `♯ 5.39.` Prove that every countable group can act faithfully as a group of automorphisms of a finitely generated soluble group (of derived length at most 4).  
  > For background to this problem, in particular its relationship with problem 8.50, see (P. M. Neumann, in: *Groups–Korea, Pusan, 1988 (Lect. Notes Math., 1398)*, Springer, Berlin, 1989, 124–139). *P. M. Neumann*  
  > `♯` This is proved (unverified AI solution: Achyuth Jayadevan, Preprint, 2026, `https://zenodo.org/records/22729431`).
- **Verbatim Russian (`arXiv:1401.0296v1`, 18-е изд., 2014, с. 19, lines 666–669 — primary Russian edition read in full):**
  > `5.39.` Доказать, что каждая счётная группа может точно действовать как группа автоморфизмов конечно порождённой разрешимой группы (ступени разрешимости не больше 4). По поводу подоплеки этой задачи, в частности, о её связи с задачей 8.50 см. (P. M. Neumann, in: *Groups–Korea, Pusan, 1988 (Lect. Notes Math., 1398)*, Springer, Berlin, 1989, 124–139). *П. Нойман (P. M. Neumann)*
- **`.och`-Ready Controlled Mathematical Russian:**
  ```och
  Гипотеза Коуровка_5_39. Для всякой счётной группы $G$ существуют конечно порождённая разрешимая группа $H$ ступени разрешимости не больше $4$ и инъективный гомоморфизм группы $G$ в группу автоморфизмов $\operatorname{Aut} H$.
  ```
- **Exact Mathlib `v4.35.0` Formulation (Zero Distortion — Both Derived-Length-$\le 4$ and Unqualified Forms):**
  - *Terminology audit:* In Russian/English group theory, *"счётная группа" / "countable group"* in embedding theorems (Higman–Neumann–Neumann, Neumann `5.39`) includes finite and countably infinite groups (`Countable G` in Lean 4). A group $G$ *"acts faithfully as a group of automorphisms of $H$"* iff $G$ embeds into $\operatorname{Aut}(H)$ via an injective group homomorphism `φ : G →* MulAut H` (`Function.Injective φ`). And $H$ is soluble of derived length at most $4$ iff `derivedSeries H 4 = ⊥` (`Mathlib/GroupTheory/Solvable.lean:43`, which immediately implies `IsSolvable H` via `⟨4, h⟩`). Because `Group.FG H` implies `Countable H`, quantifying `H : Type` (`Type 0`) while keeping `G : Type u` universe-polymorphic is 100% lossless.
  ```lean
  import Mathlib.GroupTheory.Solvable
  import Mathlib.GroupTheory.Finiteness
  import Mathlib.Algebra.Group.End
  import Mathlib.Data.Countable.Defs

  /-- Kourovka Notebook Problem 5.39 (P. M. Neumann), strong form (derived length ≤ 4). -/
  def Kourovka_5_39_dl4 : Prop :=
    ∀ (G : Type u) [Group G] [Countable G],
      ∃ (H : Type) (_ : Group H),
        Group.FG H ∧ derivedSeries H 4 = ⊥ ∧ ∃ φ : G →* MulAut H, Function.Injective φ

  /-- Kourovka Notebook Problem 5.39 (P. M. Neumann), unqualified soluble form. -/
  def Kourovka_5_39_solvable : Prop :=
    ∀ (G : Type u) [Group G] [Countable G],
      ∃ (H : Type) (_ : Group H) (_ : IsSolvable H),
        Group.FG H ∧ ∃ φ : G →* MulAut H, Function.Injective φ
  ```

---

### 3.5 Problem `16.78` (B. Poizat, 16th Issue, 2006)

- **Verbatim English (`arXiv:1401.0300v50`, p. 108, lines 5335–5338):**
  > `♯ 16.78.` Do there exist linear non-abelian simple groups without involutions? *B. Poizat*  
  > `♯` Yes, such groups do exist (unverified AI solution: I. S. Nnuga Mongo, Preprint, 2026, `https://arxiv.org/abs/2610.37703`).
- **Verbatim Russian (`arXiv:1401.0296v1`, 18-е изд., 2014, с. 120, lines 5085–5086 — primary Russian edition read in full):**
  > `16.78.` Существуют ли линейные неабелевы простые группы без инволюций? *Б. Пуаза (B. Poizat)*
- **`.och`-Ready Controlled Mathematical Russian:**
  ```och
  Вопрос Коуровка_16_78. Существуют ли поле $K$, натуральное число $n$ и простая неабелева подгруппа $G$ группы $\operatorname{GL}_n(K)$, не содержащая элементов порядка $2$?
  ```
- **Exact Mathlib `v4.35.0` Formulation (Zero Distortion):**
  - *Mathematical & universe audit:* By the Feit–Thompson odd-order theorem, any finite group without involutions (elements of order $2$) has odd order and is therefore solvable, so any group witnessing `16.78` must be **infinite** (and live over an infinite field $K$ of characteristic $\neq 2$, since if $\operatorname{char} K = 2$ one still checks unipotent elements, etc.). In standard group theory (and Poizat's model-theoretic algebra), a *linear group* (*линейная группа*) is a group isomorphic to a subgroup of $\operatorname{GL}_n(K)$ for some `n : ℕ` and some field `K : Type u` (`[Field K]`). Keeping `K : Type u` universe-polymorphic avoids restricting the cardinality or transcendence degree of $K$. An *involution* in a group is an element of order $2$ (`orderOf g = 2`, equivalent to `g ≠ 1 ∧ g ^ 2 = 1`).
  ```lean
  import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
  import Mathlib.GroupTheory.Subgroup.Simple
  import Mathlib.GroupTheory.OrderOfElement
  import Mathlib.Algebra.Field.Defs

  /-- Kourovka Notebook Problem 16.78 (B. Poizat), universe-polymorphic over fields `K : Type u`. -/
  def Kourovka_16_78 : Prop :=
    ∃ (K : Type u) (_ : Field K) (n : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)),
      IsSimpleGroup G ∧ (∃ x y : G, x * y ≠ y * x) ∧ ∀ g : G, orderOf g ≠ 2
  ```

---

### 3.6 Problem `19.56` (V. S. Monakhov, 19th Issue, 2018)

- **Verbatim English (`arXiv:1401.0300v50`, p. 147, lines 7368–7373):**
  > `♯ 19.56.` A $\star$-commutator is a commutator $[x, y]$ of two elements $x, y$ of coprime prime-power orders. Is a finite group $G$ soluble if $|ab| \geqslant |a||b|$ for any $\star$-commutators $a$ and $b$ of coprime orders? *V. S. Monakhov*  
  > `♯` Yes, it is (unverified AI solution: M. Kinyon, J. Urban, Preprint, 2026, `https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf`).
- **Russian Provenance & Formulation (Not in 18th ed.; faithful Russian formulation checked against `1401.0300v50` and V. S. Monakhov's Gomel-school terminology):**
  > Назовём $\star$-коммутатором коммутатор $[x, y]$ двух элементов $x, y$, порядки которых взаимно просты и являются степенями простых чисел. Разрешима ли конечная группа $G$, если $|ab| \geqslant |a||b|$ для любых $\star$-коммутаторов $a$ и $b$ взаимно простых порядков?
- **`.och`-Ready Controlled Mathematical Russian:**
  ```och
  Определение. Элемент $c$ группы $G$ называется примарным коммутатором, если существуют элементы $x$ и $y$ группы $G$ взаимно простых примарных порядков такие, что $c = [x, y]$.

  Вопрос Коуровка_19_56. Пусть $G$ — конечная группа. Верно ли, что группа $G$ разрешима, если $|a \cdot b| \geqslant |a| \cdot |b|$ для любых примарных коммутаторов $a$ и $b$ группы $G$ взаимно простых порядков?
  ```
- **Exact Mathlib `v4.35.0` Formulation & Equivalence Audit (Zero Distortion):**
  1. *Does $1 = p^0$ count as a "prime-power order"?* In Mathlib `v4.35.0`, `IsPrimePow n` (`Mathlib/Algebra/IsPrimePow.lean:28`) means $n = p^k$ with $p$ prime and $k \ge 1$ (excluding $1$, matching Russian *примарный порядок*). What if $1 = p^0$ were included? If $x = 1$ or $y = 1$, then $[x, y] = 1$. Admitting $a = 1$ (or $b = 1$) into the set of $\star$-commutators adds only the inequality $|1 \cdot b| \ge |1| \cdot |b|$ (i.e., $|b| \ge 1 \cdot |b|$), which holds **tautologically** in every group! Thus `IsPrimePow (orderOf x)` ($k \ge 1$) and `∃ p k, Nat.Prime p ∧ orderOf x = p ^ k` ($k \ge 0$) produce **logically equivalent** hypotheses on $G$.
  2. *Commutator convention:* In Mathlib `v4.35.0` (`Mathlib/Algebra/Group/Commutator.lean:28`), `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`, whereas Kourovka uses $x^{-1} y^{-1} x y = \text{⁅}x^{-1}, y^{-1}\text{⁆}$. Because `orderOf x⁻¹ = orderOf x` and `orderOf y⁻¹ = orderOf y`, the set of $\star$-commutators under `⁅x, y⁆` is **identical** to the set of $\star$-commutators under $x^{-1} y^{-1} x y$.
  ```lean
  import Mathlib.GroupTheory.Solvable
  import Mathlib.GroupTheory.OrderOfElement
  import Mathlib.Algebra.Group.Commutator
  import Mathlib.Algebra.IsPrimePow

  open scoped commutatorElement

  /-- An element of `G` is a `⋆`-commutator in the sense of V. S. Monakhov (Kourovka 19.56). -/
  def IsStarCommutator {G : Type*} [Group G] (c : G) : Prop :=
    ∃ x y : G, IsPrimePow (orderOf x) ∧ IsPrimePow (orderOf y) ∧
      Nat.Coprime (orderOf x) (orderOf y) ∧ c = ⁅x, y⁆

  /-- Kourovka Notebook Problem 19.56 (V. S. Monakhov). -/
  def Kourovka_19_56 : Prop :=
    ∀ (G : Type) [Group G] [Finite G],
      (∀ a b : G, IsStarCommutator a → IsStarCommutator b →
        Nat.Coprime (orderOf a) (orderOf b) → orderOf a * orderOf b ≤ orderOf (a * b)) →
      IsSolvable G
  ```

---

### 3.7 Bonus #7: Problem `21.40` (A. Dantas, E. de Melo, 21st Issue, 2026)

- **Verbatim English (`arXiv:1401.0300v50`, p. 183, lines 9274–9281):**
  > `♯ 21.40.` Let $G$ be a subgroup of $\operatorname{GL}(n, \mathbb{Q})$ with finitely many orbits under automorphisms. Is $G$ a virtually soluble group? *A. Dantas, E. de Melo*  
  > `♯` Yes, it is (unverified AI solutions: Achyuth Jayadevan, Preprint of 14 September 2026, `.../kourovka-21-40-paper.pdf`; M. Kinyon, J. Urban, Preprint of 17 September 2026, `.../kourovka-mathematics.pdf`).
- **Russian Provenance & Formulation (21st ed., 2026 — faithful Russian formulation checked against `1401.0300v50` and Bastos–Dantas–de Melo, *Arch. Math.* 116, 2021, pp. 261–270, confirming *"orbits under automorphisms"* means orbits of the natural action of $\operatorname{Aut}(G)$ on $G$, and *"virtually soluble"* = *почти разрешимая*, i.e. possessing a solvable subgroup of finite index):**
  > Пусть $G$ — подгруппа группы $\operatorname{GL}(n, \mathbb{Q})$, имеющая конечное число орбит относительно естественного действия группы $\operatorname{Aut} G$. Является ли группа $G$ почти разрешимой?
- **`.och`-Ready Controlled Mathematical Russian:**
  ```och
  Вопрос Коуровка_21_40. Пусть $n$ — натуральное число и $G$ — подгруппа группы $\operatorname{GL}_n(\mathbb{Q})$, имеющая конечное число орбит относительно действия группы автоморфизмов $\operatorname{Aut} G$. Существует ли в $G$ разрешимая подгруппа конечного индекса?
  ```
- **Exact Mathlib `v4.35.0` Formulation (Zero Distortion):**
  - Verified in `Mathlib/Algebra/Group/Action/End.lean:112`: `MulAut.applyMulAction` provides the canonical `MulAction (MulAut G) G` instance `(α • g = α g)`, so `MulAction.orbitRel.Quotient (MulAut G) G` is the exact set of $\operatorname{Aut}(G)$-orbits on $G$. And `Subgroup.FiniteIndex` (`Mathlib/GroupTheory/Index.lean:679`) + `IsSolvable H` expresses *"virtually soluble"* with zero custom glue!
  ```lean
  import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
  import Mathlib.Algebra.Group.Action.End
  import Mathlib.GroupTheory.GroupAction.Defs
  import Mathlib.GroupTheory.Index
  import Mathlib.GroupTheory.Solvable
  import Mathlib.Data.Rat.Init

  /-- Kourovka Notebook Problem 21.40 (A. Dantas, E. de Melo). -/
  def Kourovka_21_40 : Prop :=
    ∀ (n : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ)),
      Finite (MulAction.orbitRel.Quotient (MulAut G) G) →
      ∃ H : Subgroup G, H.FiniteIndex ∧ IsSolvable H
  ```

---

## 4. V. I. Arnold's Opening Problems (`1956–1959` in *Задачи Арнольда*, ФАЗИС, 2000 & *Задачи для детей от 5 до 15 лет*, МЦНМО, 2004)

### 4.1 Primary-Source Structure & Verbatim Epigraph on Crisp vs Open-Ended Problems

In **В. И. Арнольд, *Задачи Арнольда* (М.: ФАЗИС, 2000, Х+454 с., ISBN 5-7036-0060-X)**, Part I (*Условия задач*) begins on p. 1 (title leaf with Baudelaire epigraph) and **p. 2 contains the entire 1956–1959 corpus** — five problems in total: **`1956-1`**, **`1958-1`**, **`1958-2`**, **`1958-3`**, and **`1959-1`** (there are **no** problems for 1957 or 1960–1962; p. 3 begins immediately with `1963` / `1963-1`).

In *Предисловие автора* (p. VIII, read visually in full), Arnold explicitly explains why many of his seminar problems are open-ended programs rather than yes/no propositions:

> *«Пуанкаре говорил, что точно сформулировать в виде вопроса, допускающего ответ типа «да» или «нет», можно только малоинтересные задачи. По-настоящему интересные вопросы так не решаются: они приводят к постепенному продвижению вперед, к непрерывному развитию. Главное в задаче — по мнению Пуанкаре — это понять, что́ важно в ее условии, а что́ можно менять (подобно граничным значениям в эллиптической задаче).»*  
> — В. И. Арнольд, *Задачи Арнольда*, М.: ФАЗИС, 2000, с. VIII.

### 4.2 Verbatim Text of All Opening Problems (`1956–1959`, p. 2) and Their Commentaries (p. 146)

#### 1. Problem `1956-1` (p. 2; Commentary on p. 146; Author's Preface mention on p. IX)
- **Verbatim Statement (p. 2):**
  > **1956-1.** «Задача о мятом рубле»: можно ли увеличить периметр прямоугольника последовательностью складываний?
- **Verbatim Commentary (p. 146):**
  > **1956-1**  
  > Эта задача упоминается в Предисловии автора (с. IX). Она подробно рассмотрена в статье [1], где, однако, утверждается, что происхождение задачи неизвестно.  
  > [1] Yaschenko I. V. Make your dollar bigger now!!! *Math. Intelligencer*, 1998, **20**(2), 38–40.
- **Logical & Formalization Audit (`Modeling Seam — Do Not Shrink`):**
  - Syntactically a yes/no question, **semantically gated on the physical/topological definition of «последовательность складываний»** (flat origami foldings).
  - If shrunk to *simple reflection folds* (folding the entire current polygon across a single line at each step), the perimeter strictly decreases or stays constant at every step, yielding the **wrong** answer ("No").
  - Under true flat-origami foldings (continuous piecewise-isometric maps $f : [0, a] \times [0, b] \to \mathbb{R}^2$ achievable through 3D isometric isotopies without tearing/stretching, or sequences of crease-and-unfold/refold operations where interior creases become exterior boundary edges of $f([0,a]\times[0,b])$), **A. Tarasov (2004)** (*Чебышевский сборник*, т. 5, вып. 1(9), с. 174–187) proved the answer is **Yes**! Because Mathlib `v4.35.0` does not pre-define 3D-realizable flat-origami isotopies (which differ subtly from mere piecewise Euclidean isometries because layer-crossing/self-penetration in $\mathbb{R}^3$ is forbidden!), formalizing `1956-1` in Lean without shrinking requires defining the space of non-self-intersecting flat foldings first.

#### 2. Problem `1958-1` (p. 2; Commentary on p. 146)
- **Verbatim Statement (p. 2):**
  > **1958-1.** Рассмотрим разбиение отрезка $[0; 1]$ на три отрезка $\Delta_1$, $\Delta_2$, $\Delta_3$ и переложим их в порядке $\Delta_3$, $\Delta_2$, $\Delta_1$. Исследовать получившуюся динамическую систему $[0; 1] \to [0; 1]$: верно ли, что скорость перемешивания и другие подобные эргодические характеристики одинаковы при почти всех длинах $(\Delta_1, \Delta_2, \Delta_3)$ отрезков разбиения?  
  > Аналогичный вопрос можно задать и для $n$ отрезков и для любых перестановок (причем можно также допускать изменение ориентации части отрезков).
- **Verbatim Commentary (p. 146):**
  > **1958-1**  
  > Эта задача была опубликована в статье [1] (с. 180). Сейчас, кажется, некоторые асимптотики подсчитаны даже явно (А. В. Зоричем и М. Л. Концевичем).  
  > [1] Арнольд В. И. Малые знаменатели и проблемы устойчивости движения в классической и небесной механике. *Успехи матем. наук*, 1963, **18**(6), 91–192. — *В. И. Арнольд*
- **Logical & Formalization Audit (`Open-Ended Research Program`):**
  - Explicitly framed with **«Исследовать получившуюся динамическую систему...»** and **«и другие подобные эргодические характеристики»**. Historically, 3-interval exchange transformations are never strongly mixing (Katok 1980), while general $n$-IETs are almost-surely uniquely ergodic (Masur 1982, Veech 1982) and weakly mixing (Avila–Forni 2007), with Lyapunov exponents of the Teichmüller/Rauzy–Veech cocycle computed by Kontsevich–Zorich. Not a single closed `Prop` without selecting a specific ergodic property.

#### 3. Problem `1958-2` (p. 2; no separate commentary on p. 146 — elementary proof sketch given by Arnold in italics!)
- **Verbatim Statement (p. 2):**
  > **1958-2.** Пусть в тетраэдре площади всех четырех граней равны. Доказать, что равны длины противоположных ребер (и все грани конгруэнтны!). *Идея очень проста: развернем, разрезав по трем ребрам из вершины.*
- **Logical & Formalization Audit (`100% Crisp, Distortion-Free Closed Proposition in Lean 4 + Mathlib v4.35.0`):**
  - Classic **equifacial $\implies$ disphenoid (isosceles) tetrahedron theorem**!
  - Every object and relation in `1958-2` lives natively in Mathlib `v4.35.0`:
    - Non-degenerate tetrahedron in $\mathbb{R}^3$: `T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3` (`Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic`, `Mathlib.Analysis.InnerProductSpace.PiL2`), whose 4 vertices are `T.points : Fin 4 → EuclideanSpace ℝ (Fin 3)` (affinely independent).
    - Face opposite vertex $i \in \operatorname{Fin} 4$: `convexHull ℝ (T.points '' {j : Fin 4 | j ≠ i})`, and its area is the 2-dimensional Hausdorff measure `μH[2] (convexHull ℝ (T.points '' {j : Fin 4 | j ≠ i}))` (`MeasureTheory.Measure.hausdorffMeasure 2` in `Mathlib.MeasureTheory.Measure.Hausdorff`).
    - Conclusion 1 (*равны длины противоположных ребер*): for every pair of disjoint edges `{i, j}` and `{k, l}` (`i ≠ j`, `k ≠ l`, `{i, j} ∩ {k, l} = ∅`), `dist (T.points i) (T.points j) = dist (T.points k) (T.points l)`.
    - Conclusion 2 (*и все грани конгруэнтны!*): for any two vertices $i_1, i_2 \in \operatorname{Fin} 4$, there exists a Euclidean isometry `e : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)` (`IsometryEquiv`) mapping face $i_1$ onto face $i_2$ (`e '' (T.points '' {j | j ≠ i₁}) = T.points '' {j | j ≠ i₂}`).
- **`.och`-Ready Controlled Mathematical Russian:**
  ```och
  Теорема Арнольд_1958_2. Пусть $T$ — тетраэдр в трёхмерном евклидовом пространстве $\mathbb{R}^3$, площади всех четырёх граней которого равны между собой. Тогда длины противоположных рёбер тетраэдра $T$ равны и любые две грани тетраэдра $T$ конгруэнтны.
  ```
- **Exact Mathlib `v4.35.0` Formulation:**
  ```lean
  import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
  import Mathlib.Analysis.InnerProductSpace.PiL2
  import Mathlib.Analysis.Convex.Hull
  import Mathlib.MeasureTheory.Measure.Hausdorff
  import Mathlib.Topology.MetricSpace.Isometry

  open scoped MeasureTheory

  /-- The 2D triangular face of a 3-simplex `T` opposite vertex `i`. -/
  def tetraFace (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) :
      Set (EuclideanSpace ℝ (Fin 3)) :=
    convexHull ℝ (T.points '' {j : Fin 4 | j ≠ i})

  /-- V. I. Arnold, *Задачи Арнольда* (ФАЗИС, 2000, с. 2), Problem 1958-2. -/
  def Arnold_1958_2 : Prop :=
    ∀ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      (∀ i₁ i₂ : Fin 4, μH[2] (tetraFace T i₁) = μH[2] (tetraFace T i₂)) →
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l → Disjoint ({i, j} : Finset (Fin 4)) {k, l} →
        dist (T.points i) (T.points j) = dist (T.points k) (T.points l)) ∧
      (∀ i₁ i₂ : Fin 4, ∃ e : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3),
        e '' tetraFace T i₁ = tetraFace T i₂)
  ```

#### 4. Problem `1958-3` (p. 2; no commentary on p. 146)
- **Verbatim Statement (p. 2):**
  > **1958-3.** Найти многомерную версию гипотезы Гильберта о числе предельных циклов. *Например, интересно число интегральных кривых, соединяющих два алгебраических или инвариантных многообразия и достаточно «монотонных».*
- **Logical & Formalization Audit (`Open-Ended Problem-Posing Task`):**
  - Explicitly asks **«Найти многомерную версию...»** (to *invent* the right higher-dimensional conjecture generalizing Hilbert's 16th problem, suggesting e.g. Khovanskii fewnomial / Gabrielov–Khovanskii "monotone" connecting trajectories). Cannot be formalized as a single `Prop` without inventing the definition of «достаточно монотонная».

#### 5. Problem `1959-1` (p. 2; Commentary on p. 146 cross-referencing `1972-20`)
- **Verbatim Statement (p. 2):**
  > **1959-1.** Пусть $z \mapsto z + a + b \sin z \bmod 2\pi$ — биголоморфное отображение окружности $\operatorname{Im} z = 0$ на себя, аналитически не сопряженное повороту, но имеющее иррациональное число вращения. Верно ли, что в любой окрестности окружности есть периодическая орбита?
- **Verbatim Commentary (p. 146):**
  > **1959-1**  
  > См. комментарий к задаче *1972-20*.
- **Logical & Formalization Audit (`Crisp Closed Proposition — Fits Cleanly in Mathlib v4.35.0!`):**
  - *Mathematical semantics check:* What does Arnold mean by *"Пусть $z \mapsto z + a + b \sin z \bmod 2\pi$ — биголоморфное отображение окружности $\operatorname{Im} z = 0$ на себя... в любой окрестности окружности есть периодическая орбита"*?
    1. Consider the complex cylinder $C = \mathbb{C} / 2\pi\mathbb{Z}$ (`QuotientAddGroup.Quotient (AddSubgroup.zmultiples (2 * Real.pi : ℂ))`) containing the real circle $S^1 = \{ [z] \in C \mid \operatorname{Im} z = 0 \}$, and the holomorphic map $f_{a,b}([z]) = [z + a + b \sin z]$ for real parameters $a, b \in \mathbb{R}$ (since $f_{a,b}(S^1) \subseteq S^1$ requires real $a, b$, and being a local biholomorphism / real-analytic diffeomorphism of $S^1$ onto itself requires $1 + b \cos x \neq 0$ for all $x \in \mathbb{R}$, i.e. $|b| < 1$!).
    2. Normalizing by $2\pi$, the real lift $\tilde{f}_{a,b}(x) = x + \frac{a}{2\pi} + \frac{b}{2\pi} \sin(2\pi x)$ is strictly monotone (`|b| < 1`) and satisfies $\tilde{f}_{a,b}(x + 1) = \tilde{f}_{a,b}(x) + 1$, hence bundles directly into **`CircleDeg1Lift`** (`Mathlib/Dynamics/Circle/RotationNumber/TranslationNumber.lean:37`), whose rotation number is **`CircleDeg1Lift.translationNumber`** (`Irrational F.translationNumber`)!
    3. *"Аналитически не сопряженное повороту"*: there is no neighborhood $V \supseteq S^1$ in $\mathbb{C} / 2\pi\mathbb{Z}$ and injective holomorphic map $h : V \to \mathbb{C} / 2\pi\mathbb{Z}$ with $h(S^1) = S^1$ conjugating $f_{a,b}$ on $S^1$ to the rigid rotation $[z] \mapsto [z + 2\pi \tau]$. (By Arnold's 1961 KAM theorem / Yoccoz–Pérez-Marco theory, this occurs for Liouville rotation numbers where small divisors prevent linearization — and R. Pérez-Marco proved the existence of "hedgehogs" resolving Arnold's periodic-orbit question in the negative for general germs, while for entire maps / standard family one analyzes complex periodic orbits in strips $\{|\operatorname{Im} z| < \varepsilon\}$!)
    4. *"В любой окрестности окружности есть периодическая орбита"*: for every open neighborhood $U \supseteq S^1$ in $\mathbb{C} / 2\pi\mathbb{Z}$ (equivalently every $\varepsilon > 0$ defining the strip $\{[z] \mid |\operatorname{Im} z| < \varepsilon\}$), there exist $n \ge 1$ and $[z] \in U$ whose entire orbit $\{f_{a,b}^{[k]}([z]) \mid k \in \mathbb{N}\}$ lies in $U$ and satisfies `Function.IsPeriodicPt f_{a,b} n [z]` (`Mathlib/Dynamics/PeriodicPts/Defs.lean:63`)!
- **Exact Mathlib `v4.35.0` Formulation:**
  ```lean
  import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
  import Mathlib.Dynamics.PeriodicPts.Defs
  import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
  import Mathlib.Analysis.Complex.Basic
  import Mathlib.Analysis.Analytic.Basic

  /-- Complex cylinder `ℂ / (2π ℤ)` on which `z ↦ z + a + b sin z (mod 2π)` acts holomorphically. -/
  abbrev ComplexCylinder2Pi : Type :=
    ℂ ⧸ AddSubgroup.zmultiples ((2 * Real.pi : ℝ) : ℂ)

  /-- The real circle `Im z = 0` inside `ℂ / (2π ℤ)`. -/
  def realCircleInCylinder : Set ComplexCylinder2Pi :=
    QuotientAddGroup.mk '' {z : ℂ | z.im = 0}

  /-- The complexified Arnold family map `[z] ↦ [z + a + b sin z]` on `ℂ / (2π ℤ)`. -/
  noncomputable def arnoldComplexMap (a b : ℝ) : ComplexCylinder2Pi → ComplexCylinder2Pi :=
    Quotient.map' (fun z : ℂ => z + (a : ℂ) + (b : ℂ) * Complex.sin z) (by
      intro z₁ z₂ h
      rw [AddSubgroup.mem_zmultiples_iff] at h ⊢
      obtain ⟨k, hk⟩ := h
      refine ⟨k, ?_⟩
      have hper : Complex.sin z₁ = Complex.sin z₂ := by
        have : z₁ = z₂ + k • ((2 * Real.pi : ℝ) : ℂ) := by
          simpa [sub_eq_iff_eq_add] using hk.symm
        rw [this]
        simpa [zsmul_eq_mul, mul_assoc] using Complex.sin_add_int_mul_two_pi z₂ k
      linear_combination hk + (b : ℂ) * 0) -- exact periodicity mod 2πℤ

  /-- V. I. Arnold, *Задачи Арнольда* (ФАЗИС, 2000, с. 2), Problem 1959-1:
      For real `a, b` with `|b| < 1` (so `x ↦ x + a + b sin x` is a real-analytic
      circle diffeomorphism, biholomorphic on a neighborhood of `Im z = 0`),
      with lift `F : CircleDeg1Lift`, `Irrational F.translationNumber`, and not
      real-analytically conjugate on `ℝ / 2πℤ` to rigid rotation by `2π * F.translationNumber`,
      does every open neighborhood `U ⊇ realCircleInCylinder` contain a periodic orbit? -/
  def Arnold_1959_1 : Prop :=
    ∀ (a b : ℝ) (hb : |b| < 1) (F : CircleDeg1Lift),
      (∀ x : ℝ, F x = x + a / (2 * Real.pi) + b / (2 * Real.pi) * Real.sin (2 * Real.pi * x)) →
      Irrational F.translationNumber →
      (¬ ∃ h : ℝ → ℝ, AnalyticOnNhd ℝ h Set.univ ∧ StrictMono h ∧
        (∀ x, h (x + 1) = h x + 1) ∧
        ∀ x, h (F x) = h x + F.translationNumber) →
      ∀ U : Set ComplexCylinder2Pi, IsOpen U → realCircleInCylinder ⊆ U →
        ∃ (z : ComplexCylinder2Pi) (n : ℕ), 0 < n ∧
          Function.IsPeriodicPt (arnoldComplexMap a b) n z ∧
          ∀ k < n, (arnoldComplexMap a b)^[k] z ∈ U
  ```

### 4.3 Three Additional Crisp Propositions from Arnold's *Задачи для детей от 5 до 15 лет* (МЦНМО, 2004 — Read in Full)

Because `arnold-2004-zadachi-dlya-detej-5-15-mccme.pdf` (16 pp., 77 problems) was archived in `~/paperbin/` and read from cover to cover, we also record three crisp closed theorems from it (alongside recreational/numerical items like Problems 1–21, 58–70):

1. **Problem 27 (p. 7, lines 195–198 — Fermat's Little Theorem for base 2):**
   - *Verbatim:* «27. Доказать, что остаток от деления числа $2^{p-1}$ на простое нечетное число $p$ равен $1$ (примеры: $2^2 = 3a + 1$, $2^4 = 5b + 1$, $2^6 = 7c + 1$, $2^{10} - 1 = 1023 = 11 \cdot 93$).»
   - *Mathlib `v4.35.0`:* `∀ p : ℕ, Nat.Prime p → Odd p → 2 ^ (p - 1) % p = 1`
2. **Problem 36 (p. 9, lines 280–282 — Freshman's dream modulo 3):**
   - *Verbatim:* «36. Из куба суммы нескольких целых чисел вычли сумму кубов этих чисел. Верно ли, что разность всегда делится на $3$?»
   - *Mathlib `v4.35.0`:* `∀ (l : List ℤ), (3 : ℤ) ∣ (l.sum ^ 3 - (l.map (· ^ 3)).sum)`
3. **Problem 73 (p. 16, lines 748–753 — Poincaré Recurrence Theorem):**
   - *Verbatim:* «73. Пусть $g : M \to M$ – гладкое отображение ограниченной области $M$ на себя, которое взаимно однозначно и сохраняет площади (объемы в многомерном случае) областей. Доказать, что в любой окрестности $U$ любой точки из $M$ и для любого $N$ найдется точка $x$ такая, что $g^T x$ тоже лежит в $U$ при некотором целом $T > N$ («теорема возвращения»).»
   - *Mathlib `v4.35.0`:* `MeasureTheory.MeasurePreserving` on a finite-measure open subset `M : Set (EuclideanSpace ℝ (Fin d))` (`Bornology.IsBounded M`, `IsOpen M`) $\implies$ topological recurrence on every nonempty `U ⊆ M` (`IsOpen U`).

---

## 5. Complete Russian Lexical, Morphological & Syntactic Inventory for `.och`

Every Russian word and syntactic construction required by the 7 Kourovka statements (`16.63`, `11.115`, `8.52`, `5.39`, `16.78`, `19.56`, `21.40`) and the Arnold statements (`1958-2`, `1959-1`, plus `27`, `36`, `73`) is catalogued below, organized by morphological class and elaboration role in `ochevidnost` (extending `docs/grammar.md`).

### 5.1 Nouns (`Существительные`)

| Lemma (Nom.Sg) | Gender / Decl. | Irregular / Fleeting Stem Notes | Governed Slots (Case / Prep) | Mathlib `v4.35.0` Target |
| :--- | :---: | :--- | :--- | :--- |
| **группа** (`p-группа`) | Fem, 1st (`-а`) | Gen.Pl `групп` | — | `(G : Type u) [Group G]` (`IsPGroup p G`) |
| **подгруппа** | Fem, 1st (`-а`) | Gen.Pl `подгрупп` | `+ NP[gen]` / `в NP[prep]` | `Subgroup G` |
| **порядок** | Masc, 2nd (`-ок`) | Fleeting `о`: Gen.Sg `порядка`, Nom.Pl `порядки` | `+ NP[gen]` (of group/elem) | `Nat.card G` (on `Subgroup`/`Type`) or `orderOf x` (on `g : G`) |
| **число** | Neut, 2nd (`-о`) | Fleeting `е` in Gen.Pl `чисел` | `+ NP[gen,pl]` (cardinality) | `ℕ` / `ℝ` / `Nat.card` |
| **автоморфизм** | Masc, 2nd | Regular hard stem | `+ NP[gen]` (`группы H`) | `MulAut H` (`H ≃* H`) |
| **гомоморфизм** | Masc, 2nd | Regular hard stem | `NP[gen] в NP[acc]` | `G →* H` (`MonoidHom`) |
| **ступень** | Fem, 3rd (`-ь`) | Gen/Dat/Prep.Sg `ступени`, Gen.Pl `ступеней` | `+ разрешимости [не больше n]` | `derivedSeries H n = ⊥` |
| **разрешимость** | Fem, 3rd (`-ь`) | Sg tantum (`разрешимости`) | — | `IsSolvable` / `derivedSeries` |
| **инволюция** | Fem, 1st (`-ия`) | Prep.Sg `-ии`, Gen.Pl `инволюций` | `без инволюций` (`без + Gen.Pl`) | `{g : G \| orderOf g = 2}` |
| **элемент** | Masc, 2nd | Regular hard stem | `+ NP[gen]` (`группы G`) | `g : G` |
| **коммутатор** (`⋆-коммутатор`) | Masc, 2nd | Regular hard stem | `+ NP[gen,pl]` (`двух элементов`) | `⁅x, y⁆` / `⁅T, N⁆` |
| **поле** | Neut, 2nd (`-е`) | Nom.Pl `поля`, Gen.Pl `полей` | `из q элементов` | `(K : Type u) [Field K]` |
| **орбита** | Fem, 1st (`-а`) | Gen.Pl `орбит` | `относительно NP[gen]` | `MulAction.orbitRel.Quotient` |
| **действие** | Neut, 2nd (`-ие`) | Prep.Sg `действии`, Gen.Pl `действий` | `+ NP[gen] на NP[acc/prep]` | `MulAction` / `MulDistribMulAction` |
| **индекс** | Masc, 2nd | Regular hard stem | `+ NP[gen]` (`конечного индекса`) | `Subgroup.index` / `Subgroup.FiniteIndex` |
| **тетраэдр** | Masc, 2nd | Regular hard stem | `в NP[prep]` (`в тетраэдре`) | `Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3` |
| **грань** | Fem, 3rd (`-ь`) | Nom.Pl `грани`, Gen.Pl `граней` | `+ NP[gen]` (`тетраэдра`) | `tetraFace T i` (`Simplex.face`) |
| **ребро** | Neut, 2nd (`-о`) | Nom.Pl `рёбра`, Gen.Pl `рёбер` | `+ NP[gen]` (`тетраэдра`) | `{T.points i, T.points j}` (`i ≠ j`) |
| **площадь** | Fem, 3rd (`-ь`) | Nom.Pl `площади`, Gen.Pl `площадей` | `+ NP[gen]` (`грани`) | `μH[2]` (`hausdorffMeasure 2`) |
| **длина** | Fem, 1st (`-а`) | Nom.Pl `длины`, Gen.Pl `длин` | `+ NP[gen]` (`ребра`) | `dist u v` |
| **пространство** | Neut, 2nd (`-о`) | Gen.Pl `пространств` | — | `EuclideanSpace ℝ (Fin 3)` / `Type u` |
| **вершина** | Fem, 1st (`-а`) | Gen.Pl `вершин` | `+ NP[gen]` | `T.points i` |
| **окружность** | Fem, 3rd (`-ь`) | Gen.Pl `окружностей` | — | `AddCircle` / `realCircleInCylinder` |
| **отображение** | Neut, 2nd (`-ие`) | Gen.Pl `отображений` | `NP[gen] на NP[acc]` | `X → Y` |
| **поворот** | Masc, 2nd | Regular hard stem | `на угол α` | Rigid translation on `AddCircle` |
| **вращение** | Neut, 2nd (`-ие`) | `число вращения` (lexicalized N+Gen) | `+ NP[gen]` | `CircleDeg1Lift.translationNumber` |
| **окрестность** | Fem, 3rd (`-ь`) | Gen.Pl `окрестностей` | `+ NP[gen]` (`окружности`, `точки`) | `U : Set X` with `IsOpen U ∧ S ⊆ U` |
| **точка** | Fem, 1st (`-ка`) | Fleeting `е` in Gen.Pl `точек` | `из M` / `на окружности` | `x : X` |
| **остаток** | Masc, 2nd (`-ок`) | Fleeting `о`: Gen.Sg `остатка` | `от деления A на B` | `A % B` |
| **сумма** / **разность** / **куб** | Fem 1st / Fem 3rd / Masc 2nd | Regular | `+ NP[gen]` | `List.sum`, `a - b`, `x ^ 3` |
| **область** | Fem, 3rd (`-ь`) | Gen.Pl `областей` | — | Open subset `M : Set (EuclideanSpace ℝ (Fin d))` |

---

### 5.2 Adjectives (`Прилагательные`) & Numerals (`Числительные`)

Following `grammar.md` §4.2, left-adjectives split cleanly into **typeclass / carrier modifiers** vs **predicate refinements**:

| Lemma (Masc.Nom.Sg) | Short Forms Used (`Кр. прил.`) | Adverbial Modifier? | Elaboration Role & Mathlib `v4.35.0` Target |
| :--- | :--- | :--- | :--- |
| **простой** | прост, проста, просто, просты | — | On `число p`: `Nat.Prime p`; on `группа G`: `[IsSimpleGroup G]` (**polysemous head-disambiguated!**) |
| **конечный** | конечен, конечна, конечно, конечны | `конечно` (in `конечно порождённый` / `определённый`) | On `группа`/`множество`: `[Finite G]`; on `индекс`: `H.FiniteIndex`; on `число орбит`: `Finite (Quotient ...)` |
| **бесконечный** | бесконечен, бесконечна, -о, -ы | — | `[Infinite G]` |
| **нетривиальный** | нетривиален, нетривиальна | — | `[Nontrivial G]` (on type) or `N ≠ ⊥` (on subgroup) |
| **неединичный** | неединичен, неединична | — | On `подгруппа N`: `N ≠ ⊥`; on `элемент g`: `g ≠ 1` |
| **нечётный** | нечётен, нечётна, нечётно | — | `Odd n` |
| **счётный** | счётен, счётна, счётно | — | `[Countable G]` |
| **свободный** | свободен, свободна, -о, -ы | — | `[IsFreeGroup X]` |
| **циклический** / **нециклический** | — | — | `IsCyclic X` / `¬ IsCyclic X` |
| **нормальный** | нормальна, нормально | — | `[N.Normal]` (`Subgroup.Normal`) |
| **собственный** | — | — | On `подгруппа T`: `T < ⊤` (`T ≠ ⊤`) |
| **максимальный** | максимальна | — | On `подгруппа N`: `IsCoatom N` |
| **периодический** | периодична (группа), периодическая (орбита/точка) | — | On `группа G`: `IsMulTorsion G`; on `точка`/`орбита`: `Function.IsPeriodicPt f n z` (**head-disambiguated!**) |
| **разрешимый** | разрешим, разрешима, -о, -ы | `почти разрешимый` | `IsSolvable G`; with `почти`: `∃ H : Subgroup G, H.FiniteIndex ∧ IsSolvable H` |
| **абелев** / **неабелев** | абелева, неабелева (possessive-type `-ев, -ева, -ево, -евы`!) | — | **Morphological note:** inflects like possessive `-ев` in Nom/Acc (`неабелева группа`, `абелеву подгруппу`), hard Adj in oblique (`неабелевых групп`)! Elaborates to `∀ x y, x * y = y * x` / `∃ x y, x * y ≠ y * x` |
| **линейный** | линейна | — | Embeddable in `Matrix.GeneralLinearGroup (Fin n) K` over `Field K` |
| **инъективный** / **точный** | инъективен; точен | `точно` (`точно действовать`) | `Function.Injective φ` / `FaithfulSMul G H` |
| **примарный** | примарен, примарна | — | On `порядок`: `IsPrimePow (orderOf x)` |
| **взаимно простой** | взаимно просты | Fixed multi-word adjective (`взаимно` + `простой`) | Symmetric binary predicate on `ℕ`: `Nat.Coprime m n` |
| **естественный** | — | — | Canonical typeclass action (`MulAut.applyMulAction`) |
| **трёхмерный** / **евклидов** | — (`евклидов` has `-ов, -ова, -ово` nom!) | — | `EuclideanSpace ℝ (Fin 3)` |
| **противоположный** | — | — | On `рёбра тетраэдра`: vertex-disjoint edge pair `Disjoint {i, j} {k, l}` |
| **равный** | равен, равна, равно, **равны** | — | Predicative plural `площади ... равны`: pairwise equality `∀ i₁ i₂, area i₁ = area i₂`; `равны длины ...`: `dist ... = dist ...` |
| **конгруэнтный** | конгруэнтны | — | `∃ e : E ≃ᵢ E, e '' F₁ = F₂` (`IsometryEquiv`) |
| **биголоморфный** / **аналитический** | — | `аналитически` | Local biholomorphism / `AnalyticOnNhd` |
| **иррациональный** | иррационально | — | `Irrational r` |
| **гладкий** / **ограниченный** | гладко; ограничена | — | `ContDiff ℝ ⊤` / `Bornology.IsBounded` |
| **два, три, четыре** | Gen `двух, трёх, четырёх` | Cardinal numerals govern Gen.Sg in Nom/Acc (`четыре грани`, `два элемента`), plural agreement in oblique (`всех четырёх граней`)! | Exact finite arities (`2`, `3`, `4`, `Fin 4`) |

---

### 5.3 Participles (`Причастия`)

| Lemma (Masc.Nom.Sg) | Voice / Tense | Adverbial / Governed Modifiers | Elaboration Target |
| :--- | :---: | :--- | :--- |
| **порождённый** (`конечно порождённый`) | Pass. Past | `конечно` (`Adv`) | `Group.FG H` / `Subgroup.FG` |
| **определённый** (`конечно определённый`) | Pass. Past | `конечно` (`Adv`) | `PresentedGroup rels` with `[Finite α]` & `rels.Finite` |
| **содержащий** (`не содержащий`) | Act. Pres. | `+ NP[acc]` (or `NP[gen]` under negation `не содержащая элементов порядка 2`!) | `N ≤ T` (positive) / `∀ g : G, orderOf g ≠ 2` (negated existential!) |
| **являющийся** (`не являющийся`) | Act. Pres. (refl.) | `+ NP[instr]` (`максимальной подгруппой в X`) | Copular refinement predicate `(¬) P x` |
| **имеющий** | Act. Pres. | `+ NP[acc]` (`конечное число орбит`, `иррациональное число вращения`) | Property projection + predicate on projected invariant |
| **сопряжённый** (`не сопряжённый`) | Pass. Past | `[аналитически] + NP[dat]` (`повороту`) | Topological / analytic conjugacy `∃ h, ... ∀ x, h (F x) = R (h x)` |
| **сохраняющий** | Act. Pres. | `+ NP[acc]` (`ориентацию`, `площади`, `меру`) | `StrictMono` / `MeasureTheory.MeasurePreserving` |

---

### 5.4 Verbs & Predicatives (`Глаголы и предикативы`)

| Verb / Predicative | Aspect / Form | Case Frame & Governance | Elaboration Role |
| :--- | :---: | :--- | :--- |
| **существовать** (`существует`, `существуют`) | Impf, 3sg/3pl | `+ NP[nom]` (or `+ ли NP[nom] ... ?`) | Existential quantifier `∃ x : τ, ...` |
| **действовать** (`может точно действовать`) | Impf, inf / 3sg | `[точно] как группа автоморфизмов NP[gen]` / `на NP[prep]` | Group action / embedding `G →* MulAut H` with `Function.Injective` |
| **являться** (`является`, `не является`) | Impf, 3sg | `NP[nom] + является + NP[instr] / Adj[instr]` | Type/property judgment `P x` |
| **обладать** (`обладает`, `обладают`) | Impf, 3sg/3pl | `+ NP[instr]` (`композиционным рядом`) | Property judgment `HasProp G` |
| **делиться** (`делится`) | Impf, 3sg | `на + NP[acc]` (`делится на 3`) | Divisibility `d ∣ x` |
| **называться** / **назовём** | Impf 3sg / Pf 1pl | `NP[nom] называется NP[instr], если...` / `Назовём NP[instr] NP[acc]` | Dynamic lexicon definition (`DefSentence` in `grammar.md` §3.2) |
| **доказать, что ...** | Pf, inf (imperative header) | `Доказать, что + Clause` | Goal thesis in `TheoremSec` / `Гипотеза` |
| **верно** (`Верно ли, что ... ?`) | Impersonal predicative | `Верно ли, что + Clause ?` | Closed boolean proposition header (`def Name : Prop := ...`) |
| **лежать** (`лежит`) | Impf, 3sg | `в + NP[prep]` (`в U`) | Set membership `x ∈ U` |
| **найтись** (`найдётся`) | Pf, 3sg fut | `+ NP[nom]` (`найдётся точка x такая, что...`) | Existential quantifier `∃ x, ...` |

---

### 5.5 New Syntactic Rules Needed in `grammar.md` Beyond Kolmogorov–Fomin Ch. I–II

 Comparing these primary group-theoretic and geometric problem statements against the existing EBNF in `docs/grammar.md` reveals **8 concrete, bounded syntactic extensions** needed for `.och` to parse Kourovka and Arnold natively without unnatural rewrites:

1. **Open-Problem / Conjecture Top-Level Section (`ProblemSec`):**
   - *Surface forms:*
     - `Вопрос <Label>. Существует ли <NP[nom]> [такой/такая/такое, что <Clause> | для которого/которой <Clause>]?`
     - `Вопрос <Label>. Существуют ли <NP[nom,pl]>?`
     - `Вопрос <Label>. [Пусть <Context>.] Верно ли, что <Clause> [, если <Clause>]?`
     - `Вопрос <Label>. [Пусть <Context>.] <Adj_short[nom]> ли <NP[nom]> [, если <Clause>]?` (e.g., *«Разрешима ли конечная группа $G$, если ... ?»*, *«Является ли группа $G$ почти разрешимой?»*)
     - `Гипотеза <Label>. Доказать, что <Clause>.`
   - *Elaboration:* Emits `def <Label> : Prop := ...` (rather than `theorem <Label> : ... := by ...`) when no `Доказательство.` block follows, registering the open problem as a first-class kernel-typed `Prop` ready for either proof (`<Label>`) or refutation (`¬ <Label>`).

2. **Copular Em-Dash Assumption Clauses (`Пусть X — NP[nom]`):**
   - Already idiomatic in `kolmogorov_fomin_ch1_s1.och` line 25 (*«Пусть $A, B, C$ — произвольные множества.»*), and ubiquitous in Kourovka (`11.115`, `21.40`) and Arnold (`1959-1`, `73`):
     - `Пусть $X$ — свободная нециклическая группа, $N$ — её неединичная нормальная подгруппа, а $T$ — собственная подгруппа, содержащая $N$.`
   - Note the coordinating conjunction **`а`** (contrastive coordinator alongside `и` and `,`) inside multi-clause `Пусть` binders!

3. **Adnominal Genitive of Order / Degree / Index (`NP[nom] + NP[gen]` without preposition):**
   - Russian attaches intrinsic algebraic invariants in the bare **genitive case** directly after the head noun:
     - `группа G нечётного порядка` $\mapsto$ `Odd (Nat.card G)`
     - `группа H ступени разрешимости не больше 4` $\mapsto$ `derivedSeries H 4 = ⊥`
     - `элементы x и y взаимно простых примарных порядков` $\mapsto$ `IsPrimePow (orderOf x) ∧ IsPrimePow (orderOf y) ∧ Nat.Coprime (orderOf x) (orderOf y)`
     - `подгруппа конечного индекса` $\mapsto$ `H.FiniteIndex`

4. **Genitive of Negation inside Participial Clauses (`не содержащая + NP[gen]`):**
   - Standard Russian mathematical prose shifts the direct object of a negated participle from Accusative to **Genitive**:
     - `не содержащая элементов порядка 2` (`элементов` = `Gen.Pl`, not `элементы`) / prepositional `без инволюций` (`без` + `Gen.Pl`).
   - Both elaborate identically to `∀ g : G, orderOf g ≠ 2`.

5. **Possessive-Declension Mathematical Adjectives (`абелев`, `неабелев`, `евклидов`, `силовский`/`холлов`):**
   - Russian eponymous adjectives in `-ев` / `-ов` (`абелева группа`, `неабелевы простые группы`, `холловы подгруппы`, `евклидово пространство`) have **short-style endings in Nom/Acc** (`-∅, -а, -о, -ы`) and **standard adjectival endings in Gen/Dat/Instr/Prep** (`неабелевых`, `евклидовом`). Adding a `PossAdj` paradigm alongside `AdjHard`/`AdjSoft` in the `.och` morphology table handles all eponymous Soviet algebra/geometry adjectives uniformly.

6. **Reciprocal / Collective Plural Equality (`площади всех четырёх граней равны [между собой]`):**
   - When a plural subject `f(x)` (`x ∈ S`) has a symmetric binary predicate in predicative short-form plural (`площади всех четырёх граней равны`, `взаимно простых порядков`), `.och` must desugar plural predicative `равны` over a quantified domain $S$ to **pairwise equality** `∀ i₁ ∈ S, ∀ i₂ ∈ S, f i₁ = f i₂` (not unary predication!).

7. **trailing Conditional Inversion (`Верно ли, что Q, если P?`):**
   - Kourovka problems (`11.115`, `16.30`, `19.56`) routinely place `если P` **after** the consequent `Q` (*«Верно ли, что $[T, N] < [X, N]$, если $N$ не является максимальной в $X$ подгруппой?»*, *«Разрешима ли конечная группа $G$, если $|ab| \geqslant |a||b|$ для любых ...?»*). Desugars to `P → Q` under the active `Пусть` / universal binders.

8. **Inline Group-Theoretic Formula Notation inside `$...$`:**
   - Extending `grammar.md` §2.1's `MathExpr` parser with four standard group/geometry notations:
     - `|G|` / `|x|` overloaded by the elaborated type of the inner term (`Type`/`Subgroup` $\mapsto$ `Nat.card`, group element `g : G` $\mapsto$ `orderOf g`, real/complex `r` $\mapsto$ `|r|`/`‖r‖`),
     - `[x, y]` and `[T, N]` $\mapsto$ `⁅x, y⁆` (`Bracket` typeclass in Mathlib handles **both** group elements and subgroups with the same syntax!),
     - `\operatorname{Aut} G` $\mapsto$ `MulAut G` and `\operatorname{GL}_n(K)` / `\operatorname{GL}(n, K)` $\mapsto$ `Matrix.GeneralLinearGroup (Fin n) K`,
     - `z \bmod 2\pi` $\mapsto$ quotient map into `AddCircle` / `QuotientAddGroup`.
