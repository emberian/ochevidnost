# `HORSESHIT.md` — What Is Still Scaffolding, Ventriloquism, or Too Narrow

`ochevidnost` currently compiles two real sections of Kolmogorov and Fomin (*Элементы теории функций и функционального анализа*, Ch. I § 1 pp. 17–19 and Ch. II § 1 pp. 54–56) from Controlled Mathematical Russian (`.och`) into Lean 4.35.0 + Mathlib modules (`lean/Ochevidnost/KolmogorovFominCh1S1.lean` and `KolmogorovFominCh2S1.lean`) with `set_option autoImplicit false` and zero `sorry`.

That foothold is real, and several load-bearing pieces are genuinely sound (the exact 36-cell `u64` Russian agreement relation in `src/morph.rs`, dynamic paradigm synthesis when new notions are defined, `FM2` participial-attachment ambiguity rejection, compositional extraction of set comprehensions from Russian participial clauses, and kernel-checked `KolmogorovMetricOn X ≃ MetricSpace X` + `EuclideanSpace` / `PiLp 1` / sup-metric bridges).

Everything below is **still horseshit**—places where the v0.1 compiler cheats, overfits to Kolmogorov–Fomin's sentence frames, or falls short of Glushkov's *Алгоритм очевидности* and SAD's architecture. Naming a limitation does not excuse it; each item states the exact file/line seam, what breaks if you push on it, and what replaces it.

---

## 1. Compiler Ventriloquism on `ℝ^n`, `ℝ_1^n`, and `ℝ_∞^n` (`src/elaborate.rs:692–875`)

- **What happens now:** In `texts/kolmogorov_fomin_ch2_s1.och` lines 22–26, Examples 3–5 (`ℝ^n`, `ℝ_1^n`, `ℝ_∞^n`) are stated as one-sentence metric-space claims without a `Доказательство.` block. When `Statement::FormsStructure` sees `rhs = MathExpr::Sqrt(...)`, `src/elaborate.rs` emits a canned 40-line Lean proof of Lagrange's double-sum identity (p. 55 footnote 1), Cauchy–Bunyakovsky, and Minkowski's inequality—plus bespoke coordinate-space equivalence theorems—directly from Rust string templates.
- **Why it is horseshit:** The `.lean` theorems are 100% kernel-checked, **but the Russian text didn't prove them and `ochevidno` didn't discover them**. If you hand `FormsStructure` a *new* $L^p$ metric ($p = 4$) or an ultrametric without a `Доказательство.` block, `elaborate.rs` falls into the scalar `ℝ¹` branch and fails in Lean.
- **How to kill it:**
  1. Write Kolmogorov–Fomin's actual pp. 55–56 Russian proof (*«Полагая $a_k = y_k - x_k, b_k = z_k - y_k$, получаем... в силу неравенства Коши–Буняковского...»*) inside `texts/kolmogorov_fomin_ch2_s1.och` and compile each step (`Полагая`, `в силу`, nested footnote lemma) generically.
  2. Emit the `FormsStructure` obligation uniformly as four `by ochevidno` (or user `Доказательство.`) fields for *any* carrier and distance expression, moving coordinate-space bridges into explicit `.och` `Предложение` statements rather than sneaking them in behind `FormsStructure`.

## 2. Greedy Lookahead Recursive Descent Instead of Chart / SPPF Parsing (`src/parser.rs`)

- **What happens now:** `src/parser.rs` is a single-pass deterministic recursive-descent parser using fixed-horizon lookaheads (`looks_like_pretype_convention` scanning 18 tokens, `next_starts_adnominal_genitive` guessing boundary attachment from singular/nominative cell absence, `parse_bundle_def` tailored specifically to `пара (X, ρ), состоящая из <carrier> и <op>`).
- **Why it is horseshit:** Russian mathematical prose freely scrambles constituent order (`OVS` vs `SVO`), chains coordinated prepositional phrases with elided verbs (*«входит в $C$ и, кроме того, по крайней мере в одно из множеств $A$ или $B$»* on p. 18), and nests relative clauses (`из которых состоит $A$`, `площади всех четырёх граней которого равны`). Greedy single-path parsing forces `.och` authors to trim subordinate clauses to fit the parser's happy path. Compare SAD (`Alice/Parser/Base.hs`), which uses a CPS chart/combinator parser with dynamic pattern tables.
- **How to kill it:** Replace `src/parser.rs` with an ambiguity-preserving **Earley / Shared Packed Parse Forest (SPPF) chart parser** whose grammar rules grow dynamically as `DynamicEnv` registers new noun/adjective/verb valency frames, passing surviving candidate parses to Lean's typechecker to prune type-ill-formed attachments.

## 3. Blind One-Way String Codegen with No Live Lean `MetaM` / `TermElabM` Loop (`src/elaborate.rs`)

- **What happens now:** `ochevidnost` translates `.och` to `.lean` text in one blind pass without talking to Lean. It guesses variable sorts from `pretyped_vars` (`infer_binders_for_formula` defaults unknown variables outside set-universe mode to `ℝ`!) and hardcodes a handful of Russian concept keys (`"метрический пространство"`, `"подмножество"`, `"собственный"`, `"пустой"`).
- **Why it is horseshit:** Mathematical Russian overloads words and notations heavily by semantic type:
  - *простой*: `Nat.Prime p` on `число`, `IsSimpleGroup G` on `группа`;
  - *порядок*: `Nat.card G` on a group, `orderOf g` on a group element;
  - *неотрицательный* vs *непрерывный* on `функции`: pointwise `∀ x y, 0 ≤ ρ x y` on values vs global `Continuous f` on the map;
  - `$|u|$`: absolute value on `ℝ`, norm on `ℂ`, cardinality on sets/groups, element order in group theory.
  Maintaining a shadow mini-Mathlib typechecker in Rust strings will always lose to Lean's actual elaborator.
- **How to kill it:** Either embed the `.och` elaborator's type-resolution pass directly inside Lean 4 (`Lean.Elab.Command` / `TermElabM`, using `elabTerm` + `synthInstance` to resolve coercions, typeclasses, and overloads against live Mathlib) or drive a persistent Lean worker via **`Pantograph`** / `lean --server` JSON-RPC during elaboration.

## 4. ~280-Word Hand-Seeded Vocabulary and Wildcard OOV Noun Fallback (`src/morph.rs:885–900`)

- **What happens now:** `MorphAnalyzer` seeds ~280 mathematical lemmas by hand, folds `ё → е` destructively inside stored lemmas (`все` vs `всё`), lacks Zaliznyak accent/stress classes, and at the bottom of `fallback_analyze` (`src/morph.rs:895`) assigns any unrecognized surface word to **`Pos::Noun` with `Agr::ALL` (`all 36 cells set`)**.
- **Why it is horseshit:** `Agr::ALL` on unknown tokens is an agreement-destroying wildcard: a typo or unseeded verb/adverb silently masquerades as a noun agreeing with every gender, number, and case, defeating the exact 36-cell bitmask we just built!
- **How to kill it:** Pull in **`rsmorphy`** (pure-Rust OpenCorpora/Zaliznyak DAWG analyzer covering ~400k Russian lemmas and ~5M forms in ~15 MB, preserving `ё` and animacy/aspect/transitivity), keep our dynamic synthesizer strictly for *newly defined* mathematical terms introduced by `Определение.` / `Назовем ...`, and **fail closed** (with a clear morphological diagnostic) on unknown words.

## 5. Controlled-Math Dialect Leaks Inside `$...$` (`src/lexer.rs` & `texts/*.och`)

- **What happens now:**
  1. In `texts/kolmogorov_fomin_ch1_s1.och` lines 28 and 31, the distributivity proof writes `$x \in C \land (x \in A \lor x \in B)$` using symbolic `\land` / `\lor` inside `$...$` rather than Kolmogorov–Fomin's published Russian prose (*«элемент $x$ входит в $C$ и, кроме того, по крайней мере в одно из множеств $A$ или $B$»*).
  2. In `texts/kolmogorov_fomin_ch2_s1.och` line 18, piecewise definitions use custom `\cases{ 0, если x = y ; 1, если x \neq y }` instead of standard LaTeX `\begin{cases} ... \end{cases}`, and products require explicit `*` (`a_k * b_k`) instead of standard juxtaposition (`a_k b_k`).
- **Why it is horseshit:** If the author has to rewrite Russian conjunctions into `\land`/`\lor` and insert `*` between juxtaposed factors, the input is closer to ForTheL-with-Cyrillic-keywords than published Soviet mathematics.
- **How to kill it:** Pull in **`pulldown-latex`** (or a full AMS-LaTeX math parser) with scope-aware implicit multiplication over single-letter/subscripted variables, and parse Russian clause-level coordination + elided-verb PP distribution (`входит в $C$ и по крайней мере в одно из $A$ или $B$`) in prose.

## 6. Toy `f64` Grid & 3-Bit Truth-Table Counterexample Engine (`src/refute.rs`)

- **What happens now:** `src/refute.rs` evaluates scalar `ℝ` metric candidates on `{-2.0, -1.0, 0.0, 1.0, 2.0}` in `f64` with `eps = 1e-9`, and 4-variable set identities over subsets of `{0, 1, 2}`.
- **Why it is horseshit:** IEEE-754 floating-point `1e-9` tolerances have no business inside a formal refuter (catastrophic cancellation can manufacture false counterexamples or miss real ones at rational points like `1/3`), and the refuter is completely blind to `ℝ^n` vectors, functions, rings, and finite groups ($S_3, D_8, Q_8, A_4$).
- **How to kill it:**
  1. Replace `f64` evaluation with exact arbitrary-precision rationals (`num-rational` / Lean `ℚ`) + SMT/interval solving (**`z3`** / **`cvc5`** / **`dReal`**).
  2. Wire Lean's **`Plausible`** (already present in Mathlib's `.lake/packages/plausible`) + a compact **SmallGroups** catalog (all groups of order $\le 64$) so false group-theoretic steps are refuted with concrete group witnesses.

## 7. `ochevidno` Is a Flat 19-Branch Macro, Not SAD's Unfolding + Thesis Engine (`lean/Ochevidnost/Tactic.lean`)

- **What happens now:** `macro "ochevidno"` tries 19 fixed tactic branches (`rfl`, `assumption`, `positivity`, `norm_num`, `linarith`, `ring_nf`, `split_ifs <;> simp_all`, `simp [symmDiff_def] <;> tauto`, `aesop`, plus specific metric/arithmetic lemmas).
- **Why it is horseshit:** It has no controlled local definition unfolding (compare SAD's `Alice/Core/Unfold.hs`, which unfolds top-level symbols in the *goal* one layer without exploding background library hypotheses), no premise selection over the active `.och` document context, no automatic `Thesis` reduction (`Alice/Core/Thesis.hs`) as `Пусть` / `Достаточно показать` steps reshape the goal, and no heartbeat/step cost telemetry.
- **How to kill it:** Implement `ochevidno` in `Lean.Elab.Tactic.TacticM` with:
  1. Explicit local-context premise tracking + 1-step goal-head definition unfolding;
  2. **`Duper`** (verified superposition prover producing native Lean kernel terms—closing Isabelle/Naproche's untrusted `E Prover` gap!) + **`egg`** / `aesop` / `linarith` / `positivity`;
  3. Structured failure diagnostics reporting *which* sub-obligation failed, how many heartbeats each solver spent, and any counterexample found by `Plausible` / SmallGroups / SMT.
