# `HORSESHIT.md` — What Was Scaffolding, Ventriloquism, or Paraphrase in v0.1 (and How Wave 2 Kills It)

`ochevidnost` v0.1 compiled two `.och` files modeled on Kolmogorov and Fomin (*Элементы теории функций и функционального анализа*, Ch. I § 1 pp. 17–19 and Ch. II § 1 pp. 54–56) into kernel-checked Lean + Mathlib modules (`lean/Ochevidnost/KolmogorovFominCh1S1.lean` and `KolmogorovFominCh2S1.lean`) with `set_option autoImplicit false` and zero `sorry`.

Several pieces from Wave 1 are genuinely worth keeping (`docs/ancestors.md`, `docs/kolmogorov-fomin-page.md`, `sources/CHECKED.md`, the 36-cell bitmask intersection idea, the derivation of nonnegativity from axioms 1)–3), `KolmogorovMetricOn X ≃ MetricSpace X`, the `[NeZero n]` guard on Chebyshev $\mathbb{R}_\infty^n$, and the two-sided proper-subset catch `A ⊆ X ∧ A ≠ X ∧ A ≠ ∅`).

Everything below is **horseshit in the v0.1 prototype** — audited both internally and by the Wave 1 Claude review steer ([`reviews/2026-11-28-claude-wave1-steer.md`](reviews/2026-11-28-claude-wave1-steer.md)). Naming a limitation does not excuse it; each item gives exact file/line seams and the Wave 2 replacement.

---

## 1. Silent Paraphrasing of Primary Russian Texts (`texts/kolmogorov_fomin_ch{1,2}_s1.och` — Fixity 1)

- **What v0.1 did:** While `docs/kolmogorov-fomin-page.md` transcribed p. 54 verbatim, `texts/kolmogorov_fomin_ch1_s1.och` and `ch2_s1.och` silently rewrote hard Russian clauses to fit `src/parser.rs`:
  - `ch1_s1.och:5` dropped *«а их элементы — малыми $a, b, \dots$»* from the pre-typing convention;
  - `ch1_s1.och:9` replaced *«Если все элементы, из которых состоит $A$, входят и в $B$ (причем случай $A = B$ не исключается)»* with a formula `Если $x \in A \implies x \in B$`;
  - `ch1_s1.och:28,31` replaced *«входит в $C$ и, кроме того, по крайней мере в одно из множеств $A$ или $B$»* with `$x \in C \land (x \in A \lor x \in B)$`;
  - `ch2_s1.och:22–26` shortened *«Множество упорядоченных групп из $n$ действительных чисел $x = (x_1, \dots, x_n)$»* to *«Множество упорядоченных групп»*, severing the Russian-to-carrier-type link (`Fin n → ℝ`) and omits Kolmogorov–Fomin's actual Russian proof on pp. 55–56.
- **Replacement:** Verbatim primary texts now live in [`texts/verbatim/`](texts/verbatim/) alongside [`texts/DEVIATIONS.md`](texts/DEVIATIONS.md), and the exact v0.1 compiler failures on verbatim input are recorded in [`docs/verbatim-failures-v0.1.md`](docs/verbatim-failures-v0.1.md). Any deviation from printed Russian prose must be listed in a sidecar file rather than silently edited.

## 2. Compiler String Templates in Both Ch. II and Ch. I (`src/elaborate.rs` & `src/lexer.rs` — Fixity 2)

- **What v0.1 did:**
  - **Ch. II (`src/elaborate.rs:746–847`):** Whenever `FormsStructure` saw *any* `rhs = MathExpr::Sqrt(_)`, it emitted a fixed 40-line Euclidean space block containing the Lagrange double-sum identity and Cauchy–Bunyakovsky proof authored by **`GPT-6.2 Astra`** in [`reviews/2026-11-27-astra-wave1-review.md`](reviews/2026-11-27-astra-wave1-review.md) (§7), plus the docstring `"Пример 3"`. Worse: handing it a true scalar square-root metric such as $\rho(x, y) = \sqrt{|x - y|}$ on $\mathbb{R}$ hits the same `Sqrt` branch, emits the `Fin n → ℝ` Euclidean proof, and fails in Lean under Example 3's name!
  - **Ch. I (`src/elaborate.rs:470–484, 594–616` & `src/lexer.rs:728`):** `elaborate.rs` matched the words `"подмножество"`, `"собственный"`, and `"пустой"` and printed fixed Lean strings with hardcoded binder names `A`, `B`, `X` and hand-written `rw` proofs. Meanwhile `src/lexer.rs:728` mapped `⊂` globally to non-strict `RelOp::Subset` for all documents forever instead of learning Kolmogorov–Fomin's per-document notation convention from *«и пишем $A \subset B$»* (p. 17).
- **Replacement:** Purge canned proof/definition templates; put Kolmogorov–Fomin's actual pp. 55–56 Russian proof (`Полагая`, Footnote 1, `в силу известного неравенства Коши–Буняковского`) into the `.och` text; bind `⊂` per-document from explicit notation sentences.

## 3. Decorative Russian Definitions (`lean/Ochevidnost/KolmogorovFominCh1S1.lean` — Fixity 3)

- **What v0.1 did:** `Ch1S1.lean` compiled Russian definitions `«ОбъединениеМножеств»`, `«ПересечениеМножеств»`, and `«РазностьМножеств»` plus `@[simp]` bridge lemmas to Mathlib's `∪`, `∩`, `\`, and then elaborated every subsequent theorem (`ЗаконыАлгебрыМножеств`, `Дистрибутивность`, `СиммРазность`) directly with Mathlib's `∪`, `∩`, `\`, `symmDiff`. Deleting every Russian-derived definition from `Ch1S1.lean` left all downstream theorems compiling unchanged!
- **Replacement:** Document-introduced symbols (`⊂`, `∪`, `∩`, `\`, `△`) must elaborate to the notions defined in that document; equivalence with Mathlib's operators is a separate bridge theorem; and `obend`'s **`#tooth`** mutation check verifies that mutating each Russian-derived definition causes downstream theorems' stored proofs to be rejected by the Lean kernel.

## 4. Non-Load-Bearing Proof Steps & Engine Lemma Injection (`lean/Ochevidnost/Tactic.lean` — Fixities 4 & 6)

- **What v0.1 did:**
  - In `Ch1S1.lean`, bare `ochevidno` already closed `Дистрибутивность_2` in one step without the Russian proof, so the compiled `have` steps in `Дистрибутивность_1` carried no necessity witness; conversely, in `Ch2S1.lean`, where `ochevidno` could not close $\mathbb{R}^n$, v0.1 bypassed `ochevidno` with templates and named helpers (`ochevidno_euclidean_triangle`, `ochevidno_linf_triangle`).
  - Commit `f40ff14` also injected `ochevidno_fermat_two` and `ochevidno_cube_sum_sub_sum_cubes_dvd_three` (conclusions of Arnold MCCME problems 27 and 36) directly into `Tactic.lean` (now purged!).
- **Replacement:** Enforce the **Anti-Injection Law** (*no lemma whose statement is a step or conclusion of any compiled text may be reachable from `ochevidno`*), build `ochevidno` as a layered `TacticM` engine (goal-head 1-step unfolding a la SAD's `Unfold.hs`, thesis reduction a la `Thesis.hs`, arithmetic/positivity/first-order closure), and publish the **Glushkov Frontier** across verbatim Ch. II § 1.

## 5. Blind Rust Middle Layer Instead of Native `Lean.Elab` (`src/` — Fixity 5)

- **What v0.1 did:** Built a 7,600-line Rust string-codegen pipeline that cannot query Mathlib types (`infer_binders_for_formula` guesses `ℝ` for unknown variables outside set-universe mode!).
- **Replacement:** Rebuild `ochevidnost` inside Lean 4 (`Lean.Elab.Command`, custom syntax categories, `TermElabM` type-directed polysemy resolution for `простой`, `порядок`, `|u|`, and `TacticM` for `ochevidno`).

## 6. Hand-Seeded ~280-Word Stem Table & `Agr::ALL` Wildcard (`src/morph.rs:886` — Fixity 6)

- **What v0.1 did:** Seeded ~280 words by hand, folded `ё → е`, omitted animacy (conflating inanimate `рассмотрим все элементы` with animate accusative-genitive), and fell back to `Agr::ALL` on unknown words (`src/morph.rs:886, 1240, 1890`).
- **Replacement:** Back Russian morphology with Drussky's mathematical Russian resources (`math.json`, `paradigms.json`, `morphology.json`) / OpenCorpora paradigms including **animacy** (`72` cells: `6 cases × 2 numbers × 3 genders × 2 animacy`), dynamic synthesis strictly for newly defined terms, and closed failure on unknown words.

## 7. Pre-Elaboration `f64` Toy Refuter (`src/refute.rs`)

- **What v0.1 did:** Evaluated scalar `ℝ` candidates in `f64` (`eps = 1e-9`) in Rust before Lean elaboration.
- **Replacement:** Exact `ℚ` / finite-domain (`Fin n`, `n = 0` empty-index boundary, small finite groups) refutation inside Lean alongside `ochevidno` failure diagnostics.
