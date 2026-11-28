# ochevidnost (`Язык очевидности`)

Controlled mathematical Russian that elaborates to Lean 4 + Mathlib: Glushkov's Evidence Algorithm (*Алгоритм очевидности*, 1970), built with a real kernel underneath.

Glushkov's programme in *Кибернетика* (1970, № 2): mathematical texts written close to how they are published, a machine that confirms each step is evident (*очевидно*) or exhibits a concrete refuting example (*«вместе с построением опровергающих примеров»*), and an evidence engine that grows until the proofs it accepts are as short as the ones in textbooks, then monographs, then papers. The Russian-language system did not survive 1991, and its surviving heirs (ForTheL/SAD and Isabelle/Naproche) moved to controlled English and untyped first-order ATPs with no kernel proof objects. `ochevidnost` brings the programme back to Russian prose, with **Lean 4** as the kernel and **Mathlib** as the library—fed Soviet and Russian mathematics: Kolmogorov and Fomin, Arnold's problems, the Kourovka notebook, Kushner's constructive analysis.

---

## Current Status (v0.1 Foothold — Kernel-Verified)

- **Primary-source audit complete:** Every outside claim in `sources/` has been checked against primary publications, archived source tarballs, and live repositories; see [`sources/CHECKED.md`](sources/CHECKED.md) and [`docs/ancestors.md`](docs/ancestors.md) (covering SAD `2.3-25`, Paskevich 2007, Lyaletski–Verchinine 2010, Naproche 2009–2021, Medvedev's logic settled negatively in Sept 2026 via `arXiv:2609.11576` & `arXiv:2609.13359`, Kourovka `arXiv:1401.0300v50` + Russian 18th ed. `arXiv:1401.0296v1`, and Arnold's *Задачи Арнольда*).
- **Controlled Russian compiler (`src/`):**
  - Exact **36-cell (`6 cases × 2 numbers × 3 genders` in `u64`)** Russian agreement engine (`src/morph.rs`) with dynamic 3-declension noun and adjectival/participial paradigm synthesis as new mathematical notions are defined mid-text, paucal/cardinal numeral government, reflexive `-ся` participles, and explicit **`FM2` participial-attachment ambiguity rejection** (`src/parser.rs`).
  - Inline `$...$` mathematical formula/expression parser (`src/lexer.rs`), finite counterexample refuter (`src/refute.rs`) catching false metric candidates (such as $\rho(x,y) = (x-y)^2$) and false set identities with Russian refutation witnesses, and Lean 4 elaborator (`src/elaborate.rs`).
- **Kernel-verified Lean 4.35.0 + Mathlib formalizations (`lean/`, `set_option autoImplicit false`, zero `sorry`):**
  - [`texts/kolmogorov_fomin_ch2_s1.och`](texts/kolmogorov_fomin_ch2_s1.och) $\to$ [`lean/Ochevidnost/KolmogorovFominCh2S1.lean`](lean/Ochevidnost/KolmogorovFominCh2S1.lean): Kolmogorov–Fomin Ch. II § 1 (pp. 54–56) — bundled metric spaces (`KolmogorovMetricSpace`), derivation of nonnegativity from axioms 1)–3), carrier `CoeSort` coercion, two-way equivalence **`KolmogorovMetricOn X ≃ MetricSpace X`**, discrete space (`пространство_изолированных_точек`), $\mathbb{R}^1$, $\mathbb{R}^n$ (with p. 55 Footnote 1 Lagrange double-sum identity, Cauchy–Bunyakovsky, Minkowski, and `EuclideanSpace ℝ (Fin n)` distance agreement), $\mathbb{R}_1^n$ (`PiLp 1` agreement), and $\mathbb{R}_\infty^n$ (with `[NeZero n]` ontological guard and sup-metric agreement).
  - [`texts/kolmogorov_fomin_ch1_s1.och`](texts/kolmogorov_fomin_ch1_s1.och) $\to$ [`lean/Ochevidnost/KolmogorovFominCh1S1.lean`](lean/Ochevidnost/KolmogorovFominCh1S1.lean): Kolmogorov–Fomin Ch. I § 1 (pp. 17–19) — subsets, empty set, Kolmogorov–Fomin two-sided proper subsets (`A ⊂ X ∧ A ≠ ∅`), binary and indexed-family union/intersection compiled compositionally from Russian participial clauses, bidirectional elementwise distributivity proof, set difference, and symmetric difference.
  - [`lean/Ochevidnost/Tactic.lean`](lean/Ochevidnost/Tactic.lean): the `ochevidno` (`очевидно`) evidence macro and metric/arithmetic lemmas.
- **Honest audit of v0.1 shortcuts:** Read **[`HORSESHIT.md`](HORSESHIT.md)** before trusting any generality claim beyond the verified modules above. It documents every place where v0.1 still leans on greedy lookaheads, compiler templates, a ~280-word stem table, or a flat tactic macro, and names the exact replacements.

---

## Quickstart

```sh
# Run the Rust morphology, parser, refuter, and elaborator unit tests:
cargo test --lib

# Inspect Russian morphological bitmasks for any inflected mathematical phrase:
cargo run -- morph Метрическим пространством определенной функции следующим трем аксиомам

# Elaborate Controlled Mathematical Russian (.och) into Lean 4:
cargo run -- elaborate texts/kolmogorov_fomin_ch2_s1.och -o lean/Ochevidnost/KolmogorovFominCh2S1.lean
cargo run -- elaborate texts/kolmogorov_fomin_ch1_s1.och -o lean/Ochevidnost/KolmogorovFominCh1S1.lean
```

*(Note: `lean/` pins `leanprover/lean4:v4.35.0` and Mathlib `56a00585`; run `lake build` on a machine with a warm Mathlib `.olean` cache rather than a disk-constrained laptop.)*

---

## Where Things Are

- [`START.md`](START.md) & [`TERMINAL.md`](TERMINAL.md): the founding problem statement and working rules.
- [`HORSESHIT.md`](HORSESHIT.md): candid inventory of every v0.1 stub, template seam, and architectural debt.
- [`docs/ancestors.md`](docs/ancestors.md): primary-source study of Glushkov's Evidence Algorithm, ForTheL/SAD `2.3-25`, and Naproche.
- [`docs/kolmogorov-fomin-page.md`](docs/kolmogorov-fomin-page.md): clause-by-clause and case-binding analysis of Kolmogorov–Fomin Ch. II p. 54, obviousness classes, data structures, costs, and failure modes (`FM1`–`FM6`).
- [`docs/grammar.md`](docs/grammar.md): formal EBNF and elaboration judgements for `.och`.
- [`sources/CHECKED.md`](sources/CHECKED.md): primary-source verification ledger for every item in [`sources/`](sources/) (originating from [nextember](https://github.com/emberian/nextember)).

---

## Sister Repositories & Architectural Welds

`ochevidnost` is part of the broader open formal-assurance workshop mapped in **[`whatember`](https://github.com/emberian/whatember)** ([live site](https://emberian.github.io/whatember/)). Three sibling repositories connect directly to where `ochevidnost` goes next:

1. **[`obend`](https://github.com/emberian/obend)** & **[`obebuilder`](https://github.com/emberian/obebuilder)** (*Objective Bend*):
   - **Statement-fidelity & `#tooth` mutation gates:** In AI autoformalization of open problems (such as the 39 `♯`-marked Kourovka problems), the hardest failure mode is silent statement shrinking or vacuous hypotheses. `obend`'s kernel-level `#tooth` command (`lean/Obend/Tactic/Tooth.lean`, replaying proof closures under controlled definition mutations) and `obebuilder`'s anti-vacuity / fragment-restatement lints (`lean/judge-fragment-restates-check`) provide mechanical teeth to prove every Russian hypothesis in an elaborated `.lean` statement is jointly satisfiable and genuinely load-bearing.
   - **Patch-graph notebooks (`.obnb`) & certified judges (`Obend.Judge`):** `Obend.Doc` (`NEXT-MATHEMATICA.md`) models structured notebooks as commutative pushout graphs with SHA-256 footprint pins (`stale_pin_invalidates`). Mounting `.och` sections as a `ProjectionKind` cell tracks definition drift across Russian mathematical documents, while `Obend.Judge.registry` (`groebner@1`, `interval@1`, `taylor-model@1`, `sos-lyapunov-cbf@1`, `lrat@1`) supplies verified algebraic and real-analytic certificates to strengthen `ochevidno`.
2. **[`minidregg`](https://github.com/emberian/minidregg)** ([project site](https://emberian.github.io/minidregg/)) & **[`nanodregg`](https://github.com/emberian/nanodregg)**:
   - **Constructive refusal ↔ Glushkov's refuting examples:** In `minidregg`, every world transition is gated by a Lean admission function (`Kernel/World.lean`) whose resource laws (`Pred/`) explain refusals by naming the violated clause and exhibiting a passing write (`can --any`). That is the exact operational dual of Glushkov's evidence-plus-refutation loop: controlled natural language that elaborates to `Pred` laws gets human-legible clauses *and* machine-checked counterexamples/witnesses.
   - **Confined verification grains (`Oracle7 / veri7vn`):** `minidregg`'s capability-isolated appliance architecture (`docs/oracle-appliance.md`) gives a clean host model for running a warm `ochevidnost` + Lean/Mathlib checker as a bounded, receipt-emitting verification service.
3. **[`dregg`](https://github.com/emberian/dregg)** (*breadstuffs* — Dragon's Egg):
   - **Literate docuverse (`dregg-doc`) & witness-first adjudication (`Court`):** `dregg`'s patch-based literate docuverse and witness-first `Court` / bounty settlement organs turn open mathematical questions—such as `.och` formalizations of Kourovka `♯` problems (`def «вопрос_Коуровка_...» : Prop`)—into two-sided witness contracts settled constructively by exhibiting a kernel-checked Lean proof of either `P` or `¬ P` under a pinned axiom floor (`{propext, Classical.choice, Quot.sound}`).

---

## Next Directions

1. **Kourovka `♯` Open Problems & Arnold's Problems (`texts/kourovka_sharp.och`, `texts/arnold_problems.och`):**
   Compile distortion-free `.och` statements of the self-contained group-theoretic `♯` problems in the 21st Kourovka Notebook (`16.63`, `11.115`, `8.52`, `5.39`, `16.78`, `19.56`, `21.40` — checked against both `arXiv:1401.0300v50` and the Russian 18th edition `arXiv:1401.0296v1`) and opening geometric/dynamical problems from V. I. Arnold's *Задачи Арнольда* (`1958-2`, `1959-1`, plus elementary proved theorems from *Задачи для детей от 5 до 15 лет*), paired with satisfiability witnesses and `#tooth` audits so no open problem is silently shrunk.
2. **SOTA Russian Morphology (`rsmorphy`) + Ambiguity-Preserving Earley SPPF Parser + Native `Lean.Elab` Backend:**
   Replace the hand-seeded vocabulary and wildcard OOV fallback with OpenCorpora/Zaliznyak finite-state morphology (`rsmorphy`) + dynamic paradigm synthesis for newly defined notions; replace greedy lookaheads with an Earley SPPF chart parser; and move type-directed disambiguation inside Lean 4's `TermElabM` (or a live `Pantograph` session) so Mathlib typeclasses and coercions disambiguate Russian polysemy natively.
3. **Real SAD-Style `ochevidno` (`Duper` + Controlled Unfolding + Thesis Tracking + SmallGroups/SMT Refuter):**
   Upgrade `ochevidno` from a flat tactic macro into a `TacticM` engine with 1-step goal-head unfolding (SAD's `Unfold.hs`), verified superposition proof reconstruction (`Duper`), automatic `Thesis` tracking across Russian proof steps, and exact rational/SMT (`z3`/`dReal`) + `Plausible`/SmallGroups counterexample search.
4. **Kushner's Constructive Analysis (*Лекции по конструктивному математическому анализу*, 1973) with Zero `Classical.choice`:**
   Formalize Markov–Shanin–Kushner Russian constructive analysis in `.och` under a strict `#assert_no_choice` gate (alongside the choice-elimination discipline in [`qsag`](https://github.com/emberian/qsag), [`svenvs`](https://github.com/emberian/svenvs), and `obend`'s `Obend/Repair/QuotAssembly.lean`), elaborating Russian *«осуществимо»* to constructive $\Sigma$-types and computable witnesses rather than classical `∃`.
