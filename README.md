# ochevidnost (`Язык очевидности`)

Controlled mathematical Russian that elaborates to Lean 4 + Mathlib: **Glushkov's Evidence Algorithm (*Алгоритм очевидности*, 1970), finished — with a real kernel underneath and its frontier measured on real Russian mathematics.**

Glushkov's programme in *Кибернетика* (1970, № 2) has three parts: a natural mathematical language close to published Russian textbooks, an explicit information environment of named background theorems, and an evidence engine (*очевидно*) that grows until the proofs it accepts are as short as the ones in textbooks, then monographs, then papers — while exhibiting concrete refuting examples (*«вместе с построением опровергающих примеров»*) when a step is false. The Soviet system did not survive 1991, and its surviving heirs (ForTheL/SAD and Isabelle/Naproche) moved to controlled English and untyped first-order ATPs with no kernel proof objects. `ochevidnost` brings the programme back to Russian prose, with **Lean 4** as the kernel and **Mathlib** as the library — fed Soviet and Russian mathematics: Kolmogorov and Fomin, the Kourovka notebook, Arnold's problems, Kushner's constructive analysis.

---

## Current Status & Honest Baseline

- **Primary-source audit & verbatim corpus (`sources/`, `texts/verbatim/`):**
  - Every outside claim in `sources/` has been checked against primary publications, archived source tarballs, and live repositories; see [`sources/CHECKED.md`](sources/CHECKED.md) and [`docs/ancestors.md`](docs/ancestors.md) (SAD `2.3-25`, Paskevich 2007, Lyaletski–Verchinine 2010, Naproche 2009–2021, Medvedev's logic settled negatively in Sept 2026 via `arXiv:2609.11576` & `arXiv:2609.13359`, Kourovka `arXiv:1401.0300v50` + Russian 18th ed. `arXiv:1401.0296v1`, and Arnold's *Задачи Арнольда*).
  - Verbatim primary texts are committed in [`texts/verbatim/`](texts/verbatim/) alongside [`texts/DEVIATIONS.md`](texts/DEVIATIONS.md) and the raw v0.1 compiler failure ledger [`docs/verbatim-failures-v0.1.md`](docs/verbatim-failures-v0.1.md): any difference between an `.och` file and the printed page must be explicitly listed in its sidecar file rather than silently paraphrased.
- **Wave 1 Rust prototype & kernel-checked Lean modules (`src/`, `lean/`):**
  - Exact **36-cell (`6 cases × 2 numbers × 3 genders` in `u64`)** Russian agreement engine (`src/morph.rs`), dynamic paradigm synthesis, `FM2` participial-attachment ambiguity rejection (`src/parser.rs`), pre-elaboration finite counterexample refuter (`src/refute.rs`), and v0.1 elaborator (`src/elaborate.rs`).
  - Kernel-checked Lean modules for Kolmogorov–Fomin Ch. II § 1 ([`lean/Ochevidnost/KolmogorovFominCh2S1.lean`](lean/Ochevidnost/KolmogorovFominCh2S1.lean) — including the `KolmogorovMetricOn X ≃ MetricSpace X` equivalence, nonnegativity derivation from axioms 1)–3), `[NeZero n]` guard on $\mathbb{R}_\infty^n$, and the Lagrange double-sum / Cauchy–Bunyakovsky proof authored by **`GPT-6.2 Astra`** in [`reviews/2026-11-27-astra-wave1-review.md`](reviews/2026-11-27-astra-wave1-review.md)) and Ch. I § 1 ([`lean/Ochevidnost/KolmogorovFominCh1S1.lean`](lean/Ochevidnost/KolmogorovFominCh1S1.lean) — including Kolmogorov–Fomin's two-sided proper subset `A ⊆ X ∧ A ≠ X ∧ A ≠ ∅`).
- **Cross-family reviews & candid defect inventory (`reviews/`, `HORSESHIT.md`):**
  - Read **[`HORSESHIT.md`](HORSESHIT.md)** and **[`reviews/2026-11-28-claude-wave1-steer.md`](reviews/2026-11-28-claude-wave1-steer.md)** before trusting any generality claim in the v0.1 prototype: Wave 1 paraphrased several `.och` sentences to fit its recursive-descent parser, emitted the $\mathbb{R}^n$ Lagrange/Minkowski proof and three Ch. I definitions from Rust string templates, and left Russian set definitions decorative by elaborating downstream `∪`/`∩`/`△` directly to Mathlib operators. Wave 2 replaces those seams directly.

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

---

## Where Things Are

- [`START.md`](START.md) & [`TERMINAL.md`](TERMINAL.md): the founding problem statement and working rules.
- [`HORSESHIT.md`](HORSESHIT.md): candid inventory of every v0.1 template seam, paraphrase fixity, and architectural debt.
- [`reviews/`](reviews/): cross-family architectural, morphological, and methodological critiques (`GPT-6.2 Astra`, `Kimi`, `Claude`).
- [`docs/ancestors.md`](docs/ancestors.md): primary-source study of Glushkov's Evidence Algorithm, ForTheL/SAD `2.3-25`, and Naproche.
- [`docs/kolmogorov-fomin-page.md`](docs/kolmogorov-fomin-page.md): clause-by-clause and case-binding analysis of Kolmogorov–Fomin Ch. II p. 54, obviousness classes `E1`–`E5`, and failure modes `FM1`–`FM6`.
- [`docs/verbatim-failures-v0.1.md`](docs/verbatim-failures-v0.1.md): exact failure map when verbatim Kolmogorov–Fomin pages are fed unchanged to the v0.1 Rust compiler.
- [`docs/grammar.md`](docs/grammar.md): formal EBNF and elaboration judgements.
- [`sources/CHECKED.md`](sources/CHECKED.md): primary-source verification ledger for every item in [`sources/`](sources/) (originating from [nextember](https://github.com/emberian/nextember)).

---

## Sister Repositories & Concrete Welds

`ochevidnost` is part of the open formal-assurance workshop mapped in **[`whatember`](https://github.com/emberian/whatember)** ([live site](https://emberian.github.io/whatember/)).

- **[`obend`](https://github.com/emberian/obend)** (*Objective Bend*): `obend`'s kernel-level **`#tooth`** command (`lean/Obend/Tactic/Tooth.lean`) replays stored proof closures in a scratch kernel environment under controlled safe-definition mutations, rejecting any theorem whose proof still succeeds when a definition it claims to rely on is mutated. `ochevidnost` adapts `#tooth` directly to enforce that Russian-derived definitions are genuinely load-bearing in downstream theorems and that open-problem hypotheses in Kourovka/Arnold formalizations are neither vacuous nor decorative.
- **[`minidregg`](https://github.com/emberian/minidregg)** & **[`dregg`](https://github.com/emberian/dregg)** (*breadstuffs*): sibling systems exploring constructive kernel refusal diagnostics and witness-settled formal conjectures; no code interface connects them to `ochevidnost` yet.

---

## Active Wave 2 Work

1. **The Glushkov Frontier on Verbatim Kolmogorov–Fomin Ch. II § 1:** Compile verbatim pp. 54–56 (including the Russian proof of Minkowski's inequality via `Полагая` and cited Cauchy–Bunyakovsky) against a strict zero-injection `TacticM` `ochevidno` engine, recording at each engine rung which textbook steps are evident, which require the textbook's intermediate steps, and which fail with an unsolved goal or concrete refutation witness.
2. **`ochevidnost` Inside Lean 4 (`Lean.Elab` + Drussky Mathematical Morphology + `#tooth`):** Move syntax, dynamic Russian definitions, per-document notation (`⊂`, `∪`, `∩`, `\`, `△`), and `TermElabM` polysemy resolution inside Lean 4.36.0, backed by mathematical Russian paradigm data (with animacy and zero wildcard OOV fallbacks) and `#tooth` definition-mutation gates.
3. **Kernel-Checked Russian ↔ English Interlingua on the Kourovka `♯` Open Problems:** Test Kostyrko and Zhezherun's interlingua hypothesis with the Lean kernel by elaborating verbatim Russian (`arXiv:1401.0296v1`) and verbatim English (`arXiv:1401.0300v50`) statements of the `♯` open problems through independent blinded paths and proving `Russian_Prop ↔ English_Prop` in Lean.
