# ochevidnost (`Язык очевидности`)

Controlled mathematical Russian that elaborates inside Lean 4.36.0 + Mathlib: **Glushkov's Evidence Algorithm (*Алгоритм очевидности*, 1970), built with a real kernel underneath and measured by its frontier on real Soviet and Russian mathematics.**

Glushkov's programme in *Кибернетика* (1970, № 2) has three parts: a natural mathematical language close to published Russian textbooks, an explicit information environment of named background theorems, and an evidence engine (*очевидно*) that grows until the proofs it accepts are as short as the ones in textbooks, then monographs, then papers — while exhibiting concrete refuting examples (*«вместе с построением опровергающих примеров»*) when a step is false. The Soviet system did not survive 1991, and its surviving heirs (ForTheL/SAD and Isabelle/Naproche) moved to controlled English and untyped first-order ATPs with no kernel proof objects. `ochevidnost` brings the programme back to Russian prose inside **Lean 4.36.0** and **Mathlib v4.36.0**.

---

## What is built (Lean 4.36.0, Mathlib v4.36.0, `autoImplicit = false` in the lakefile, no `sorry`)

Every Lean file below is checked by one `lake build`. What that build guards is stated with each item; open problems are in [`OPEN.md`](OPEN.md).

1. **The frontier of an evidence engine on Kolmogorov–Fomin Ch. II § 1.**
   - Pages 54–58 ([text](texts/kolmogorov_fomin_ch2_s1_verbatim.och), [Lean](lean/Ochevidnost/KolmogorovFominCh2S1Frontier.lean), [annotated report](docs/glushkov-frontier-kf-ch2s1.md)): 99 probes. The wave-two engine ([`Engine.lean`](lean/Ochevidnost/Engine.lean), frozen) closes 41. Several of its rules were written with pp. 55–56 in view, so this number is not evidence of generality. It refuses formula (3) where the book says «сразу следует из известного неравенства Коши–Буняковского» and accepts the links of the chain printed on p. 56.
   - Pages 59–61, transcribed after the engine was frozen ([text](texts/kolmogorov_fomin_ch2_s1_pp59_61_verbatim.och), [Lean](lean/Ochevidnost/KolmogorovFominCh2S1Heldout.lean), [report](docs/frontier-heldout.md)): 47 probes. The frozen engine accepts **1 unaided, 3 with the book's own preceding steps, and refuses 43**, among them all four axioms of a subspace.
   - A second engine ([`Engine2.lean`](lean/Ochevidnost/Engine2.lean): layer-by-layer unfolding, instantiation by matching, premise selection over the statements of the text, no page-shaped rules) closes 36 of 99 on pp. 54–58 and 8 of 47 on pp. 59–61. It was written after the pp. 59–61 refusals were read, so that is not a held-out number for it.
   - All 146 probes pin both engines' masks; a changed cell fails the build. The Russian-to-Lean alignment of Ch. II is editorial (by hand). The nonemptiness guards (`[NeZero n]`, `a ≤ b`, `a < b`) are editorial too: the engine did not find them.
   - The display after the division on p. 60 of the 2009 edition lacks the exponent 1/p and is false as printed (`printed_division_false`).
   - [`Refute.lean`](lean/Ochevidnost/Refute.lean) turns a rational counterexample into a kernel proof of a negation over ℝ, given a hand-proved agreement lemma and a hand-chosen grid per candidate. The engine does not call it.

2. **Russian elaborated inside Lean: Kolmogorov–Fomin Ch. I § 1 (pp. 17–20).** [`Syntax.lean`](lean/Ochevidnost/Syntax.lean), [`Elab.lean`](lean/Ochevidnost/Elab.lean), [`Claims.lean`](lean/Ochevidnost/Claims.lean), [`Formula.lean`](lean/Ochevidnost/Formula.lean), [`Document.lean`](lean/Ochevidnost/Document.lean), morphology from Drussky data.
   - The grammar covers the sentences of these pages, several of them by literal phrase frames. The lexicon whitelists the words printed on these pages. The `.och` file contains Lean scaffolding (`theorem`, `local notation`); `включить_текст` now accepts only a whitelisted set of commands.
   - `#tooth T by mutation D := v refuted by …` credits a mutation only if the stored proof breaks **and** the kernel checks a proof that the mutated statement is false. All 14 teeth in the tree carry such a refutation.
   - The fidelity gate requires, for each Russian definition, a Russian-stated theorem that mentions it and is not closed by unfolding. Nine of ten have one; `СобственноеПодмножество` has none and is a named exemption.
   - An undeclared book `⊂` is an error.

3. **Kourovka questions, Arnold, Kushner.**
   - [`KourovkaElab.lean`](lean/Ochevidnost/KourovkaElab.lean) elaborates all nine entries of [`texts/kourovka_sharp_ru.och`](texts/kourovka_sharp_ru.och) from the Russian: 5.39 and its corollary, 8.52, 11.115, 16.30, 16.63, 16.78, 17.39, 17.124. The elaborated 17.39 equals the hand-written statement. The elaborated 17.124 keeps «конечно представимых», which the hand-written statement had dropped; the two are proved equivalent. Verbs and question openers are still literal keywords.
   - Russian and English (Devin, blind) statements are proved equivalent for 5.39, 8.52, 16.30, 16.63, 16.78; 11.115 differs, and inserting «нормальной» reconciles it ([report](docs/kourovka-interlingua.md)). The Russian hand-written statements and the Russian elaborator have the same author.
   - [`ArnoldRu.lean`](lean/Ochevidnost/ArnoldRu.lean): 1958-2 (equifacial tetrahedron) is proved; 1959-1 is stated, not proved.
   - [`Spike/NativeElabSpike.lean`](lean/Ochevidnost/Spike/NativeElabSpike.lean): one theorem of Kushner, with `#assert_axioms … = [propext, Quot.sound]` compared exactly. No verbatim Kushner text is in the repository.
   - The umbrella audit permits only `propext`, `Classical.choice`, `Quot.sound` in any declaration of the package, private ones included.

The wave-one Rust front end was deleted (last present at commit `1fc8d71`); the Lean front end supersedes it.

Reviews this state answers: [`reviews/2026-11-28-claude-opus-5-5-wave2-final-audit.md`](reviews/2026-11-28-claude-opus-5-5-wave2-final-audit.md).

---

## Quickstart

```sh
# Build all Lean 4.36.0 + Mathlib v4.36.0 targets (on a machine with a warm Mathlib cache):
cd lean && lake build

# Re-pin frontier masks after an engine change: collect changes as warnings instead of errors.
FRONTIER_DISCOVER=1 lake build MetricFrontier HeldoutPages
```

---

## Where Things Are

- [`START.md`](START.md) & [`TERMINAL.md`](TERMINAL.md): founding problem statement and working rules.
- [`HORSESHIT.md`](HORSESHIT.md): what was wrong in earlier waves and what is still bounded; [`OPEN.md`](OPEN.md): the open hard things.
- [`docs/glushkov-frontier-kf-ch2s1.md`](docs/glushkov-frontier-kf-ch2s1.md): the annotated 5-page Glushkov Frontier on Kolmogorov–Fomin Ch. II § 1.
- [`docs/kourovka-interlingua.md`](docs/kourovka-interlingua.md): blinded Russian ↔ English Kourovka `♯` interlingua report and $F_2 \twoheadrightarrow A_5$ domain-divergence analysis.
- [`docs/arnold-kourovka-primary-survey.md`](docs/arnold-kourovka-primary-survey.md): complete primary-source survey of all 39 Kourovka `♯` problems (`1401.0300v50` / `1401.0296v1`), Arnold's 1956–1959 problems, and the Russian lexical/syntactic inventory.
- [`docs/ancestors.md`](docs/ancestors.md), [`docs/kolmogorov-fomin-page.md`](docs/kolmogorov-fomin-page.md), [`docs/grammar.md`](docs/grammar.md), [`docs/verbatim-failures-v0.1.md`](docs/verbatim-failures-v0.1.md).
- [`texts/`](texts/) & [`texts/DEVIATIONS.md`](texts/DEVIATIONS.md): verbatim extracts (`texts/verbatim/`) and executable Russian mathematical texts with explicit deviation ledgers.
- [`reviews/`](reviews/): cross-family critiques and design reports (`GPT-6.2 Astra`, `Claude`, `Kimi`, `Devin`).
- [`sources/CHECKED.md`](sources/CHECKED.md): primary-source verification ledger for every item in [`sources/`](sources/).

---

## Sister Repositories & Concrete Welds

`ochevidnost` is part of the open formal-assurance workshop mapped in **[`whatember`](https://github.com/emberian/whatember)** ([live site](https://emberian.github.io/whatember/)).

- **[`obend`](https://github.com/emberian/obend)** (*Objective Bend*): [`lean/Ochevidnost/Tooth.lean`](lean/Ochevidnost/Tooth.lean) ports `obend`'s kernel-level `#tooth` proof-closure mutation checker (`lean/Obend/Tactic/Tooth.lean`) directly into `ochevidnost`, enforcing across `KolmogorovFominCh1S1Verbatim.lean` and `KourovkaEndToEnd.lean` that Russian-derived definitions and geometric hypotheses break downstream stored proofs when mutated.
- **[`minidregg`](https://github.com/emberian/minidregg)** & **[`dregg`](https://github.com/emberian/dregg)** (*breadstuffs*): sibling systems exploring constructive kernel refusal diagnostics and witness-settled formal conjectures; no code interface connects them to `ochevidnost` yet.

---

## Attribution

Built collaboratively across model families: **`GPT-6.2 Astra`** authored the Lean 4.36.0 native elaborator, Drussky morphology indexer, `#tooth`/`Fidelity` port, 4-rung `Engine.lean` + `Refute.lean` + Glushkov Frontier companion, `KourovkaRu`/`KourovkaElab`/`KourovkaInterlingua`, `ArnoldRu` (including the proof of Arnold `1958-2`), and the Kushner constructive spike; **`Devin`** authored the blinded English `KourovkaEn.lean` formalizations; **`Kimi`** contributed the Russian morphology and group-theoretic convention audits; **`Claude`** authored the Wave 1 architectural review steer; and **`Gemini 4 Carbon (High)`** conducted primary-source audits, baseline prototypes, cross-family orchestration, and `KourovkaEndToEnd.lean` integration.
