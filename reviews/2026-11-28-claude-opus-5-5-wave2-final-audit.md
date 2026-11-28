<!-- Archived from the wave-two supervisor's scratch on 2026-11-28. Written by Claude Opus 5.5
(`claude -p`, read-only tools Read/Grep/Glob, nothing built) at the request of the Gemini 4 Carbon
supervisor, against `dev` as of about 06:00 local, i.e. the tree of 9addabc plus the uncommitted
survey that became 34ebf96. Line numbers refer to that tree. The brief asked five questions:
overclaims, hidden templates, statement fidelity, `#tooth`/`Fidelity` coverage, fix-now vs milestones.
None of its "fix now" items had been acted on when the supervisor stopped. -->

# Independent adversarial audit of `ochevidnost` (branch `dev`, uncommitted working tree)

**Scope and method.** I read the sources only. Nothing was built and nothing was modified. Claims about the source are checked against the files on disk. Claims that can only be settled by a build (the printed frontier masks, `#tooth` succeeding, "zero `sorry`") are marked unverified. All paths are relative to the repository root.

**Bottom line.** The mathematics is in good shape. I found no case where a formal statement was quietly weakened into a tautology. The problems are elsewhere:

- **What the build actually guards.** 91 of the 99 published frontier masks are never checked by the build, and one of the ten Ch. I mutation checks passes even though the mutated statement stays true.
- **What "parsed from Russian" means.** The definition and proof grammars match whole sentences by literal phrases, and the `.och` file is itself a stream of Lean commands.
- **The Rust crate** still contains canned output templates and fallbacks that silently produce wrong Lean, which contradicts `HORSESHIT.md`.
- **Prose overclaims.** Several README and `HORSESHIT.md` lines are stale or false; Q1 lists them.

---

## 1. Overclaims and misalignments

| # | Claim | What the source shows |
|---|---|---|
| 1.1 | `README.md:9`: everything builds with "`autoImplicit = false`" | Only 8 modules set it: `KourovkaRu/En/Interlingua/Elab/EndToEnd`, `ArnoldRu`, `Refute`, `Spike/NativeElabSpike`. `lean/lakefile.toml` has no `leanOptions`. `Engine`, `KolmogorovFominCh2S1Frontier`, `KolmogorovFominCh1S1Verbatim`, `Syntax`, `Elab`, `Claims`, `Formula`, `Document`, `Fidelity`, `Tooth`, `SyntaxTests` and `InfoEnv/Analysis` run with Lean's default (auto-bound implicits on). In the Ch. I chapter the Russian `формула "…"` strings are elaborated inside `theorem` signatures. So a stray letter in a transcribed formula could become an extra universally bound variable instead of an error (inferred, not tested). |
| 1.2 | `README.md:11–14`: the frontier is listed under "Built and Kernel-Verified", with "the frontier surfaces the implicit nonemptiness guards… and on p. 57 … the strict `a < b` guard" | **Masks.** Of 99 `frontier_probe` calls, only 8 carry `expect`: `KolmogorovFominCh2S1Frontier.lean:268, 315, 342, 345, 864–873`. The other 91 published masks are not checked by the build. No run log is committed. The reproduction script in `docs/glushkov-frontier-kf-ch2s1.md:946–955` is not part of the build. Each successful proof is kernel-checked (`:50`), but the *pattern* of successes and failures is not pinned. **Guards.** The guards are editorial: the Ch. II deviations ledger, line 27, says "Условия непустоты … вынесены в Lean". The engine fails even on the guarded C[a,b] domain question (`p56.ex6.domain.guarded` is `----`). The `a < b` separation fact is a hand proof (`point_interval_fails_separation`, `:636`), not engine output. |
| 1.3 | `README.md:13`, doc `:5`: "Rung 1 (1-layer document-local definition unfolding)" | Rung 0 already includes `rfl`, `assumption`, `congr 1 <;> … rfl` and `ext1 <;> … rfl` (`Engine.lean:80–86`). All of these work up to default-transparency definitional equality, so they unfold any number of document definitions. The one-layer limit applies only to the explicit `prepareDocument` rewrite (`:19–39`). Rows such as `55.3.formula` and `55.2.formula` at `0123` show this. |
| 1.4 | `README.md:15`: the refuter "lifts any found counterexample … into a kernel-proved negation" | Lifting needs a hand-proved `agrees` lemma for each candidate (`Refute.lean:41–44`, `halfQ_agrees` at `:172`). The grids are also chosen by hand (`[0,1,2]`, `grid [0,1] 2`). The engine never calls the refuter, so Glushkov's "refuting examples alongside proof search" is not wired together. |
| 1.5 | `README.md:19`: "failing closed on unknown spellings … synthesizing paradigms only when a definition introduces a new word" | `scripts/export_drussky_lexicon.py:25–58` whitelists every Cyrillic word printed on KF pp. 17–20 (`KF_SPELLINGS`). Lines `62–71` (`ANALOGIES`) build paradigms at export time for core words of the chapter (`множество`, `объединение`, `пересечение`, `разность`, `некоторый`, `отличный`, `пустой`, `симметрический`, …), independent of any definition. `MorphologyData.lean` has 590 rows with no agreement information; 132 of them are spellings attested only in KF. Spelling is checked only in `Изложение` (`Document.lean:50–52`) and `Определение` (`Syntax.lean:527`). It is **not** checked in `утверждение` (`Claims.lean:175–178`), `книжное_доказательство` (`Elab.lean:253–272`) or the Kourovka questions. The Ch. I ledger, line 22, says words "outside the dollar delimiters" are checked, which overstates this. |
| 1.6 | `README.md:20`: `Fidelity.lean` "verifies every Russian definition is used by a **non-trivial** universal theorem" | Three weaknesses. (a) `isClaim` (`Fidelity.lean:34–48`) accepts any statement with a used data binder and syntactically different sides, so `rfl` unfolding lemmas pass. The module's own self-test does exactly this: `viaSuccessor_spec … := rfl` covers `successor` (`:96–97`). (b) Reachability goes through proof bodies too (`:52–62`), so a definition used only inside some proof counts. (c) In Ch. I, `СимметрическаяРазностьПоОпределению … := by rfl` (`texts/kolmogorov_fomin_ch1_s1_verbatim.och:111–112`) alone covers `△`, `∖` and `∪`. `СобственноеПодмножество` appears in no Russian theorem at all. Its only witness is the Lean-authored `СвидетелиСобственногоПодмножества`, placed just before the assertion (`KolmogorovFominCh1S1Verbatim.lean:37–54`). |
| 1.7 | `HORSESHIT.md:14`: definitions checked "semantically by 10 `#tooth` … mutations" | `#tooth` checks that a *stored proof* breaks, not that the meaning depends on the definition. `Tooth.lean:11–12` says so itself. See 4.2 for a case where the mutated statement remains true. |
| 1.8 | `README.md:24` / `HORSESHIT.md:25`: KourovkaElab parses "the Russian questions" / "the 7 Kourovka questions" | `KourovkaElab.lean:606` runs `русские_задачи первые 7`. That covers 5.39, its corollary, 8.52, 11.115, 16.30, 16.63 and 16.78: six problems plus one corollary. **17.39 and 17.124 are never elaborated from Russian.** The docstring at `:590–591` ("The remaining entries introduce further … vocabulary") is false; they are not read at all. The README's showcase sentence «Существуют ли простые группы простого порядка?» is a test input (`:661`), not a corpus entry. |
| 1.9 | `README.md:25`: Arnold "includes a complete kernel-checked proof of … 1958-2 …, `1959-1` complexified circle map, and proofs of …" | `Arnold_1959_1` is a `def … : Prop` (`ArnoldRu.lean:333–341`), an unproved question. Only side lemmas such as `parameters_real` are proved. The README sentence reads as if 1959-1 were proved. |
| 1.10 | `README.md:26`: `collectAxioms` shows the realiser "rests only on `[propext, Quot.sound]`" | `#assert_no_choice` (`NativeElabSpike.lean:110–116`) checks only that `Classical.choice` and `sorryAx` are absent. It does not check the exact axiom list, so e.g. `Lean.ofReduceBool` would pass. There is also no Kushner transcription in `texts/verbatim/`, so "Теорема 2(2), с. 121" cannot be checked against a source. |
| 1.11 | `HORSESHIT.md:12`: Rust templates "Purged … verified in both Rust tests and" the frontier | See 2.4. The Rust test (`src/elaborate.rs:1462–1473`) only greps output strings (`contains("X := ℝ")`, `!contains("lagrange_identity")`). The generated Lean is never compiled, and it targets a different structure (`dist_nonneg`, `eq_of_dist_eq_zero_iff`) from the Lean companion (`nonneg`, `eq_zero`). |
| 1.12 | `HORSESHIT.md:25`: Lean "pins the SHA-hash" | `#guard hash printedPages == …` (`KolmogorovFominCh2S1Frontier.lean:25`) uses Lean's 64-bit `String.hash`, which is not SHA. The frontier report correctly calls it a "fingerprint" (`:938`). |
| 1.13 | Stale ledgers | `texts/arnold_problems_ru.deviations.md:39–46` and `texts/kourovka_sharp_ru.deviations.md:36–48` still say mutation control needs an external Obend module. Arnold's teeth now run in `KourovkaEndToEnd.lean:79–82`. The Kourovka `#tooth power_mem by mutation degree` is not run anywhere in the repository. |
| 1.14 | `README.md:13`, `HORSESHIT.md:31`: rungs refuse uncited Cauchy–Bunyakovsky and Hölder | True, but that comes from which rule lists were selected, not from an information-environment barrier: `import Mathlib` is complete, and the theorem guard forbids only `Ochevidnost.*` and current-module theorems (`Engine.lean:12–15, 44–53`). Several rules are visibly shaped to the target pages; see 2.3. |

## 2. Hidden templates, shortcut rules and silent injections

**2.1 The Ch. I grammar is mostly per-sentence frames.**

- *Definitions.* `Syntax.lean:490–499` chooses a production by the opening words: «если», «понятие/поэтому», «иногда», «в этом случае», second token «некоторого», otherwise `setOperation`. Each of the 10 definitions matches one such frame (one handles two sentences), and the frames embed long literal phrases:
  - `"любого (конечного или бесконечного) числа множеств: если"` (`:270`)
  - `"— произвольные множества; их"` (`:259`)
  - `"удобно рассматривать так называемую"`, plus an optional `"(например, в теории меры)"` (`:440–441`)
  - `"мы будем обозначать"`/`"его"`/`"символом"` (`:378–380`)
  - `"причем случай"…"не исключается)"` (`:334–336`)

  `restrictedNotion` invents the variable names `A` and `X` (`:429–430`).
- *Claims.* `Claims.lean:165–173` dispatches on the first word to `restatement` (`:116–142`), which is the footnote sentence with literal phrases, or `membershipCriterion` (`:155–163`), which matches «он» literally with no pronoun resolution. Each is used exactly once.
- *Proof steps.* `Elab.lean` never consults the morphology. `sideRef` (`:97–103`) matches the exact token list `множеству , стоящему в {левой|правой} части равенства ( n )`. `membershipObject` (`:112–128`) and `discourse` (`:163–168`) match literal token lists.
- *Disclosure.* `HORSESHIT.md:27` concedes the grammar is "domain-scoped", but "compositional" overstates it. The perturbations in `SyntaxTests.lean` swap words inside a frame; they never introduce a new sentence shape.

**2.2 Contextual rewrites and fallbacks in the formula layer.**

- `Formula.lean:187–188` silently turns `S ∖ X` into `ДополнениеМножества S X` whenever `S` is the ambient letter. It is definitionally harmless, and the Ch. I `#tooth` on `ДополнениеМножества` depends on it, but no ledger mentions it.
- `Formula.lean:181–184`: when no `⊂` has been declared, the book's `⊂` falls back to Lean's **strict** `⊂`. `SyntaxTests.lean:11` asserts this. That is the opposite of KF's non-strict convention, a latent trap for any text that uses `⊂` before defining it.

**2.3 `Engine.lean`: no word triggers, but shape-tuned rules.**

- `orderFacts` together with the fallback script `rw [Real.sqrt_le_left …]; simp only [add_sq, Real.sq_sqrt]; nlinarith` (`:104–142, 199–209`) is the proof of `√A ≤ √B + √C` from `A ≤ B + C`. That is the retired Rust `Sqrt` template in tactic form, and it is what closes the "fresh" `√|x−y|` triangle.
- "Square-root upper bound" (`:156–157`) and "distribute finite sums and scalar products" (`add_sq`, `← Finset.mul_sum`, `Real.sqrt_mul`, `Real.sq_sqrt`, `:165–168`) are exactly the p. 55–56 chain moves.

Nothing here is disguised, but the frontier then partly measures rules written with these pages in view. `HORSESHIT.md` should say so.

**2.4 `src/elaborate.rs` still contains canned output and silent fallbacks.**

- **Fixed blocks.** `:147–215` emits a fixed block (`KolmogorovMetricOn`, `equivMathlib`, two bridges) whenever a bundle exists. `:347–362` emits the canned `dist_nonneg_of_axioms_1_2_3` with hand-written proof hints, triggered by `axioms.len() == 3`.
- **Names and citations keyed on words.** `:517–560` and `:576–598` hard-code definition names and bridges by operator and by `key.contains("дополнение")` or `"симметрический разность"`. `:590` hard-codes the citation "Колмогоров–Фомин, Гл. I, § 1, с. 18". `:752` labels *every* `Положив` construction "Пример 1 (Колмогоров–Фомин, Гл. II, § 1, с. 55)…".
- **Silent semantics.**
  - Any carrier that is not a tuple space becomes `X := ℝ` (`:824–851`).
  - `[NeZero n]` is injected automatically whenever a `max` appears (`:830, 837–841`).
  - The codomain branch is dead: both arms are `ℝ` (`:290–298`).
  - `render_set_expr_lean` turns unknown expressions into `∅` (`:1236`).
  - Unknown naturals become `n` and unknown indices become `k` (`:1244, 1252`).
  - `Cases` with more than two branches silently keeps only the first (`:1186–1194`).
  - `EllipsisTuple` renders as `/* … */`, which is not Lean comment syntax (`:1098–1104`).
  - The test at `:1415–1417` locks in `⊂` as **ProperSubset**.
- **Refuter.** `src/refute.rs:111` uses an `f64` grid with an epsilon and emits only comments, no certificate.

**2.5 The `.och` input is a Lean command stream.** `Document.lean:9–36` runs `Parser.parseCommand` over the file. The Ch. I `.och` contains `theorem … := by …`, `local notation …` and `rfl` proofs, so any Lean command, including `axiom` or `attribute [simp]`, would be accepted. The axiom audit (`lean/Ochevidnost.lean:20–32`) rejects only `sorryAx`. It ignores user `axiom`s and skips `_private.*` names. The deviations ledger does disclose the Lean scaffolding; the README phrase "parsed … directly from Russian `.och`" does not.

## 3. Statement fidelity

**I found no silent trivialization.** Spot checks against `texts/verbatim/`:

- **KF Ch. II.** All checked examples are faithful: the definition (pp. 54), the formulas (1)–(15), the guards (stated as such) and the carriers (`lp`, `C(Icc, ℝ)`, `Fin n`). Example 6's `max` is evaluated at a `choose`n maximiser, with `intervalMaxDist_eq_dist` tying it to the uniform distance. `example8` uses `a < b`, matching the separation proof.
- **KF Ch. I.** All elaborated claims are faithful, including «либо только A, либо только B» and the footnote's two readings (which are checked to be definitionally equal).
- **Kourovka.** `KourovkaRu.lean` matches the Russian text on all 8 problems: derived length ≤ 4, `Factors`, composition and chief steps, the Hall p′ system-normaliser family, the `¬ IsCoatom` reading for 11.115, and r.e. presentation codes. Each `Задача_*` elaborated from Russian is proved equal to its hand-written counterpart by `Iff.rfl` or `tauto` (`KourovkaElab.lean:614–637`).
- **Arnold.** 1958-2 is fully faithful, and satisfiability is proved (`Arnold_1958_2_hypotheses_satisfiable`).

Deviations that are recorded but deserve a word in the README:

- **Ambient set.** Ch. I fixes `S := Set.univ` (`KolmogorovFominCh1S1Verbatim.lean:31`). Duality is proved for complements in the whole type, a specialisation of the arbitrary-`S` statement that is recoverable via subtypes, as the ledger says.
- **p. 58 footnote.** Only `p = 1/2`, `n = 2` is refuted. The book's claim (Minkowski fails for every `p < 1`) is not formalised. `finitePowerDist_one_coordinate` actually shows the footnote is false as printed for `n = 1`. That is a genuine frontier observation, currently filed under "for comparison".
- **Arnold 73.** The `.och` adds `x ∈ U` to make «тоже» explicit (ledger line 35). The smoothness and bijectivity hypotheses of `Арнольд_73_область` are unused (`_smooth`, `_bij`). That is a harmless strengthening.
- **Same-author caveat.** `KourovkaRu.lean` and `KourovkaElab.lean` were written by the same author, so `Iff.rfl` between them shows that the parser reproduces that author's reading, not an independent one. In particular, the 11.115 maximality reading is encoded as a rule (`classifiedAs`, `KourovkaElab.lean:370–386`). The independent comparison is only Russian (Astra) against English (Devin).

## 4. `#tooth` and `Fidelity`: where they bite, and where they don't

**4.1 Load-bearing mutations.**

- **Ch. I.** 9 of the 10 mutations make the target false: ⊂ := `True`, ∅ := `univ`, ∪ and ∩ as projections, △ := ∪, ⋃ := ∅, ⋂ := `univ`, ∁ := identity, and the proper-subset one (but that target is a Lean-authored theorem).
- **Arnold.** All four are meaningful. `OppositeEdges := False` acts as an anti-vacuity check because satisfiability is proved separately.

**4.2 A decorative mutation.** `#tooth «Упражнение» by mutation «РазностьМножеств» := fun A _ => A` (`KolmogorovFominCh1S1Verbatim.lean:62`) passes even though the mutated statement stays true. `A △ B` was elaborated as `(A∖B) ∪ (B∖A)`, which becomes `A ∪ B`. The right-hand side `(A∪B)∖(A∩B)` also becomes `A ∪ B`. So the mutated theorem reads `A ∪ B = A ∪ B`; the stored proof breaks only at an equation lemma. A related case is Arnold's `EqualAreas := True`: it is first rejected at `areas_reindex`, whose mutated statement (`True → True`) is true, although the target as a whole is false. **Suggested guard:** when crediting a tooth, also require a proof of the mutated statement's *negation*, or at least an `example` refuting it.

**4.3 Gaps in the `Fidelity` gate.** Covered in 1.6: `rfl` unfoldings pass, reachability goes through proof bodies, and witnesses may be editorial. Tightening it means excluding theorems whose proof is `rfl`/`Iff.rfl` or definitional unfolding, counting only *statement-type* reachability, and counting only theorems elaborated from Russian.

**4.4 Frontier masks.** As in 1.2, only 8 of 99 are pinned, so a change to the engine or to Mathlib could alter 91 published cells without breaking the build.

## 5. Fix now versus genuine milestones

**(a) Fix before closing this wave** (each is a small edit):

1. Add `expect` to all 99 `frontier_probe`s, or commit the run log and have the build compare against the report.
2. Make `README.md:9` true: add `leanOptions = { autoImplicit = false }` to `lean/lakefile.toml`, then rebuild on the build server to see what breaks.
3. Reword `README.md:14`: the guards are editorial; the engine refuses the unguarded questions and also fails the guarded Ex. 6 question; `a < b` was proved by hand.
4. Reword `README.md:13`: rung 0 does unbounded δ-reduction via defeq. Either restrict rung 0 to reducible transparency or drop the "1-layer" wording.
5. Correct the Kourovka count to "6 problems + 1 corollary; 17.39 and 17.124 hand-only" in the README, `HORSESHIT.md:25` and the false docstring at `KourovkaElab.lean:590–591`. Use a corpus sentence as the README example.
6. `README.md:25`: say "1959-1 stated (open), not proved".
7. `README.md:26`: either compare the axiom list exactly or say "no `Classical.choice`". Add a Kushner verbatim excerpt.
8. `README.md:19`, `HORSESHIT.md:29`: disclose `KF_SPELLINGS`, `ANALOGIES` and the 590 agreement-less rows. Either check spelling in `утверждение`, `книжное_доказательство` and Kourovka, or say they are unchecked.
9. `README.md:20`, `HORSESHIT.md:14`: drop "non-trivial" and "semantically". Delete or replace the `РазностьМножеств` tooth (4.2). Note the editorial proper-subset witness.
10. `HORSESHIT.md:12`: retract "purged / verified in Rust tests". List the remaining Rust canned blocks and fallbacks (2.4), or delete them: replace the `∅`/`n`/`k`/`ℝ` fallbacks with errors and remove the canned doc comments.
11. `Formula.lean:181–184`: make an undeclared `⊂` an error instead of strict subset. Do the same in `src/elaborate.rs:1327–1330`.
12. Extend the axiom audit (`lean/Ochevidnost.lean`) to reject any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and to include private names. Whitelist the command kinds `включить_текст` accepts.
13. Fix the stale Obend paragraphs in both ledgers. Actually run `#tooth power_mem`.
14. Change "SHA-hash" to "64-bit `String.hash` fingerprint" in `HORSESHIT.md:25`.
15. State in `HORSESHIT.md` Part II that several rung-3 rules were written with pp. 55–56 and the snowflake metric in view (2.3).

**(b) Genuine multi-day milestones:**

- A real chart or SPPF grammar to replace the per-sentence frames, with ambiguity reaching `TermElabM`, plus pronoun and anaphora resolution («он», «него»).
- Parsing Ch. II end to end from its `.och`: bundled structures, piecewise definitions, integrals, «Полагая» and «в силу» scripts.
- Freezing the engine and measuring it on held-out pages: a frontier that is not tuned to the text under test.
- Wiring the refuter into `ochevidno` failures, with automatically derived `agrees` lemmas (reflection from a `ℚ` term language) and a SmallGroups-style enumerator for Kourovka boundary cases.
- A truly bounded unfolding discipline (transparency-controlled rungs) and a reified step-cost certificate, as `HORSESHIT.md` II.4 already proposes.
- A semantic `Fidelity`: an anti-vacuity check per mutation (prove the mutated statement false) and statement-level coverage using only Russian-elaborated theorems.
- A full lexicon (OpenCorpora/Zaliznyak) replacing page whitelists, and a Kushner chapter on constructive reals with Markov's principle tracked explicitly.
