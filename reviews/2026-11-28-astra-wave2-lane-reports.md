# GPT-6.2 Astra wave-two lane reports

Final messages (`codex exec -o`) of the GPT-6.2 Astra workers in wave two, archived verbatim from the
supervisor's scratch on 2026-11-28. These are the workers' own summaries, not independent checks.
Lane 3 (frontier) and the first attempt at lane 4r pass 2 left empty final messages; lane 3's work is
on `w2-frontier`, merged as 8643fcb. Commit hashes refer to the worker branches, all now merged into `dev`.

## Lane 1, framing critique and native Lean / Kushner spike (branch w2-framing, 25f0a0b)

Committed the [architectural critique](reviews/2026-11-28-astra-framing-and-design.md) and [native Lean spike](lean/Ochevidnost/Spike/NativeElabSpike.lean) as `25f0a0b` on `w2-framing`. The spike passed Lean and Mathlib **4.36.0** with `autoImplicit false`, zero `sorry`, and warnings treated as errors.

- **The frontier is observable only when the statement is fixed before proof search.** The Rust parser retains a sum’s lower bound, but the emitter drops it. Changing the lower index from 1 to 2 can therefore produce identical Lean. The report proposes checking each step against its source-derived sequent, with explicit rules for which earlier facts and citations it may use.
- **Native elaboration resolves distinctions that result types cannot.** The identical spelling `простой` resolves to `Nat.Prime p` or `IsSimpleGroup G`. Both readings of `порядок` return `ℕ`, yet inspecting the operand selects `Nat.card G` or `orderOf g`. These examples use delimited Russian. Whole-page parsing remains design work.
- **The choice audit changed the proof.** Lean’s `Rat.lt_of_le_of_ne` transitively uses `Classical.choice`. The spike instead constructs a comparison tag from integer cross-products and uses it to prove Kushner’s printed disjunction for unequal rationals. Both example tags reduce by reflexivity. The realiser’s complete axiom list is `[propext, Quot.sound]`. [Kushner, Chapter II, §1, Theorem 2(2), p. 121](https://eqworld.ipmnet.ru/ru/library/books/Kushner1973ru.djvu)

The commit is unsigned under the standing fallback after 1Password rejected signing.

## Lane 2, Lean-native Russian elaborator and verbatim KF Ch. I section 1 (branch w2-lean-native, ec62257)

Committed Lane 2 on `w2-lean-native` at `ec62257`. The worktree is clean. **All 16 Lean modules built with Lean 4.36.0 and Mathlib v4.36.0, and all 14 Rust library tests passed.**

The chapter elaborates directly from the [Russian `.och` text](texts/kolmogorov_fomin_ch1_s1_verbatim.och). All **ten definition mutations** broke their intended stored proofs. An independent scan of the 13 book theorems and the supplemental proper-subset theorem confirmed that every statement uses the Russian-defined operations. The [Mathlib bridges](lean/Ochevidnost/KolmogorovFominCh1S1Verbatim.lean) follow the gates.

The Russian proof steps also carry mathematical content. Changing `входит в C` to `не входит в C` made Lean reject that distributivity step. Changing the definition of intersection to mean “at least one” made the unchanged proof fail at the same point.

The Drussky exporter reproduced the committed lexicon byte-for-byte. The 72-cell checks distinguish animate and inanimate accusatives, preserve `ё`, and reject unknown words. Both De Morgan laws cover empty index types by taking the book’s fixed ambient set as the carrier.

The supplied PDF extraction contains zero Cyrillic letters. The transcription therefore uses the four rendered pages. The [deviations ledger](texts/kolmogorov_fomin_ch1_s1_verbatim.deviations.md) records the formatting changes, omitted figure graphics, and formal additions.

## Lane 4r pass 1, Russian Kourovka sharp problems and Arnold (branch w2-kourovka-ru, 113ed86)

**Lean 4.36.0 checked the full proof of Arnold 1958-2.** Equal two-dimensional Hausdorff measures of the four faces imply equal lengths of opposite edges and an ambient isometry between every pair of faces. Heron’s formula gives a linear system whose determinant is four times the Gram determinant of two opposite edges. Affine independence makes it nonzero. An explicit regular tetrahedron witnesses the hypotheses. [Proof in ArnoldRu.lean](https://github.com/emberian/ochevidnost/blob/113ed86/lean/Ochevidnost/ArnoldRu.lean#L275)

All 28 Russian Kourovka entries are classified. Eight were formalized, including both forms of 5.39 and both series in 16.30. Lean checked every requested satisfiability and boundary witness, including the free-group examples for 11.115 and the eight automorphisms of \(C_4\times C_2\) for 16.63. [Kourovka classification and deviation ledger](https://github.com/emberian/ochevidnost/blob/113ed86/texts/kourovka_sharp_ru.deviations.md)

Arnold 1959-1 includes the quotient-map proof on \(\mathbb C/2\pi\mathbb Z\). Problems 27 and 36 have step-by-step Russian proofs, and 73 has a proof for bounded Euclidean domains via `MeasurePreserving.conservative`. [Arnold deviation ledger](https://github.com/emberian/ochevidnost/blob/113ed86/texts/arnold_problems_ru.deviations.md)

Both modules built without `sorry` against Mathlib v4.36.0. All four `#tooth` mutations broke stored proofs. The `.och` texts were elaborated by hand from the Russian sources alone.

Pushed six files to `w2-kourovka-ru`. The commit uses the authorized unsigned fallback after 1Password rejected signing. [Commit 113ed86](https://github.com/emberian/ochevidnost/commit/113ed862c8e5b57cf1de1c8c7f0f925c41bf7ce4)

## Lane 5, Russian-English Kourovka interlingua (branch w2-interlingua, f5526bd)

**Lean proved five Russian ↔ English equivalences and one strict domain difference** across all six overlapping problems. The proofs for 5.39, 8.52, 16.30, 16.63 and 16.78 compare the predicates and witnesses as well as the closed statements. [Report](https://github.com/emberian/ochevidnost/blob/f5526bd/docs/kourovka-interlingua.md) · [Lean proofs](https://github.com/emberian/ochevidnost/blob/f5526bd/lean/Ochevidnost/KourovkaInterlingua.lean)

For **Shaptala’s 11.115**, the Russian statement implies Devin’s English formalization. The explicit surjection \(F_2\twoheadrightarrow A_5\) has a maximal normal kernel \(N\), yet the preimage \(T\) of the subgroup generated by \((01)(23)\) satisfies \(N<T<F_2\). The Russian arm admits this triple and the English arm excludes it. This settles the domain comparison while leaving the commutator inequality on the triple open in this development. [Domain proof](https://github.com/emberian/ochevidnost/blob/f5526bd/lean/Ochevidnost/KourovkaInterlingua.lean#L173)

For **Poizat’s 16.78**, the equivalence holds even when the Russian group, Russian field and English field universes are chosen independently. The proof constructs a countable simple subgroup and a countable coefficient field. The **19.56 bonus** also passed: allowing exponent zero adds the identity as a possible star-commutator, and every order test involving it holds with equality. [Universe theorem](https://github.com/emberian/ochevidnost/blob/f5526bd/lean/Ochevidnost/KourovkaInterlingua.lean#L443) · [Convention theorem](https://github.com/emberian/ochevidnost/blob/f5526bd/lean/Ochevidnost/KourovkaInterlingua.lean#L456)

The target built on Lean and Mathlib 4.36.0 with **zero warnings and zero `sorry`**. `leanchecker` replayed the module. All 31 public theorems use at most `propext`, `Classical.choice` and `Quot.sound`.

I aligned the branch’s dependency pins with the verified build and used the Russian worker’s final file from `113ed86` byte-for-byte, including its countability proof repair. The English declarations match Devin’s original after the module wrapper, namespace and qualified `derivedSeries` name. Pushed unsigned commit `f5526bd` to `w2-interlingua` using the authorized signing fallback. The worktree is clean.

## Lane 4r pass 2, Kourovka questions elaborated from the .och (branch w2-kourovka-ru, a507e49)

`KourovkaElab.lean` now reads all seven requested entries directly from `texts/kourovka_sharp_ru.och`. Lean 4.36.0 proves each generated `Prop` equivalent to its `KourovkaRu` counterpart. The problem numbers supply declaration names. The Russian words, grammatical agreement, and inline formulas determine the propositions.

All three edits pass through the same elaborator:

| Source edit | Kernel-checked result |
|---|---|
| **11.115** — insert `нормальной` after `максимальной` | The negated `IsCoatom N` condition becomes negated maximality among normal subgroups of `X`. |
| **16.63** — delete `нечётного порядка` | The odd-order condition disappears. `C₄ × C₂` witnesses the resulting existence theorem. |
| **16.78** — replace `неабелевы` with `абелевы` | The predicate becomes `IsMulCommutative G`. `C₃` witnesses the edited statement. |

The `KourovkaQuestions` Lake target passed. A separate importing module elaborated a fresh sentence with derived-length bound `3` and verified that all 12 equivalence and witness theorems are free of `sorryAx`.

Pushed to `w2-kourovka-ru` in [commit `a507e49`](https://github.com/emberian/ochevidnost/commit/a507e49f83671399d43005f0d7698e605c5fcb28).

