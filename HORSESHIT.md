# `HORSESHIT.md` — What Wave 2 Killed, and What Is Still Open or Bounded

Wave 1's v0.1 prototype had seven major methodological and architectural defects (audited in [`reviews/2026-11-28-claude-wave1-steer.md`](reviews/2026-11-28-claude-wave1-steer.md) and [`reviews/2026-11-28-astra-framing-and-design.md`](reviews/2026-11-28-astra-framing-and-design.md)). Below is the exact ledger of **what Wave 2 replaced** and **what remains genuinely bounded or unfinished** so no reader mistakes the current scope for universal coverage of arbitrary Russian prose.

---

## Part I: v0.1 Seams Replaced in Wave 2

1. **Paraphrased `.och` files (`Fixity 1`) — Retired:**
   - The Wave 1 paraphrased files (`texts/kolmogorov_fomin_ch{1,2}_s1.och`) and their generated `.lean` twins have been deleted and replaced by visual UTF-8 transcriptions of the printed pages ([`texts/kolmogorov_fomin_ch1_s1_verbatim.och`](texts/kolmogorov_fomin_ch1_s1_verbatim.och) pp. 17–20 and [`texts/kolmogorov_fomin_ch2_s1_verbatim.och`](texts/kolmogorov_fomin_ch2_s1_verbatim.och) pp. 54–58) paired with explicit page-by-page deviation ledgers ([`texts/DEVIATIONS.md`](texts/DEVIATIONS.md)).
2. **Canned `Sqrt` / Ch. I String Templates (`Fixity 2`) — Purged:**
   - Removed the `Sqrt` / `Sum` / `MaxRange` proof templates and Ch. I word templates from `src/elaborate.rs`, fixed the summation lower-bound drop (`∑_{k=2}^n`), removed the global `'⊂' => Subset` lexer rule, and verified in both Rust tests and [`KolmogorovFominCh2S1Frontier.lean`](lean/Ochevidnost/KolmogorovFominCh2S1Frontier.lean) that the fresh non-Euclidean scalar metric $\rho(x, y) = \sqrt{|x - y|}$ on $\mathbb{R}$ is handled without templates.
3. **Decorative Russian Definitions (`Fixity 3`) — Cured with Scoped Notation + `#tooth`:**
   - In [`KolmogorovFominCh1S1Verbatim.lean`](lean/Ochevidnost/KolmogorovFominCh1S1Verbatim.lean), `⊂`, `∅`, `∪`, `∩`, `∖`, `△`, `⋃_α`, `⋂_α` resolve in declaration order to the chapter's Russian definitions, checked structurally by `#assert_definitions_load_bearing` ([`Fidelity.lean`](lean/Ochevidnost/Fidelity.lean)) and semantically by **10 `#tooth` kernel proof-closure mutations** ([`Tooth.lean`](lean/Ochevidnost/Tooth.lean)).
4. **Concluded-Lemma Injection (`Tactic.lean`) — Purged & Guarded:**
   - Deleted `lean/Ochevidnost/Tactic.lean` (`ochevidno_fermat_two`, `ochevidno_cube_sum_sub_sum_cubes_dvd_three`, `ochevidno_euclidean_triangle`, `ochevidno_linf_triangle`). [`Engine.lean`](lean/Ochevidnost/Engine.lean) inspects `proof.getUsedConstants` on every synthesized proof to reject silent citation of document theorems, while classical named theorems live in [`InfoEnv/Analysis.lean`](lean/Ochevidnost/InfoEnv/Analysis.lean) and enter only via explicit `[using ...]`.
5. **`Agr::ALL` Wildcards & `ё → е` Conflation — Purged:**
   - Replaced in both [`Morphology.lean`](lean/Ochevidnost/Morphology.lean) (72-cell `BitVec 72` with animacy and `ё` backed by Drussky data) and `src/morph.rs` with closed-world failure on unknown words.

---

## Part II: What Is Still Bounded or Unfinished (Honest Frontier)

1. **Ch. II § 1 Russian-to-Lean Alignment Is Still Editorial, Not Parsed End-to-End Like Ch. I § 1:**
   - **Exact boundary:** Ch. I § 1 (`kolmogorov_fomin_ch1_s1_verbatim.och`) and the 7 Kourovka questions (`kourovka_sharp_ru.och` via `KourovkaElab.lean`) are parsed and elaborated directly from their Russian `.och` files inside Lean 4. By contrast, in [`KolmogorovFominCh2S1Frontier.lean`](lean/Ochevidnost/KolmogorovFominCh2S1Frontier.lean) (and [`ArnoldRu.lean`](lean/Ochevidnost/ArnoldRu.lean)), Lean pins the SHA-hash of `kolmogorov_fomin_ch2_s1_verbatim.och` and aligns each printed line range to its Lean obligation editorially so the 4-rung `ochevidno` frontier can be measured cleanly across all 10 examples (including function spaces $C[a,b]$, $C_2[a,b]$, sequence spaces $l_2, m$, and $\mathbb{R}_p^n$). Extending `Syntax.lean` / `Elab.lean` to parse bundled structure definitions, piecewise formulas, definite integrals, and `Полагая` / `в силу` proof scripts directly from `kolmogorov_fomin_ch2_s1_verbatim.och` is the next front-end milestone.
2. **Grammar Productions Are Domain-Scoped Combinators, Not Yet a Full Packed Chart / SPPF Forest:**
   - `Syntax.lean`, `Elab.lean`, and `KourovkaElab.lean` are compositional (changing `все → некоторые`, `пересечение`'s clause from conjunctive to disjunctive, `максимальной → максимальной нормальной`, or `неабелевы → абелевы` changes the elaborated Lean expression as proved in `SyntaxTests.lean` and `KourovkaElab.lean`), **but** their phrase rules cover the grammatical constructions attested in Kolmogorov–Fomin Ch. I § 1 and the Kourovka group-theory corpus rather than arbitrary free-order Russian prose. Ambiguous attachment across deeply nested participial chains still requires a packed chart parser (`SPPF`) feeding `TermElabM` backtracking.
3. **Lexicon Size (~1,600 Drussky Forms + Domain Extensions vs Full OpenCorpora):**
   - `MorphologyData.lean` is generated reproducibly from Drussky's curated mathematical Russian data (`162` paradigms / `~1,600` inflected forms) plus explicit paradigm-model extensions in `KourovkaElab.lean`. Scaling to arbitrary Russian monographs requires importing the full ~400k-lemma OpenCorpora / Zaliznyak dictionary while keeping dynamic paradigm synthesis for newly defined terms.
4. **`Engine.lean` Uses Lean's Built-In Tactics (`grind`, `linarith`, `nlinarith`, `positivity`) Rather Than a Small Reified Proof Calculus + `Duper`:**
   - As analyzed in [`reviews/2026-11-28-astra-framing-and-design.md`](reviews/2026-11-28-astra-framing-and-design.md) (§2), `Engine.lean` bounds Lean heartbeats and audits `getUsedConstants` on kernel proof terms, which cleanly separates Rungs 0–3 on Ch. II § 1 (closing e.g. all four fields of $\mathbb{R}^1$, $\mathbb{R}^n$ Axioms 1 & 2, $\mathbb{R}_1^n$ Axioms 1–3, and the fresh scalar metric $\sqrt{|x - y|}$ at Rung 3 while refusing uncited Cauchy–Bunyakovsky and Hölder); however, full first-order superposition (`Duper`) and a small reified step-cost certificate calculus remain future work, and nonnegativity/separation on $\mathbb{R}_\infty^n$, $C[a,b]$, $C_2[a,b]$, $l_2$, and $\mathbb{R}_p^n$ (`p ≥ 1`) still exceed Rung 3 (`----` in the frontier table).
5. **Refutation Covers Rational Metric Grids (`Refute.lean`), Not Finite Groups / SmallGroups Yet:**
   - `Refute.lean` produces kernel-checked `ℝ` refutations from exact `ℚ` grid searches (catching $(x-y)^2$, asymmetric candidates, and $p = 1/2$ Minkowski failure), whereas group-theoretic boundary counterexamples in `KourovkaRu.lean` ($C_4 \times C_2$, $C_3 \le \operatorname{GL}_1(\mathbb{F}_7)$, $F_1$, $F_2 \twoheadrightarrow A_5$) were constructed explicitly rather than found automatically by a SmallGroups enumerator.
6. **Kushner Constructive Analysis Is Currently a Single-Theorem Spike (`NativeElabSpike.lean`):**
   - `NativeElabSpike.lean` proves Kushner Ch. II § 1 Thm 2(2) (rational separation) with `осуществимо` and `#assert_no_choice` (`[propext, Quot.sound]`). Formalizing a full chapter of Kushner's constructive real numbers (*конструктивные вещественные числа* as pairs of regulator + rational Cauchy algorithm, plus Markov's principle as an explicit tracked hypothesis) is wide open.


---

## Part III: Wave 3 corrections to the lines above

- Part I.2 said the Rust templates were purged and "verified in Rust tests". They were not; the Rust crate is now deleted.
- Part I.3 said definitions were checked "semantically by 10 `#tooth`". A tooth then only showed that a stored proof broke; one of the ten left its statement true. Teeth now require a kernel-checked refutation of the mutated statement.
- Part I.5 and II.3: the lexicon whitelists the words of the pages read and builds some paradigms at export time; spelling is not checked in every command.
- Part II.1 "pins the SHA-hash": it is Lean's 64-bit `String.hash`.
- Part II.1 "7 Kourovka questions": it was six problems and a corollary; all nine entries are now read.
- Part II.4 "cleanly separates Rungs 0–3": rung 0 of the first engine unfolds definitions to any depth by `rfl`, and several rung-3 rules (the square-root chain) were written with pp. 55–56 and the snowflake metric in view. On unseen pp. 59–61 that engine closes 4 of 47 steps. See [`docs/frontier-heldout.md`](docs/frontier-heldout.md) and [`OPEN.md`](OPEN.md).
- Part II.6 `#assert_no_choice` is now an exact axiom-list comparison.
- The second engine is not a clean win: it loses 9 seen-page steps and its pp. 59–61 number is not held-out.
