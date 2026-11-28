# The frontier on pages the engine had not seen

Kolmogorov–Fomin, Ch. II § 1, pp. 59–61 (7th ed., 2009): the proof of Hölder's inequality from the picture, the proof
of Minkowski's inequality, the remarks after it, example 11 (l_p) and subspaces.
[Transcription](../texts/kolmogorov_fomin_ch2_s1_pp59_61_verbatim.och) ·
[deviations](../texts/kolmogorov_fomin_ch2_s1_pp59_61_verbatim.deviations.md) ·
[Lean obligations and pinned masks](../lean/Ochevidnost/KolmogorovFominCh2S1Heldout.lean)

## Method

The wave-two engine (`Engine.lean`) was frozen at git tag `engine-v1-frozen` before these pages were transcribed.
Each printed step is a Lean statement with up to three probes: `bare` (only the standing assumptions), `book` (plus
the earlier facts the text points to at that step). 47 probes in all. Every mask is pinned in the build. The Lean
statements and the choice of which earlier facts count as "the book's own" are editorial.

## Frozen engine (tag `heldout-a-frozen`)

| Outcome | Probes | Which |
|---|---:|---|
| Accepted unaided | 1 | symmetry of the l_p distance (`61.symm`) |
| Accepted only with the book's preceding steps | 3 | ab ⩽ a^p/p + b^q/q from the two areas (`59.young.book`); (14) from the reduction and (17) (`59.holder.book`); the summed identity (`59.identity.sum.book`) |
| Refused | 43 | everything else, including all four axioms of a subspace and every step with an integral, a series, a limit or a real exponent |

On the pages it was written beside (pp. 54–58) the same engine closes 41 of 99 probes.

## Second engine (`Engine2.lean`)

Reducible-transparency logic at depth 0, layer-by-layer unfolding at depth 1, instantiation by matching at depth 2,
general arithmetic tactics at depth 3, and at depth 4 premise selection over the recorded statements of the text
(Meng–Paulson relevance, four premises). It has no rule naming a square root or a p-th power.

| Pages | Frozen engine | Second engine |
|---|---:|---:|
| 54–58 (99 probes) | 41 | 36 (loses 9, gains 4) |
| 59–61 (47 probes) | 4 | 8 (loses 1, gains 5) |

Gained on pp. 59–61: (p − 1)q = p; (13) from the divided inequality; the triangle axiom of ℝ_pⁿ from (13); ρ_p at
p = 1 is example 4; and "Hölder at p = 2 gives Cauchy–Bunyakovsky", which depth 4 closes by selecting the text's own
earlier statement (4), that is, by finding the conclusion already stated. Lost: the summed identity.

**This is not a held-out result for the second engine.** It was designed after the frozen engine's refusals on these
pages had been read. The losses on pp. 54–58 are the page-shaped rules of the first engine that were removed (the
square-root chain of pp. 55–56, the snowflake triangle). The re-measurement on a further unseen page was not done.

## A misprint

The display after «получим» on p. 60 is printed without the exponent 1/p on its left side. As printed it is false
(n = 1, p = 2, a = 2, b = 0 gives 4 ⩽ 2): `printed_division_false`. Neither engine accepts the printed step.
