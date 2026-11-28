# Open

The hard things that remain. A milestone counts only if it closes or narrows one of these.

1. **An evidence engine that is not tuned to its test pages.** Measured on Kolmogorov–Fomin pp. 59–61, which the
   frozen wave-two engine had never seen, it closes 4 of 47 printed steps (1 unaided). The second engine closes 8 of
   47, but it was written after those results were known, so pp. 59–61 are no longer unseen for it, and it loses 9 of
   the 41 steps the first engine closed on pp. 54–58. No engine here has been improved and then re-measured on a page
   neither it nor its author had seen. A scan of Kurosh, *Курс высшей алгебры* (1968), § 63–64 was fetched for that
   and not transcribed.
2. **Bounded unfolding beyond depth 1.** Depths 0 and 1 of the second engine open definitions only layer by layer.
   The tactics of depths 2 and 3 can still unfold by definitional equality. Sealing definitions as irreducible during
   a rule was tried and left a probed goal closed; it was removed, not fixed.
3. **Steps the book calls evident and both engines refuse.** «Остальные аксиомы очевидны» for l_p (separation), all
   four axioms of a subspace (p. 61), «Справедливость аксиом 1)–3) очевидна» for the maximum metric, and every step
   that needs an integral, a series or a limit. «Из рисунка ясно» (p. 59) has no reading at all: the engine has no
   pictures.
4. **Chapter II is aligned to Lean by hand.** Only Ch. I § 1 and the nine Kourovka questions are parsed from Russian.
   The Ch. I and Kourovka grammars still match several whole phrases literally («совпадает с», «существует ли»,
   «является ли», the Ch. I definition frames).
5. **Refuting examples are not wired to the engine.** `Refute.lean` needs a hand-proved agreement lemma and a
   hand-chosen grid per candidate, and `ochevidno` never calls it.
6. **The lexicon is a whitelist of the pages read**, not OpenCorpora; the Kushner constructive spike is one theorem.
7. **Kourovka 17.39:** whether the positivity of n («натуральное») matters is not proved either way.
