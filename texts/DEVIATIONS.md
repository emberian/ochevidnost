# Source-Fidelity & Deviations Ledger (`texts/`)

**Invariant:** Verbatim primary sources live untouched in [`texts/verbatim/`](verbatim/). Every executable or structured Russian mathematical text in `texts/` sits beside a dedicated `.deviations.md` ledger documenting every typographical, delimiter, or structural difference from the printed edition. Silent paraphrasing to fit a parser is forbidden.

---

## Active Text & Deviation-Ledger Pairs

1. **Kolmogorov–Fomin, Ch. I § 1 (pp. 17–20 — Set Algebra & Duality):**
   - Verbatim visual transcription: [`texts/verbatim/kolmogorov_fomin_ch1_s1_pp17_20.verbatim.txt`](verbatim/kolmogorov_fomin_ch1_s1_pp17_20.verbatim.txt)
   - Executable Lean-included `.och` document: [`texts/kolmogorov_fomin_ch1_s1_verbatim.och`](kolmogorov_fomin_ch1_s1_verbatim.och)
   - Full page-by-page deviations ledger: [`texts/kolmogorov_fomin_ch1_s1_verbatim.deviations.md`](kolmogorov_fomin_ch1_s1_verbatim.deviations.md)

2. **Kolmogorov–Fomin, Ch. II § 1 (pp. 54–58 — Metric Spaces & Examples 1–10):**
   - Verbatim visual transcriptions: [`texts/verbatim/kolmogorov_fomin_p54.verbatim.och`](verbatim/kolmogorov_fomin_p54.verbatim.och), [`texts/verbatim/kolmogorov_fomin_ch2_s1_pp54_56.verbatim.txt`](verbatim/kolmogorov_fomin_ch2_s1_pp54_56.verbatim.txt), [`texts/verbatim/kolmogorov_fomin_ch2_s1_pp54_58.verbatim.txt`](verbatim/kolmogorov_fomin_ch2_s1_pp54_58.verbatim.txt)
   - Full 5-page transcription hash-pinned by `KolmogorovFominCh2S1Frontier.lean`: [`texts/kolmogorov_fomin_ch2_s1_verbatim.och`](kolmogorov_fomin_ch2_s1_verbatim.och)
   - Full page-by-page deviations & SHA-256 scan ledger: [`texts/kolmogorov_fomin_ch2_s1_verbatim.deviations.md`](kolmogorov_fomin_ch2_s1_verbatim.deviations.md)

3. **Kourovka Notebook `♯` Open Problems (18th Russian `arXiv:1401.0296v1` & 21st English `arXiv:1401.0300v50`):**
   - Verbatim primary extracts: [`texts/verbatim/kourovka_sharp_18ed_ru.verbatim.txt`](verbatim/kourovka_sharp_18ed_ru.verbatim.txt) (28 problems), [`texts/verbatim/kourovka_sharp_21ed_en.verbatim.txt`](verbatim/kourovka_sharp_21ed_en.verbatim.txt) (39 problems)
   - Executable controlled Russian file (`KourovkaElab.lean` Lake input): [`texts/kourovka_sharp_ru.och`](kourovka_sharp_ru.och)
   - Full 28-problem classification & deviations ledger: [`texts/kourovka_sharp_ru.deviations.md`](kourovka_sharp_ru.deviations.md)

4. **V. I. Arnold's Opening Problems (*Задачи Арнольда*, 2000 & *Задачи для детей от 5 до 15 лет*, 2004):**
   - Verbatim primary extract: [`texts/verbatim/arnold_opening_ru.verbatim.txt`](verbatim/arnold_opening_ru.verbatim.txt)
   - Controlled Russian file: [`texts/arnold_problems_ru.och`](arnold_problems_ru.och)
   - Full deviations & modeling ledger: [`texts/arnold_problems_ru.deviations.md`](arnold_problems_ru.deviations.md)

*(Note: Wave 1's paraphrased `texts/kolmogorov_fomin_ch1_s1.och` and `texts/kolmogorov_fomin_ch2_s1.och` and their generated `.lean` twins were retired and removed in Wave 2 once `kolmogorov_fomin_ch1_s1_verbatim.och` and `kolmogorov_fomin_ch2_s1_verbatim.och` superseded them.)*
