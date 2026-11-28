# Source-Fidelity & Deviations Ledger (`texts/`)

**Invariant (Wave 2 onwards):** Verbatim primary sources live untouched in [`texts/verbatim/`](verbatim/). Every compiled `.och` or Lean-Russian text file in `texts/` (or `lean/`) that represents a published Russian or English mathematical text MUST list every single deviation from the printed source here (including `$...$` formula delimiters, header keywords, or typography). Silent paraphrasing to fit a parser is forbidden.

---

## Audit of Legacy Wave 1 Paraphrased Files (`v0.1`)

### 1. `texts/kolmogorov_fomin_ch1_s1.och` vs Kolmogorov–Fomin, 7th ed., Ch. I § 1 (pp. 17–19)
1. **Line 5:** Dropped `, \dots, а их элементы — малыми a, b, \dots` from p. 17's pre-typing convention, hiding the element-sort half of the convention.
2. **Line 7:** Dropped `(или A 
i a); запись a 
otin A (или A 
ot
i a) означает, что элемент a не принадлежит A`.
3. **Line 9:** Replaced the verbatim Russian relative-clause condition `Если все элементы, из которых состоит A, входят и в B (причем случай A = B не исключается)` with the symbolic formula `Если $x \in A \implies x \in B$`.
4. **Line 11:** Extracted `множества, не содержащего ни одного элемента` out of `целесообразно ввести понятие пустого множества, т. е. множества, не содержащего ни одного элемента` (p. 17) into a standalone sentence.
5. **Lines 19, 35:** Replaced p. 18's `Пусть A и B — произвольные множества; их суммой, или объединением C = A \cup B называется...` and `если A_lpha — произвольные множества, то их сумма igcup_lpha A_lpha есть совокупность элементов, каждый из которых принадлежит...` with uniform `Назовем объединением ...` frames.
6. **Line 23:** Added idempotence laws `A \cup A = A, A \cap A = A` alongside p. 18's four commutativity/associativity equations.
7. **Lines 27–32:** Replaced p. 18–19's Russian prose proof (`Это означает, что x входит в C и, кроме того, по крайней мере в одно из множеств A или B...`) with symbolic `\land` and `\lor` formulas inside `$...$`.
8. **Line 39:** Trimmed `тех` and `которые не содержатся` (`совокупность тех элементов из A, которые не содержатся в B` → `совокупность элементов из A, не содержащихся в B`).
9. **Line 41:** Compressed p. 19's two-sentence definition of symmetric difference into a single `называется множество $A 	riangle B = ...$` frame.

### 2. `texts/kolmogorov_fomin_ch2_s1.och` vs Kolmogorov–Fomin, 7th ed., Ch. II § 1 (pp. 54–56)
1. **Lines 5–7:** Replaced p. 54's expository paragraphs `[S1]–[S6]` with a synthetic `Проза. ... Конец прозы.` summary.
2. **Line 16:** Dropped guillemets around `«запас точек»`.
3. **Line 18:** Added explicit carrier variable `$X$` after `произвольного множества` and wrote `\cases{ 0, если x = y ; 1, если x 
eq y }` instead of standard LaTeX `egin{cases} ... \end{cases}`.
4. **Lines 22, 24, 26 (Critical Fixity 1 defect):** Shortened `Множество упорядоченных групп из n действительных чисел x = (x_1, \dots, x_n)` to `Множество упорядоченных групп`, deleting both `из n` and `действительных чисел` and replacing Examples 4 and 5's discourse framing (`Рассмотрим то же самое множество...`, `Возьмем снова то же самое множество, что и в примерах 3 и 4...`) with uniform `образует метрическое пространство` sentences; also omitted Kolmogorov–Fomin's Russian proof of Minkowski's inequality and Footnote 1 on pp. 55–56.
