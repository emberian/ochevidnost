# Baseline Failure Ledger: Verbatim UTF-8 Kolmogorov–Fomin Texts on v0.1 Compiler

> **Historical document: the retired Rust prototype.** The compiler measured here (`ochevidnost elaborate`) is the wave-one Rust crate, which has been removed from the repository; these results cannot be reproduced from the current tree. The crate is last present at commit `1fc8d71` (`git show 1fc8d71:src/`). The current front end runs inside Lean and is described in the README.

Generated automatically by feeding the clean UTF-8 visual transcriptions in [`texts/verbatim/`](../texts/verbatim/) directly into the Wave 1 Rust compiler (`ochevidnost elaborate`) without paraphrasing.

(Note: an initial `pdftotext` extraction contained broken Type-1 font CMap control bytes, caught independently by `Kimi` and `GPT-6.2 Astra` during Wave 2 Pass 1; those files were replaced with visual UTF-8 transcriptions checked against the 300-DPI page scans before running this ledger.)

## Verbatim Page 54 (`kolmogorov_fomin_p54.verbatim.och`)
- **Input:** [`texts/verbatim/kolmogorov_fomin_p54.verbatim.och`](../texts/verbatim/kolmogorov_fomin_p54.verbatim.och)
- **Exit code:** `1`
- **First whole-file error:**
```text
texts/verbatim/kolmogorov_fomin_p54.verbatim.och: lex error: line 24: unexpected character `=`
```

## Verbatim Kolmogorov–Fomin Ch. II § 1 pp. 54–56 (UTF-8 visual transcription)
- **Input:** [`texts/verbatim/kolmogorov_fomin_ch2_s1_pp54_56.verbatim.txt`](../texts/verbatim/kolmogorov_fomin_ch2_s1_pp54_56.verbatim.txt)
- **Exit code:** `1`
- **First whole-file error:**
```text
texts/verbatim/kolmogorov_fomin_ch2_s1_pp54_56.verbatim.txt: lex error: line 15: unexpected character `=`
```

## Verbatim Kolmogorov–Fomin Ch. I § 1 pp. 17–20 (UTF-8 visual transcription)
- **Input:** [`texts/verbatim/kolmogorov_fomin_ch1_s1_pp17_20.verbatim.txt`](../texts/verbatim/kolmogorov_fomin_ch1_s1_pp17_20.verbatim.txt)
- **Exit code:** `1`
- **First whole-file error:**
```text
texts/verbatim/kolmogorov_fomin_ch1_s1_pp17_20.verbatim.txt: lex error: line 51: unexpected character `∪`
```

## Sentence / Paragraph Failure Map on Clean UTF-8 Verbatim Input

### Verbatim Kolmogorov–Fomin Ch. II § 1 pp. 54–56 (UTF-8 visual transcription)

1. **`[FAILED]`** `ГЛАВА II МЕТРИЧЕСКИЕ И ТОПОЛОГИЧЕСКИЕ ПРОСТРАНСТВА...`
   - Diagnostic: `parse error: line 1: definiendum `ГЛАВА` before `называется` must be in Instrumental case (got nom)`
2. **`[FAILED]`** `§ 1. Понятие метрического пространства...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `§``
3. **`[FAILED]`** `1. Определение и основные примеры. Одной из важных операций анализа является предельный переход. В основе этой...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `1``
4. **`[FAILED]`** `Определение. Метрическим пространством называется пара (X, ρ), состоящая из некоторого множества (пространства...`
   - Diagnostic: `lex error: line 2: unexpected character `=``
5. **`[FAILED]`** `Само метрическое пространство, т. е. пару (X, ρ), мы будем обозначать, как правило, одной буквой: R = (X, ρ)....`
   - Diagnostic: `lex error: line 2: unexpected character `=``
6. **`[FAILED]`** `В случаях, когда недоразумения исключены, мы будем зачастую обозначать метрическое пространство тем же символо...`
   - Diagnostic: `parse error: line 1: expected Russian noun phrase, found Some(QuoteOpen(1))`
7. **`[FAILED]`** `Приведем примеры метрических пространств. Некоторые из этих пространств играют в анализе весьма важную роль....`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `приведем``
8. **`[FAILED]`** `1. Положив для элементов произвольного множества ρ(x, y) = ⎧ 0, если x = y,           ⎩ 1, если x ≠ y, мы полу...`
   - Diagnostic: `lex error: line 2: unexpected character `=``
9. **`[FAILED]`** `¹) Неравенство Коши–Буняковского вытекает из тождества (∑_{k=1}^n a_k b_k)² = ∑_{k=1}^n a_k² · ∑_{k=1}^n b_k² ...`
   - Diagnostic: `lex error: line 2: unexpected character `∑``
10. **`[FAILED]`** `Действительно, в силу этого неравенства имеем ∑_{k=1}^n (a_k + b_k)² = ∑_{k=1}^n a_k² + 2 ∑_{k=1}^n a_k b_k + ...`
   - Diagnostic: `lex error: line 2: unexpected character `∑``
11. **`[FAILED]`** `Последние три примера показывают, что иногда и в самом деле важно иметь различные обозначения для самого метри...`
   - Diagnostic: `lex error: line 2: unexpected character `[``

### Verbatim Kolmogorov–Fomin Ch. I § 1 pp. 17–20 (UTF-8 visual transcription)

1. **`[FAILED]`** `ГЛАВА I...`
   - Diagnostic: `parse error: line 1: definiendum `ГЛАВА` before `называется` must be in Instrumental case (got nom)`
2. **`[FAILED]`** `ЭЛЕМЕНТЫ ТЕОРИИ МНОЖЕСТВ...`
   - Diagnostic: `parse error: line 1: definiendum `ЭЛЕМЕНТЫ` before `называется` must be in Instrumental case (got nom)`
3. **`[FAILED]`** `§ 1. Понятие множества. Операции над множествами...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `§``
4. **`[FAILED]`** `1. Основные определения....`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `1``
5. **`[FAILED]`** `В математике встречаются самые разнообразные множества. Можно говорить о множестве граней многогранника, точек...`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `В` (expected cases nom|instr)`
6. **`[FAILED]`** `Роль, которую понятие множества играет в современной математике, определяется не только тем, что сама теория м...`
   - Diagnostic: `parse error: line 1: definiendum `Роль` before `называется` must be in Instrumental case (got nom)`
7. **`[FAILED]`** `Множества мы будем обозначать прописными буквами $A, B, …$, а их элементы — малыми $a, b, …$....`
   - Diagnostic: `parse error: line 1: expected `.`, found Some(Comma(1))`
8. **`[FAILED]`** `Утверждение «элемент $a$ принадлежит множеству $A$» символически записывается так: $a ∈ A$ (или $A ∋ a$); запи...`
   - Diagnostic: `parse error: line 1: expected `.`, found Some(LParen(1))`
9. **`[FAILED]`** `Если все элементы, из которых состоит $A$, входят и в $B$ (причем случай $A = B$ не исключается), то мы называ...`
   - Diagnostic: `parse error: line 1: expected predicate verb after subject `элементы``
10. **`[FAILED]`** `Например, целые числа образуют подмножество в множестве всех действительных чисел....`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Например` (expected cases nom|instr)`
11. **`[FAILED]`** `Иногда мы не знаем заранее, содержит ли некое множество (например, множество корней данного уравнения) хотя бы...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `иногда``
12. **`[FAILED]`** `Поэтому целесообразно ввести понятие пустого множества, т. е. множества, не содержащего ни одного элемента. Мы...`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Поэтому` (expected cases nom|instr)`
13. **`[FAILED]`** `Любое множество содержит $∅$ в качестве подмножества....`
   - Diagnostic: `parse error: line 1: definiendum `множество` before `называется` must be in Instrumental case (got nom)`
14. **`[ACCEPTED]`** `Подмножества некоторого множества, отличные от него самого и от $∅$, называются собственными....`
   - Diagnostic: `/-! Elaborated from `/tmp/och_utf8_probe.och` by ochevidnost -/ noncomputable section /-- Определение собственного подмножества (Колмогоров–`
15. **`[FAILED]`** `2. Операции над множествами....`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `2``
16. **`[FAILED]`** `Пусть $A$ и $B$ — произвольные множества; их суммой, или объединением $C = A ∪ B$ называется множество, состоя...`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Пусть` (expected cases nom|instr)`
17. **`[FAILED]`** `$A$    $B$ $C = A ∪ B$ Рис. 1...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `_math``
18. **`[FAILED]`** `$A$    $B$ $C = A ∩ B$ Рис. 2...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `_math``
19. **`[FAILED]`** `Аналогично определяется сумма любого (конечного или бесконечного) числа множеств: если $A_α$ — произвольные мн...`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Аналогично` (expected cases nom|instr)`
20. **`[FAILED]`** `Назовем пересечением $C = A ∩ B$ множеств $A$ и $B$ множество, состоящее из всех элементов, принадлежащих как ...`
   - Diagnostic: `parse error: line 1: expected `.`, found Some(LParen(1))`
21. **`[FAILED]`** `Например, пересечение множества всех четных чисел и множества всех чисел, делящихся на три, состоит из всех це...`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Например` (expected cases nom|instr)`
22. **`[FAILED]`** `Пересечением любого (конечного или бесконечного) числа множеств $A_α$ называется совокупность $⋂_α A_α$ элемен...`
   - Diagnostic: `parse error: line 1: expected noun`
23. **`[FAILED]`** `Операции сложения и пересечения множеств по самому своему определению коммутативны и ассоциативны, т. е....`
   - Diagnostic: `parse error: line 1: definiendum `Операции` before `называется` must be in Instrumental case (got nom)`
24. **`[FAILED]`** `A ∪ B = B ∪ A...`
   - Diagnostic: `lex error: line 1: unexpected character `∪``
25. **`[FAILED]`** `(A ∪ B) ∪ C = A ∪ (B ∪ C)...`
   - Diagnostic: `lex error: line 1: unexpected character `∪``
26. **`[FAILED]`** `A ∩ B = B ∩ A...`
   - Diagnostic: `lex error: line 1: unexpected character `∩``
27. **`[FAILED]`** `(A ∩ B) ∩ C = A ∩ (B ∩ C)...`
   - Diagnostic: `lex error: line 1: unexpected character `∩``
28. **`[FAILED]`** `Кроме того, они взаимно дистрибутивны:...`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Кроме` (expected cases nom|instr)`
29. **`[FAILED]`** `равенство₁...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `равенство₁``
30. **`[FAILED]`** `(A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C)...`
   - Diagnostic: `lex error: line 1: unexpected character `∪``
31. **`[FAILED]`** `равенство₂...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `равенство₂``
32. **`[FAILED]`** `(A ∩ B) ∪ C = (A ∪ C) ∩ (B ∪ C)...`
   - Diagnostic: `lex error: line 1: unexpected character `∩``
33. **`[FAILED]`** `Действительно, проверим, например, первое из этих равенств¹)....`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Действительно` (expected cases nom|instr)`
34. **`[FAILED]`** `¹) Равенство двух множеств $A = B$ понимается как тождественное равенство, т. е. оно означает, что каждый элем...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `¹``
35. **`[FAILED]`** `Пусть элемент $x$ принадлежит множеству, стоящему в левой части равенства (1), т. е. $x ∈ (A ∪ B) ∩ C$. Это оз...`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Пусть` (expected cases nom|instr)`
36. **`[FAILED]`** `Равенство (1) доказано. Аналогично проверяется равенство (2)....`
   - Diagnostic: `parse error: line 1: definiendum `Равенство` before `называется` must be in Instrumental case (got nom)`
37. **`[FAILED]`** `$A$    $B$ $C = A ∖ B$ Рис. 3...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `_math``
38. **`[FAILED]`** `$A$    $B$ $C = A △ B$ Рис. 4...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `_math``
39. **`[FAILED]`** `Определим для множеств операцию вычитания....`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Определим` (expected cases nom|instr)`
40. **`[FAILED]`** `Назовем разностью $C = A ∖ B$ множеств $A$ и $B$ совокупность тех элементов из $A$, которые не содержатся в $B...`
   - Diagnostic: `parse error: line 1: expected `.`, found Some(Comma(1))`
41. **`[FAILED]`** `При этом, вообще говоря, не предполагается, что $A ⊃ B$....`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `При` (expected cases nom|instr)`
42. **`[FAILED]`** `Вместо $A ∖ B$ иногда пишут $A − B$....`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Вместо` (expected cases nom|instr)`
43. **`[FAILED]`** `Иногда (например, в теории меры) удобно рассматривать так называемую симметрическую разность двух множеств $A$...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `иногда``
44. **`[FAILED]`** `Таким образом, по определению,...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `образ``
45. **`[FAILED]`** `A △ B = (A ∖ B) ∪ (B ∖ A)...`
   - Diagnostic: `lex error: line 1: unexpected character `△``
46. **`[FAILED]`** `Упражнение. Показать, что...`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Показать` (expected cases nom)`
47. **`[FAILED]`** `A △ B = (A ∪ B) ∖ (A ∩ B)...`
   - Diagnostic: `lex error: line 1: unexpected character `△``
48. **`[FAILED]`** `Часто приходится рассматривать тот или иной запас множеств, являющихся подмножествами некоторого основного мно...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `часто``
49. **`[FAILED]`** `В этом случае разность $S ∖ A$ называют дополнением множества $A$ и обозначают $∁A$ или $A′$....`
   - Diagnostic: `lex error: line 1: in math `$∁A$`: unexpected math character `∁``
50. **`[FAILED]`** `В теории множеств и ее приложениях весьма важную роль играет так называемый принцип двойственности, который ос...`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `В` (expected cases nom|instr)`
51. **`[FAILED]`** `1. Дополнение суммы равно пересечению дополнений:...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `1``
52. **`[FAILED]`** `равенство₃...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `равенство₃``
53. **`[FAILED]`** `S ∖ ⋃_α A_α = ⋂_α (S ∖ A_α)...`
   - Diagnostic: `lex error: line 1: unexpected character `∖``
54. **`[FAILED]`** `2. Дополнение пересечения равно сумме дополнений:...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `2``
55. **`[FAILED]`** `равенство₄...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `равенство₄``
56. **`[FAILED]`** `S ∖ ⋂_α A_α = ⋃_α (S ∖ A_α)...`
   - Diagnostic: `lex error: line 1: unexpected character `∖``
57. **`[FAILED]`** `Принцип двойственности состоит в том, что из любого равенства, относящегося к системе подмножеств фиксированно...`
   - Diagnostic: `lex error: line 1: in math `$3′$`: unexpected math character `′``
58. **`[FAILED]`** `Приведем доказательство соотношения (3)....`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `приведем``
59. **`[FAILED]`** `Пусть $x ∈ S ∖ ⋃_α A_α$. Это означает, что $x$ не входит в объединение $⋃_α A_α$, т. е. не входит ни в одно из...`
   - Diagnostic: `parse error: line 1: morphological agreement failure on head noun `Пусть` (expected cases nom|instr)`
60. **`[FAILED]`** `Равенство (3) доказано. Соотношение (4) доказывается аналогично. (Проведите доказательство.)...`
   - Diagnostic: `parse error: line 1: definiendum `Равенство` before `называется` must be in Instrumental case (got nom)`
61. **`[FAILED]`** `Название «симметрическая разность» для операции $A △ B$ не совсем удачно; эта операция во многом аналогична оп...`
   - Diagnostic: `parse error: line 1: expected `называется` after Instrumental definiendum `название``
62. **`[FAILED]`** `элемент $x$ принадлежит $A △ B$ тогда и только тогда, когда он принадлежит либо только $A$, либо только $B$....`
   - Diagnostic: `parse error: line 1: definiendum `элемент` before `называется` must be in Instrumental case (got nom)`
63. **`[FAILED]`** `Множество $A △ B$ можно было бы назвать «суммой по модулю два» множеств $A$ и $B$ (берется объединение этих дв...`
   - Diagnostic: `parse error: line 1: definiendum `Множество` before `называется` must be in Instrumental case (got nom)`

