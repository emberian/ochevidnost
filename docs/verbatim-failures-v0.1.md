# Baseline Failure Ledger: Verbatim Kolmogorov–Fomin Texts on v0.1 Compiler

Generated automatically by feeding the unmodified verbatim primary texts in [`texts/verbatim/`](../texts/verbatim/) directly into the Wave 1 Rust compiler (`ochevidnost elaborate`) without paraphrasing.

Per Wave 2 methodology ([`reviews/2026-11-28-claude-wave1-steer.md`](../reviews/2026-11-28-claude-wave1-steer.md) §2 & §15), every failure below is a concrete grammar, lexicon, notation-scoping, or evidence-engine requirement rather than an invitation to edit the Russian source.

## Verbatim Page 54 (`docs/kolmogorov-fomin-page.md` clean text)

- **Input file:** [`texts/verbatim/kolmogorov_fomin_p54.verbatim.och`](../texts/verbatim/kolmogorov_fomin_p54.verbatim.och)
- **Exit code:** `1`
- **First whole-file error:**
```text
<workspace>/ochevidnost/texts/verbatim/kolmogorov_fomin_p54.verbatim.och: lex error: line 24: unexpected character `=`
```

## Verbatim Kolmogorov–Fomin Ch. II § 1 pp. 54–56 (`pdftotext`)

- **Input file:** [`texts/verbatim/kolmogorov_fomin_ch2_s1_pp54_56.verbatim.txt`](../texts/verbatim/kolmogorov_fomin_ch2_s1_pp54_56.verbatim.txt)
- **Exit code:** `1`
- **First whole-file error:**
```text
<workspace>/ochevidnost/texts/verbatim/kolmogorov_fomin_ch2_s1_pp54_56.verbatim.txt: lex error: line 1: unexpected character ``
```

## Verbatim Kolmogorov–Fomin Ch. I § 1 pp. 17–20 (`pdftotext`)

- **Input file:** [`texts/verbatim/kolmogorov_fomin_ch1_s1_pp17_20.verbatim.txt`](../texts/verbatim/kolmogorov_fomin_ch1_s1_pp17_20.verbatim.txt)
- **Exit code:** `1`
- **First whole-file error:**
```text
<workspace>/ochevidnost/texts/verbatim/kolmogorov_fomin_ch1_s1_pp17_20.verbatim.txt: lex error: line 1: unexpected character ``
```

## Paragraph-by-Paragraph Failure Map Across Verbatim Ch. II § 1 (pp. 54–56) and Ch. I § 1 (pp. 17–19)

### Ch. II § 1 (p. 54 clean verbatim)

1. **`[FAILED]`** `ГЛАВА II МЕТРИЧЕСКИЕ И ТОПОЛОГИЧЕСКИЕ ПРОСТРАНСТВА...`
   - Diagnostic: `/tmp/och_para_probe.och: parse error: line 1: definiendum `ГЛАВА` before `называется` must be in Instrumental case (got nom)`
2. **`[FAILED]`** `§ 1. Понятие метрического пространства...`
   - Diagnostic: `/tmp/och_para_probe.och: parse error: line 1: expected `называется` after Instrumental definiendum `§``
3. **`[FAILED]`** `1. Определение и основные примеры. Одной из важных операций анализа является предельный переход. В основе этой...`
   - Diagnostic: `/tmp/och_para_probe.och: parse error: line 1: expected `называется` after Instrumental definiendum `1``
4. **`[FAILED]`** `Определение. Метрическим пространством называется пара (X, ρ), состоящая      из некоторого множества (простра...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 5: unexpected character `=``
5. **`[FAILED]`** `Само метрическое пространство, т. е. пару (X, ρ), мы будем обозначать,      как правило, одной буквой:        ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 3: unexpected character `=``
6. **`[FAILED]`** `В случаях, когда недоразумения исключены, мы будем зачастую обозначать      метрическое пространство тем же си...`
   - Diagnostic: `/tmp/och_para_probe.och: parse error: line 2: expected Russian noun phrase, found Some(QuoteOpen(2))`
7. **`[FAILED]`** `Приведем примеры метрических пространств. Некоторые из этих пространств играют в анализе весьма важную роль....`
   - Diagnostic: `/tmp/och_para_probe.och: parse error: line 1: expected `называется` after Instrumental definiendum `приведем``

### Ch. II § 1 (pp. 54–56 raw PDF text)

1. **`[FAILED]`** `           Ǳ                         Ǳ  ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
2. **`[FAILED]`** `Ǳ         Ü ½º...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
3. **`[FAILED]`** `½º      !  !º                                      ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
4. **`[FAILED]`** `   Ǳ                                                                     ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
5. **`[FAILED]`** `                ,                      !  ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
6. **`[FAILED]`** `"          Ê                       ½     !                     ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
7. **`[FAILED]`** `                                                                               ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
8. **`[FAILED]`** `                                                                                                          ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
9. **`[FAILED]`** `                                                                                                         ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
10. **`[FAILED]`** `                              ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
11. **`[FAILED]`** `                                                                                              ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
12. **`[FAILED]`** `                                                                       ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
13. **`[FAILED]`** `        Ê                                              ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
14. **`[FAILED]`** `                                 ½                                ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
15. **`[FAILED]`** `    Ê½                    Ê   Ǳ      ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
16. **`[FAILED]`** `                              ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
17. **`[FAILED]`** `$           %                                            ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unclosed `$` math span`
18. **`[FAILED]`** `                                     ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
19. **`[FAILED]`** `                                                                                            ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
20. **`[FAILED]`** `#   !       #      $                   ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 2: unexpected character ```
21. **`[FAILED]`** `                                                                            ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
22. **`[FAILED]`** `                                                          ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
23. **`[FAILED]`** `                                                                   ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
24. **`[FAILED]`** `     #'  #                           ½                                         ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```

### Ch. I § 1 (pp. 17–20 raw PDF text)

1. **`[FAILED]`** `                                     ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
2. **`[FAILED]`** `Ü ½º         Ǳ    º   !  "          ½º             #  "$º       ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
3. **`[FAILED]`** `                                                                          ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
4. **`[FAILED]`** `                                                 ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
5. **`[FAILED]`** `                                             ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
6. **`[FAILED]`** `         !                                    ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
7. **`[FAILED]`** `       "       #                                                    ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
8. **`[FAILED]`** `                                                                           ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
9. **`[FAILED]`** ` "  # "                                                                 ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
10. **`[FAILED]`** `  !     #  $                                                                  ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
11. **`[FAILED]`** `...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
12. **`[FAILED]`** `          "                            ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
13. **`[FAILED]`** `          "                                                                                  ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
14. **`[FAILED]`** `...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
15. **`[FAILED]`** `                            %           ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
16. **`[FAILED]`** `                                                                                ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
17. **`[FAILED]`** `           ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
18. **`[FAILED]`** `                    &                             ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
19. **`[FAILED]`** `     !                                                                               ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
20. **`[FAILED]`** `       "             $  #                                                    ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
21. **`[FAILED]`** ` !                                                                             ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
22. **`[FAILED]`** `'                                       ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character `'``
23. **`[FAILED]`** `                                                                                   ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
24. **`[FAILED]`** ` Ǳ   #                                          ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
25. **`[FAILED]`** `           (!                                                                     ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
26. **`[FAILED]`** `    Ǳ                                                                      ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
27. **`[FAILED]`** `        !                                                                            ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
28. **`[FAILED]`** `                       º Áº             ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
29. **`[FAILED]`** `¾º      º Ǳ                                      ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
30. **`[FAILED]`** `                                                              ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
31. **`[FAILED]`** `               %                             ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
32. **`[FAILED]`** `                                 ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
33. **`[FAILED]`** `"                                        ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character `"``
34. **`[FAILED]`** `+                                         ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character `+``
35. **`[FAILED]`** `)                                             ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
36. **`[FAILED]`** `                                                            Ë   Ì       ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
37. **`[FAILED]`** `Ǳ                       Ǳ      Ë «  !        "    Ë      «...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```
38. **`[FAILED]`** `$        Ì «                                                              «             ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unclosed `$` math span`
39. **`[FAILED]`** ` ¾º              º                                ½º    º          ...`
   - Diagnostic: `/tmp/och_para_probe.och: lex error: line 1: unexpected character ```

