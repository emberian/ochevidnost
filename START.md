# Start

## The first hard problem

Fix the controlled language on one real page: take the first page of a chapter of Колмогоров–Фомин, write down every sentence form it uses, and decide for each how a Russian noun phrase in a given case binds to a Lean term. Read ForTheL/SAD and Naproche first; they are the working ancestors.

## Starting notes

Controlled mathematical Russian that elaborates to Lean, then fed real texts.

**From the catalogues:** `crawl/04` finds 36 (Kourovka), 48 (Evidence Algorithm), 49 (Arnold's Problems), 50
(Markov–Shanin–Kushner constructive analysis); `crawl/03` find 9 (MIR), trail on the Russian inverse-problems
bookshelf; `crawl/41` and `crawl/61` when they land.

**On this machine:** `~/dev/rufren/apple/Drussky/Goal/RussianLemmatizer.swift`, `Morphology/Morphology.swift`,
`Grammar/Paradigms.swift`, `Pronunciation/RussianG2P.swift`, `Resources/library-stress.json`, and a 177 KB
`math.json` track of Russian for mathematics. Swift, so the morphology has to be ported or called.

**Ancestors to read first:** Lyaletski and Verchinine's retrospective (arXiv 1005.4447); ForTheL and SAD;
Naproche inside Isabelle, which is the working English descendant.

**First hard problem:** the controlled language. Which constructions of Russian mathematical prose are in, how
a noun phrase in a given case binds to a Lean term, and what "obvious" means: the gap the reader is expected
to fill and the automation that fills it.

**First texts:** a chapter of Kolmogorov and Fomin; the statements (not proofs) of the Kourovka ♯ problems,
whose editors ask in arXiv 1401.0300 for confirmation or refutation; the first pages of Arnold's Problems.

**Added from `crawl/41-claude-soviet.md` (69 finds, Russian sources quoted in Russian):** find 1 has Glushkov's
own 1970 criterion (the evidence engine is good enough when average proof length matches textbooks, then
monographs, then papers), from nevidal.org's manifesto page. Neighbours worth a look from this terminal: 56
(Mel'čuk's explanatory combinatorial dictionary: lexical functions for every Russian word, a few hundred
entries published in Vienna in 1984, stopped by labour alone); 36 (Novikov–Adian checked, and Adian's
unpublished n ≥ 101); 37 (Kourovka, Dniester and Sverdlovsk notebooks as one formal object); 39–42 (Medvedev's
logic of finite problems, Esenin-Volpin's feasible numbers, Shanin's algorithm, Maslov); 46–47 (semantic
programming; ПРИЗ and УТОПИСТ).
