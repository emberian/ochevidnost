# From `41-claude-soviet`

Collected 2026-11-27. See the note in README.md on what is reliable here.

### 1. Алгоритм очевидности: a proof checker whose "obvious step" grows until it matches the journals
**What.** Glushkov's 1970 programme: mathematical texts written in a language close to the published one, with a machine that confirms each step is "evident", and an evidence engine that is extended block by block for ever. It produced SAD and ForTheL (the ancestor of Naproche) and then stopped at textbook-fragment scale.
**Source.** nevidal.org/manifest.ru.html (quoting Glushkov, «Кибернетика» №2, 1970; page last modified 8 Oct 2007): «Для практических применений алгоритма очевидности важное значение имеет достижение такого уровня его развития, при котором средняя длина доказательства (вместе с построением опровергающих примеров) сравняется со средней длиной доказательств, необходимых в учебниках и монографиях, а потом - и в специальных статьях.» [For practical use the Evidence Algorithm must reach the level where the average length of a proof (together with the construction of refuting examples) equals the average proof length in textbooks and monographs, and then in research papers.]
**Why not then.** The "obvious step" was a resolution prover with a 1970s reasoner behind it; the "information environment" (the library of concepts) was to be written by a Kiev laboratory of a dozen people.
**What changed.** Mathlib is the information environment. Language models can serve as the evidence engine with a kernel behind them, which is exactly Glushkov's split: the step must be *confirmed*, not trusted.
**A crack.** A ForTheL-class controlled Russian and English whose every sentence elaborates to a Lean goal, where "evident" is a budgeted tactic portfolio plus a model-proposed term the kernel checks, and where a failed step returns Glushkov's other half: a constructed refuting example. The object at the end is a typeset monograph chapter (say, Kurosh's group theory, which Glushkov himself would have picked) that compiles. The machine tells you it works because the kernel accepts the whole chapter with no step longer than the printed one.
**Opens.** Mathematics written once, in the register people read, and checked. The definition of "evident" becomes a measured, versioned quantity that rises every year, which was the point of the name.

---

### 36. The Novikov–Adian theorem, checked
**What.** The negative solution of the bounded Burnside problem: free Burnside groups of odd exponent n ≥ 665 are infinite. The proof is a simultaneous induction on a rank parameter over a web of several hundred interlocking statements, filling Adian's 1975 monograph. It is among the longest proofs in algebra that is cited constantly and has been read line by line by very few. Adian announced n ≥ 101 in 2015; the full text has not appeared.
**Source.** ru.wikipedia.org, «Проблема Бёрнсайда»: «В 1968 году Новиков и Адян предложили отрицательное решение задачи с ограниченной экспонентой для всех нечётных экспонент больше 4381. В 1975 году Адян усовершенствовал метод и дал отрицательное решение… для всех нечётных экспонент больше 665.» [In 1968 Novikov and Adian gave a negative solution for all odd exponents above 4381. In 1975 Adian improved the method and gave a negative solution for all odd exponents above 665.] Adian's own survey: mathnet.ru (spm2.pdf), «Теорема 3. При нечетных n ⩾ 665 свободная бернсайдова груп[па]…».
**Why not then.** The proof's structure (one giant mutual induction, with numerical parameters tuned so that all inequalities close) defeats human refereeing and rewards a machine.
**What changed.** Lean has the group theory; a swarm can hold a five-hundred-lemma mutual induction in a way a referee cannot.
**A crack.** Formalise Adian's monograph as written, keeping his parameter system symbolic, so that the kernel accepts the induction for n ≥ 665 and then the formal object answers the open question mechanically: which inequalities among the parameters are actually needed, and what is the least odd n for which they are jointly satisfiable? If the answer is 101 or lower, Adian's unpublished claim is confirmed or beaten by constraint solving over a checked proof.
**Opens.** A method for giant inductive proofs in combinatorial group theory (Ol'shanskii's, Ivanov's even-exponent proof, Lysënok's), all of which have the same shape and the same unread status.

---

### 37. The notebooks as one formal object: Kourovka, Dniester, Sverdlovsk
**What.** Three Soviet traditions of open-problem books kept alive for sixty years: the Kourovka Notebook (groups, from 1965), the Dniester Notebook (rings and modules, from 1969) and the Sverdlovsk Notebook (semigroups, from 1969). A first-wave catalogue (04, find 36) covered the Kourovka editors' request to check machine-proposed solutions; this find is the other two, and the three together.
**Source.** Preface to the Kourovka Notebook, 21st issue (arxiv.org/abs/1401.0296, 2026 revision): "The idea of publishing a collection of unsolved problems in group theory was proposed by M. I. Kargapolov (1928–1976) at the Problem Day of the First All–Union (All–USSR) Symposium on Group Theory which took place in Kourovka, a small village near Sverdlovsk, on February, 16, 1965."
**Why not then.** The Dniester and Sverdlovsk notebooks never got the Kourovka's international upkeep; the Sverdlovsk one stopped at its third edition (1989) and much of it exists only in Russian.
**What changed.** Translation is free; statements can be formalised; ring- and semigroup-theoretic questions are often finitely presented and so open to search (Knuth–Bendix, Gröbner–Shirshov bases, itself a Novosibirsk invention, and finite model finders).
**A crack.** All three notebooks as a single Lean file of statements with status, each open problem tagged by what kind of object would settle it (a finite counterexample, an identity, a decidability proof), and the finite-witness class attacked by search with certificates. For semigroups especially, small counterexamples are plausible and nobody has looked with modern machines.
**Opens.** The Sverdlovsk and Dniester traditions rejoin the literature; a standing machine-readable frontier for three areas of algebra.

---

### 39. Medvedev's logic of finite problems
**What.** Kolmogorov read intuitionistic logic as a calculus of problems (1932). Yuri Medvedev (1962) made it exact: the logic of finite problems. It is a superintuitionistic logic with a simple semantic definition, known not to be finitely axiomatisable, and whether it is recursively axiomatisable, equivalently decidable, has been open for sixty years.
**Source.** It is a standing topic in the Moscow curriculum, e.g. the MSU course «Конструктивная логика» (istina.msu.ru/courses/7991261/): «Финитная общезначимость. Логика Медведева.» [Finite validity. Medvedev's logic.] The open status is as stated in the standard literature (Chagrov and Zakharyaschev); I did not retrieve a Russian page stating it in one sentence.
**Why not then.** No handle: the frames are Boolean cubes without top, growing exponentially.
**What changed.** SAT and QBF solving over those frames is cheap up to sizes nobody tried in the 1970s; candidate axiom schemes can be generated and tested by machine; proof assistants can carry the completeness arguments.
**A crack.** Compute the logic's fragment in n variables for n as large as hardware allows, by exhaustive frame checking with certificates; mine the results for an axiom scheme; attempt completeness for the conjectured axiomatisation in Lean. A positive answer is a theorem; a structured negative finding (the fragment sequence shows no stabilisation of a specific kind) is a publishable map.
**Opens.** A sixty-year-old question in Kolmogorov's own interpretation of logic; methods for other semantically defined logics with unknown axiomatisation.

---

### 41. Shanin's алгорифм выявления конструктивной задачи, and the first machine search for natural proofs
**What.** Nikolai Shanin's Leningrad group did two things nobody else did in the 1960s. They defined an algorithm that takes any arithmetical statement and exposes the constructive task hidden in it. And in 1963–65 they built a program that searched for *natural-deduction* proofs readable by people, at a time when everyone else was heading for resolution.
**Source.** Survey "Современная символическая логика…" (fikio.ru/?p=3704): «Развивая свои идеи в области конструктивной семантики, Шанин построил алгорифм выявления конструктивной задачи, который образовал основу одной из самых…» [Developing his ideas in constructive semantics, Shanin built the algorithm for exposing the constructive task, which formed the basis of one of the most…].
**Why not then.** The group's machine time was a Ural-4; Shanin's later finitary rebuilding of analysis was done by hand into his nineties.
**What changed.** Program extraction is routine; a proof assistant can take a classical statement and return its constructive content mechanically.
**A crack.** Shanin's algorithm as a Lean metaprogram: for any Mathlib theorem, output the constructive task it conceals (what must be computed from what) and classify the library by whether the present proof actually solves that task. The result is a map of Mathlib's constructive content, in the Leningrad sense, which is finer than "uses `Classical.choice` or not".
**Opens.** Markov-school constructive analysis (Kushner, Tseitin, Zaslavsky) becomes a lens on existing formal mathematics instead of a separate library that has to be rebuilt.

---

### 42. Maslov's theory of deductive systems as a theory of everything that searches
**What.** Sergei Maslov, inventor of the inverse method (1964), wrote one short book before his death in a car crash in 1982: deductive systems (calculi) as the common model of proof search, biological evolution, economic exchange and the two hemispheres of the brain, with a taxonomy of calculi and of search strategies in them.
**Source.** Маслов С. Ю., «Теория дедуктивных систем и её применения», М.: Радио и связь, 1986, 133 с.; it is in the reference list of Pospelov's «Моделирование рассуждений» (raai.robofob.ru/about/persons/pospelov/pages/modras.pdf), which is how it survived in Soviet AI. I have only the bibliographic line verbatim; the book itself needs to be read (seam).
**Why not then.** Posthumous, 133 pages, samizdat-adjacent author (he edited the unofficial journal «Сумма»).
**What changed.** The inverse method is inside every modern saturation prover; the *general* theory (when is forward search in a calculus better than backward, as a property of the calculus) was never mechanised.
**A crack.** Maslov's taxonomy implemented: a framework in which a calculus is data, and forward, backward and mixed strategies are derived from it with proved completeness, so that "which direction to search" is computed from the rules. Then his biological and economic examples re-run as calculi.
**Opens.** Proof search strategy selection with a theory under it; a recovered Leningrad view of search that predates and differs from the Stanford one.

---

### 46. Семантическое программирование (Goncharov, Ershov, Sviridenko)
**What.** A 1980s Novosibirsk proposal from the model-theory school: a program *is* a Σ-formula over a hereditarily finite list superstructure; executing it is checking truth in a model; the logic's restricted quantifiers are exactly the terminating loops. Specification and program coincide.
**Source.** Presentation "Семантическое моделирование и искусственный интеллект" (ai-cluster.github.io/Pres/cm_i_ai.pdf): the concept was «…выдвинутой в 80-х годах прошлого столетия (авторы в то время использовали термин «семантическое программирование») сотрудниками ИМ СО РАН академиками РАН С.С.Гончаровым, Ю.Л.Ершовым и д.ф.-м.н. Свириденко Д.И.» [put forward in the 1980s (the authors then used the term "semantic programming") by Goncharov, Yu. L. Ershov and Sviridenko of the Institute of Mathematics].
**Why not then.** No implementation worth the name; Prolog took the niche.
**What changed.** The Δ0 fragment with bounded quantifiers is total and polynomial under mild conditions (recent Goncharov–Sviridenko papers), which is exactly what smart-contract languages want and do not have.
**A crack.** A contract language whose programs are Δ0 formulas with a proved cost bound read off the syntax, compiled to an on-chain VM and to an arithmetic circuit. The specific connection: function markets with Lean proofs need a term language whose termination and cost are syntactic; this is one, with forty years of model theory behind it.
**Opens.** Programs that are their own specifications in a logic with decidable cost; a route from the Maltsev school to verified finance.

---

### 47. ПРИЗ and УТОПИСТ: programs synthesised from a statement of what is given and what is wanted
**What.** Enn Tyugu's Tallinn systems (from 1968 into the 1980s, on Minsk and ES machines): the user describes a computational model (objects and relations among their attributes) and states "from x, y compute z"; the system proves the existence of a solution in a fragment of intuitionistic propositional logic and extracts the program from the proof. It ran in production for engineering calculations.
**Source.** Э. Х. Тыугу, «Структурный синтез программ» (iis.nsk.su/files/2_04_tyugu.pdf, from the 1979 Urgench symposium "Algorithms in Modern Mathematics and its Applications" organised by Ershov and Knuth): «Описывается метод построения доказательства существования решения задачи и вывод из такого [доказательства программы]…» [A method is described for constructing a proof of the existence of a solution to a problem and deriving from such (a proof the program)…].
**Why not then.** It was real, and local; the proofs-as-programs community in the West barely knew a deployed system existed.
**What changed.** The same idea at higher logical strength is now the daily practice of dependent types, but nobody ships Tyugu's user experience: an engineer declares a model, asks a question, gets a program.
**A crack.** Structural synthesis over a library of proved components: the computational model is a set of Lean lemmas with computational content, the question is a goal, and the synthesiser's search is Tyugu's (linear-time for his fragment) with the kernel checking the result. An engineering-calculation notebook where every derived quantity carries its derivation.
**Opens.** Program synthesis for people who do not program, with a 1970s proof of concept and a modern guarantee.

---

### 56. Mel'čuk's Толково-комбинаторный словарь
**What.** The Meaning–Text model says a language is a dictionary of a new kind: each lexeme with a formal definition and a complete table of *lexical functions* (how the language says "very", "begin", "cause", "the one who does" for this particular word). With it, paraphrase and translation become computation. The Moscow group produced fragments; Mel'čuk was dismissed in 1976 and emigrated; the Russian dictionary came out in Vienna in 1984 with a few hundred entries.
**Source.** ru.wikipedia.org, «Толково-комбинаторный словарь»: «Отдельные фрагменты толково-комбинаторного словаря русского языка были созданы группой лингвистов под руководством И. А. Мельчука в 1960—1970-е гг., и опубликованы в 1984 г. в Вене.» [Separate fragments of the explanatory combinatorial dictionary of Russian were created by a group of linguists under I. A. Mel'čuk in the 1960s–70s and published in Vienna in 1984.] The 2016 reissue (lrc-press.ru) says the first edition was «осуществлен[о] малым тиражом и ставше[е] недоступны[м]».
**Why not then.** Each entry takes an expert days. A full dictionary is a hundred thousand entries.
**What changed.** This is the purest case in this catalogue of a programme stopped by labour alone, and the labour is now available. A language model knows that one "принимает решение" and "оказывает помощь"; it has never been asked to write it down in Mel'čuk's formalism for every word.
**A crack.** The complete ТКС of Russian: every lexeme, every lexical function, every government pattern, generated by swarm, each entry checked against corpus attestations and against the formal constraints of the theory (definitions must decompose without circularity, a property a machine can verify over the whole dictionary). The owner's Russian-learning app is the first consumer: collocation is exactly what learners lack and what no existing dictionary gives systematically.
**Opens.** The Meaning–Text model finally testable as a whole; the first complete collocational dictionary of any language.
