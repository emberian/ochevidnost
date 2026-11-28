# From `04-claude-sf-and-untouched`

Collected 2026-11-27. See the note in README.md on what is reliable here.

### 36. The Kourovka Notebook has unverified AI solutions in it right now
The Soviet-founded list of unsolved problems in group theory, published since 1965.
- **Source.** arXiv:1401.0300, abstract of the 21st edition (v50, revised 2026-11-02): "Problems with ♯ have AI-proposed solutions that are not yet confirmed by mathematicians and should be regarded as unsolved. Anyone interested is invited to look into such an AI solution and either confirm it or refute."
- **Why not then.** Until this year there was nothing to confirm.
- **What changed.** The editors are asking in public for exactly the service a proof assistant provides.
- **The crack.** Take every ♯ problem, formalise the statement in Lean against Mathlib's group theory, and either produce a kernel-checked proof or a located gap. Then the rest of the Notebook, and its siblings: the Dniester Notebook (rings), the Sverdlovsk Notebook (semigroups), the Scottish Book. The check is the kernel; the deliverable is a letter to Khukhro and Mazurov with a repository.
- **Opens.** A standing verification desk for a whole field, and a reading course in the Soviet algebra school with the exercises marked.

---

### 48. Glushkov's Evidence Algorithm
A proof assistant programme from Kiev, begun in the early 1960s: check mathematical texts written in a formal fragment of natural Russian, with the machine filling the gaps a reader would call obvious.
- **Source.** Lyaletski and Verchinine, arXiv:1005.4447 (2010): "The first public presentation of the system in question was made at the All-Union symposium "Artificial intelligence and automated research in Mathematics" (Kiev, Ukraine, 28-30 November 1978). It worked!" And: "Of course, a lot of functionality of the previous implementation has not been transferred into the new system."
- **Why not then.** ES-series mainframes, then 1991. The English successor, ForTheL/SAD, survives as Naproche inside Isabelle; the Russian-language system did not.
- **The crack.** The Evidence Algorithm finished: a controlled mathematical Russian that elaborates to Lean, with the "obviousness" prover Glushkov wanted supplied by current automation. Then feed it the Soviet textbooks sentence by sentence (Kolmogorov and Fomin, Shafarevich, Arnold's ODE, the Kvant library). The check: a chapter of a real Russian text accepted with no edits beyond markup.
- **Opens.** Reading Soviet mathematics with a machine that stops at every gap. A Russian-learning app whose reading material is proofs.

---

### 49. Arnold's Problems
- **Source.** mathoverflow.net/questions/46866#answer-46867 (2010-11-21): "It was posed by V.I. Arnold at his seminar in 1956. It appears as the very first problem in "Arnold's Problems": Is it possible to increase the perimeter of a rectangle by a sequence of foldings and unfoldings?"
- **Why not then.** The book collects the problems Arnold set his Moscow seminar every semester from 1956 to 2003, with comments on which were solved. Many were never attacked because the seminar dispersed.
- **The crack.** The whole book as a formal problem list: each statement formalised (Arnold's are often deliberately vague, so the formalisation is half the mathematics), status researched, and a swarm set on the open ones with numerical experiment first, since that was Arnold's own method. The check: statements reviewed against the commentary, proofs by kernel.
- **Opens.** The research agenda of the best problem-poser of the century, turned into a board.

---

### 50. The Russian constructive school as its own universe
- **Source.** mathoverflow.net/questions/30643#answer-30982 (2010-07-08): "The important two here are Markov's (russian) tradition, where it is assumed that all functions are computable. The other is Bishop's tradition".
- **Why not then.** Markov, Shanin, Tseitin and Kushner's analysis, where every real function is continuous and there are bounded monotone sequences with no limit, is largely untranslated and was abandoned when its authors died or emigrated.
- **The crack.** A Lean universe with Church's thesis and Markov's principle as axioms (synthetic computability), and Kushner's *Lectures on Constructive Mathematical Analysis* formalised in it. Its theorems are simultaneously statements about programs. The check: the Specker sequence and Tseitin's continuity theorem as kernel-checked results, then extraction of the witnessing programs.
- **Opens.** Analysis in which every existence proof runs. A natural logic for the Lean-to-hardware pipeline.
