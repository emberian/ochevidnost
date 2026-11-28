# The Glushkov frontier in Kolmogorov–Fomin, II § 1

*The masks below are those of the first engine (`Engine.lean`, frozen). Its rules were written beside these pages; for pages it had not seen, and for the second engine, see [frontier-heldout.md](frontier-heldout.md). The run log now prints two masks per probe; the comparison script at the end reads the first.*

Read the Russian from top to bottom. After each passage, the margin gives the outcome on its actual Lean obligations. Numbers in the four positions mean that depth closed the goal. A dash means that the search exhausted that depth. For example, `--23` means rungs 0 and 1 refused and both 2 and 3 produced proofs. Expand a refusal to see Lean’s local context and target.

Rung 0 tries logic, congruence and extensionality. Rung 1 opens one document-local definition layer and splits cases. Rung 2 adds structural rules for sums and finite suprema and bounded first-order search. Rung 3 adds ordered real arithmetic, absolute values and square roots.

The two columns use the same goal. The second adds the steps named in the row. Where the authors supply no steps the contexts coincide, and both columns report the same four calls. An editorial proof after a refusal permits us to check the next sentence. It never changes the earlier result. Headings, notation and qualitative remarks have no proof obligation. The source includes the five printed pages through the middle of the Hölder argument. [Transcription](../texts/kolmogorov_fomin_ch2_s1_verbatim.och) · [Deviations and page-image checks](../texts/kolmogorov_fomin_ch2_s1_verbatim.deviations.md) · [Executable text companion](../lean/Ochevidnost/KolmogorovFominCh2S1Frontier.lean)

## 54 · A space, its points and its three axioms

<blockquote lang="ru">
ГЛАВА II<br>
МЕТРИЧЕСКИЕ И ТОПОЛОГИЧЕСКИЕ ПРОСТРАНСТВА<br>
<br>
§ 1. Понятие метрического пространства<br>
<br>
1. Определение и основные примеры.<br>
Одной из важных операций анализа является предельный переход.<br>
В основе этой операции лежит тот факт, что на числовой прямой определено расстояние от одной точки до другой.<br>
Многие фундаментальные факты анализа не связаны с алгебраической природой действительных чисел (т. е. с тем, что они образуют поле), а опираются лишь на понятие расстояния.<br>
Обобщая представление о действительных числах как о множестве, в котором введено расстояние между элементами, мы приходим к понятию метрического пространства — одному из важнейших понятий современной математики.<br>
Ниже мы изложим основные факты теории метрических пространств и их обобщения — топологических пространств.<br>
Результаты этой главы существенны для всего дальнейшего изложения.
</blockquote>

The headings and six opening sentences introduce limits and explain the chapter’s purpose.

<blockquote lang="ru">
Определение. Метрическим пространством называется пара (X, ρ), состоящая из некоторого множества (пространства) X элементов (точек) и расстояния, т. е. однозначной, неотрицательной, действительной функции ρ(x, y), определенной для любых x и y из X и подчиненной следующим трем аксиомам:<br>
1) ρ(x, y) = 0 тогда и только тогда, когда x = y,<br>
2) ρ(x, y) = ρ(y, x) (аксиома симметрии),<br>
3) ρ(x, z) ⩽ ρ(x, y) + ρ(y, z) (аксиома треугольника).
</blockquote>

The definition introduces a carrier, a total real-valued binary function and four obligations. The adjective «неотрицательной» supplies the first. The numbered clauses supply the other three. The projections of `KolmogorovMetricOn X` have these four types, checked explicitly in Lean. Axioms in a definition are stipulated.

<blockquote lang="ru">
Само метрическое пространство, т. е. пару (X, ρ), мы будем обозначать, как правило, одной буквой:<br>
R = (X, ρ).<br>
<br>
В случаях, когда недоразумения исключены, мы будем зачастую обозначать метрическое пространство тем же символом, что и сам «запас точек» X.<br>
<br>
Приведем примеры метрических пространств. Некоторые из этих пространств играют в анализе весьма важную роль.
</blockquote>

The pair is a dependent record `R` with carrier `R.X` and metric data on that carrier. A checked coercion permits `(x : R)` where an element of `R.X` is required. The final two sentences introduce the examples.

**Two editorial consequences.** Delete nonnegativity from the premises. Apply (1) to `x,x`, (3) to `x,y,x` and (2) to `y,x`. This gives `0 = ρ x x ≤ ρ x y + ρ x y`. Separately, `KolmogorovMetricOn.equivMathlib X` converts the structure in both directions, retaining the distance, and proves both inverse laws. These two consequences belong to the formalization.

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Nonnegativity from axioms 1–3, then with those three instances | <code title="p54.nonneg.bare">----</code> | <code title="p54.nonneg.expanded">---3</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`p54.nonneg.bare`

```lean
X : Type u_1
ρ : X → X → ℝ
h₁ : ∀ (x y : X), ρ x y = 0 ↔ x = y
h₂ : ∀ (x y : X), ρ x y = ρ y x
h₃ : ∀ (x y z : X), ρ x z ≤ ρ x y + ρ y z
x y : X
⊢ 0 ≤ ρ x y
```

</details>

## 55 · Isolated points and the real line

<blockquote lang="ru">
1. Положив для элементов произвольного множества<br>
ρ(x, y) = ⎧ 0, если x = y,<br>
          ⎩ 1, если x ≠ y,<br>
мы получим, очевидно, метрическое пространство. Его можно назвать пространством изолированных точек.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Nonnegativity | <code title="p55.ex1.nonneg">---3</code> | <code title="p55.ex1.nonneg">---3</code> |
| 1. Identity of indiscernibles | <code title="p55.ex1.1">----</code> | <code title="p55.ex1.1">----</code> |
| 2. Symmetry | <code title="p55.ex1.2">-123</code> | <code title="p55.ex1.2">-123</code> |
| 3. Triangle inequality | <code title="p55.ex1.3">---3</code> | <code title="p55.ex1.3">---3</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`p55.ex1.1`

```lean
X : Type u_1
x y : X
⊢ isolatedDistance x y = 0 ↔ x = y
```

</details>

The last sentence names the construction. Its Lean value `isolatedPoints X` works for an arbitrary carrier, including an empty one.

<blockquote lang="ru">
2. Множество действительных чисел с расстоянием<br>
ρ(x, y) = |x − y|<br>
образует метрическое пространство ℝ¹.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Nonnegativity | <code title="p55.ex2.nonneg">---3</code> | <code title="p55.ex2.nonneg">---3</code> |
| 1. Identity of indiscernibles | <code title="p55.ex2.1">---3</code> | <code title="p55.ex2.1">---3</code> |
| 2. Symmetry | <code title="p55.ex2.2">---3</code> | <code title="p55.ex2.2">---3</code> |
| 3. Triangle inequality | <code title="p55.ex2.3">---3</code> | <code title="p55.ex2.3">---3</code> |

## 55 · The Euclidean metric and the word «сразу»

In the Lean goals below, S₂(a) denotes ∑ aₖ², S₊(a,b) denotes ∑ (aₖ+bₖ)², and Sₓ(a,b) denotes ∑ aₖbₖ. All three sums range over `Fin n`, including the empty case.

<blockquote lang="ru">
3. Множество упорядоченных групп из n действительных чисел x = (x_1, …, x_n) с расстоянием<br>
ρ(x, y) = √(∑_{k=1}^n (y_k − x_k)²)   (1)<br>
называется n-мерным арифметическим евклидовым пространством ℝⁿ. Справедливость аксиом 1) и 2) для ℝⁿ очевидна. Покажем, что в ℝⁿ выполнена и аксиома треугольника.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Unpacking the distance (1) | <code title="55.3.formula">0123</code> | <code title="55.3.formula">0123</code> |
| Radicand ≥ 0 | <code title="55.3.radicand">---3</code> | <code title="55.3.radicand">---3</code> |
| Distance ≥ 0 | <code title="55.3.nonneg">---3</code> | <code title="55.3.nonneg">---3</code> |
| Axiom 1 | <code title="55.3.zero">---3</code> | <code title="55.3.zero">---3</code> |
| Axiom 2 | <code title="55.3.symm">---3</code> | <code title="55.3.symm">---3</code> |

Both halves of «аксиом 1) и 2) … очевидна» close at depth 3: scalar simplification discharges `0 ≤ ∑ (y_k − x_k)²` via positivity inside `Real.sqrt_eq_zero` and `Finset.sum_eq_zero_iff_of_nonneg` plus function extensionality, while symmetry reduces coordinate by coordinate.

<blockquote lang="ru">
Пусть<br>
x = (x_1, …, x_n),   y = (y_1, …, y_n),   z = (z_1, …, z_n);<br>
тогда аксиома треугольника записывается в виде<br>
√(∑_{k=1}^n (z_k − x_k)²) ⩽ √(∑_{k=1}^n (y_k − x_k)²) + √(∑_{k=1}^n (z_k − y_k)²).   (2)<br>
Полагая y_k − x_k = a_k, z_k − y_k = b_k, получаем z_k − x_k = a_k + b_k, а неравенство (2) принимает при этом вид<br>
√(∑_{k=1}^n (a_k + b_k)²) ⩽ √(∑_{k=1}^n a_k²) + √(∑_{k=1}^n b_k²).   (3)
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Writing the triangle as (2) is a definitional equivalence | <code title="55.2.formula">0123</code> | <code title="55.2.formula">0123</code> |
| Coordinate decomposition after the two local definitions | <code title="55.3.substitution">---3</code> | <code title="55.3.substitution">---3</code> |
| Equivalence of (2) and (3), then with the decomposition | <code title="55.3.rewrite.bare">----</code> | <code title="55.3.rewrite.book">-123</code> |
| Triangle with the named distance, then with (3) and the equivalence | <code title="55.2.triangle.bare">----</code> | <code title="55.2.triangle.book">-123</code> |
| Exactly the expanded radicals in (2), in those same contexts | <code title="55.2.expanded.bare">----</code> | <code title="55.2.expanded.book">-123</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`55.3.rewrite.bare`

```lean
n : ℕ
x y z : Fin n → ℝ
a : Fin n → ℝ := fun k => y k - x k
b : Fin n → ℝ := fun k => z k - y k
⊢ euclideanDist x z ≤ euclideanDist x y + euclideanDist y z ↔
    √(∑ k, (a k + b k) ^ 2) ≤ √(∑ k, a k ^ 2) + √(∑ k, b k ^ 2)
```

`55.2.triangle.bare`

```lean
n : ℕ
x y z : Fin n → ℝ
⊢ euclideanDist x z ≤ euclideanDist x y + euclideanDist y z
```

`55.2.expanded.bare`

```lean
n : ℕ
x y z : Fin n → ℝ
⊢ √(∑ k, (z k - x k) ^ 2) ≤ √(∑ k, (y k - x k) ^ 2) + √(∑ k, (z k - y k) ^ 2)
```

</details>

<blockquote lang="ru">
Но это неравенство сразу следует из известного неравенства Коши–Буняковского¹)<br>
(∑_{k=1}^n a_k b_k)² ⩽ ∑_{k=1}^n a_k² · ∑_{k=1}^n b_k².   (4)
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Prove (4), then cite the general theorem by name | <code title="55.4.bare">----</code> | <code title="55.4.named">-123</code> |
| Prove (4), then instantiate the citation at the two vectors | <code title="55.4.bare">----</code> | <code title="55.4.cited">0123</code> |
| Prove (3), then cite the general theorem by name | <code title="55.3.sumTriangle.bare">----</code> | <code title="55.3.sumTriangle.named">----</code> |
| Prove (3), then cite (4) at exactly these vectors | <code title="55.3.sumTriangle.bare">----</code> | <code title="55.3.sumTriangle.cited">----</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`55.4.bare`

```lean
n : ℕ
a b : Fin n → ℝ
⊢ (∑ k, a k * b k) ^ 2 ≤ (∑ k, a k ^ 2) * ∑ k, b k ^ 2
```

`55.3.sumTriangle.bare`

```lean
n : ℕ
a b : Fin n → ℝ
⊢ √(∑ k, (a k + b k) ^ 2) ≤ √(∑ k, a k ^ 2) + √(∑ k, b k ^ 2)
```

`55.3.sumTriangle.named`

```lean
n : ℕ
a b : Fin n → ℝ
⊢ √(∑ k, (a k + b k) ^ 2) ≤ √(∑ k, a k ^ 2) + √(∑ k, b k ^ 2)
```

`55.3.sumTriangle.cited`

```lean
n : ℕ
a b : Fin n → ℝ
⊢ √(∑ k, (a k + b k) ^ 2) ≤ √(∑ k, a k ^ 2) + √(∑ k, b k ^ 2)
```

</details>

<blockquote lang="ru">
¹) Неравенство Коши–Буняковского вытекает из тождества<br>
(∑_{k=1}^n a_k b_k)² = ∑_{k=1}^n a_k² · ∑_{k=1}^n b_k² − ½ ∑_{i=1}^n ∑_{j=1}^n (a_i b_j − b_i a_j)²,<br>
которое проверяется непосредственно.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Lagrange identity, «непосредственно» | <code title="55.fn.identity">----</code> | <code title="55.fn.identity">----</code> |
| (4), then with the footnote’s identity in context | <code title="55.4.bare">----</code> | <code title="55.4.footnote">----</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`55.fn.identity`

```lean
n : ℕ
a b : Fin n → ℝ
⊢ (∑ k, a k * b k) ^ 2 = (∑ k, a k ^ 2) * ∑ k, b k ^ 2 - 1 / 2 * ∑ i, ∑ j, (a i * b j - b i * a j) ^ 2
```

`55.4.bare`

```lean
n : ℕ
a b : Fin n → ℝ
⊢ (∑ k, a k * b k) ^ 2 ≤ (∑ k, a k ^ 2) * ∑ k, b k ^ 2
```

`55.4.footnote`

```lean
n : ℕ
a b : Fin n → ℝ
identity : (∑ k, a k * b k) ^ 2 = (∑ k, a k ^ 2) * ∑ k, b k ^ 2 - 1 / 2 * ∑ i, ∑ j, (a i * b j - b i * a j) ^ 2
⊢ (∑ k, a k * b k) ^ 2 ≤ (∑ k, a k ^ 2) * ∑ k, b k ^ 2
```

</details>

GPT-6.2 Astra supplied the editorial proof of the identity. Expanding a determinant square gives two separated products of squares and two cross products. Distribute the two finite sums, commute their indices to factor each product, and use the ring identity on the result. The footnote supplies the identity and omits those steps. Its implication for (4) uses the nonnegativity of every determinant square.

## 56 · What the square expansion contributes

<blockquote lang="ru">
Действительно, в силу этого неравенства имеем<br>
∑_{k=1}^n (a_k + b_k)² = ∑_{k=1}^n a_k² + 2 ∑_{k=1}^n a_k b_k + ∑_{k=1}^n b_k² ⩽<br>
⩽ ∑_{k=1}^n a_k² + 2 √(∑_{k=1}^n a_k² · ∑_{k=1}^n b_k²) + ∑_{k=1}^n b_k² = (√(∑_{k=1}^n a_k²) + √(∑_{k=1}^n b_k²))²;<br>
тем самым неравенство (3), а следовательно, и (2) доказаны.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| First equality, then with the citation | <code title="56.chain.expand.bare">---3</code> | <code title="56.chain.expand.book">---3</code> |
| Middle ≤, then with the preceding equality and (4) | <code title="56.chain.bound.bare">----</code> | <code title="56.chain.bound.book">---3</code> |
| Last equality, then with the preceding links and (4) | <code title="56.chain.square.bare">---3</code> | <code title="56.chain.square.book">---3</code> |
| Whole squared bound, then with (4) alone | <code title="56.chain.total.bare">----</code> | <code title="56.chain.total.cited">----</code> |
| Same bound, then with all three displayed links | <code title="56.chain.total.bare">----</code> | <code title="56.chain.total.book">-123</code> |
| (3), then with the squared bound established | <code title="55.3.sumTriangle.bare">----</code> | <code title="55.3.sumTriangle.book">---3</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`56.chain.bound.bare`

```lean
n : ℕ
a b : Fin n → ℝ
⊢ ∑ k, a k ^ 2 + 2 * ∑ k, a k * b k + ∑ k, b k ^ 2 ≤ ∑ k, a k ^ 2 + 2 * √((∑ k, a k ^ 2) * ∑ k, b k ^ 2) + ∑ k, b k ^ 2
```

`56.chain.total.bare`

```lean
n : ℕ
a b : Fin n → ℝ
⊢ ∑ k, (a k + b k) ^ 2 ≤ (√(∑ k, a k ^ 2) + √(∑ k, b k ^ 2)) ^ 2
```

`56.chain.total.cited`

```lean
n : ℕ
a b : Fin n → ℝ
⊢ ∑ k, (a k + b k) ^ 2 ≤ (√(∑ k, a k ^ 2) + √(∑ k, b k ^ 2)) ^ 2
```

`55.3.sumTriangle.bare`

```lean
n : ℕ
a b : Fin n → ℝ
⊢ √(∑ k, (a k + b k) ^ 2) ≤ √(∑ k, a k ^ 2) + √(∑ k, b k ^ 2)
```

</details>

**What «сразу следует» costs here.** All four depths leave (3) open with (4), even when the citation has already been instantiated at a,b. The first and last equalities of the p. 56 display close by finite-sum and scalar algebra. The middle inequality is the step that uses (4). Rung 3 obtains the bound on the cross term by the scalar square-root order law. With all three links, rung 1 composes the squared bound, then rung 3 takes its square root to prove (3). The coordinate substitution matters separately. Rung 3 proves zₖ−xₖ=aₖ+bₖ by ring normalization. Rung 1 then rewrites (2) into (3). Without that coordinate identity the rewrite itself is refused.

## 56 · Two more metrics on the same points

<blockquote lang="ru">
4. Рассмотрим то же самое множество упорядоченных групп из n действительных чисел x = (x_1, …, x_n), но расстояние определим в нем формулой<br>
ρ₁(x, y) = ∑_{k=1}^n |x_k − y_k|.   (5)<br>
Справедливость аксиом 1)–3) здесь очевидна. Обозначим это метрическое пространство символом ℝ₁ⁿ.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Nonnegativity | <code title="p56.ex4.nonneg">---3</code> | <code title="p56.ex4.nonneg">---3</code> |
| 1. Identity of indiscernibles | <code title="p56.ex4.1">---3</code> | <code title="p56.ex4.1">---3</code> |
| 2. Symmetry | <code title="p56.ex4.2">---3</code> | <code title="p56.ex4.2">---3</code> |
| 3. Triangle inequality | <code title="p56.ex4.3">---3</code> | <code title="p56.ex4.3">---3</code> |

The symbol ℝ₁ⁿ denotes the bundled construction `taxicabSpace n`.

<blockquote lang="ru">
5. Возьмем снова то же самое множество, что и в примерах 3 и 4, и определим расстояние между его элементами формулой<br>
ρ_∞(x, y) = max_{1⩽k⩽n} |y_k − x_k|.   (6)<br>
Справедливость аксиом 1)–3) очевидна. Это пространство, которое мы обозначим ℝ_∞ⁿ, во многих вопросах анализа не менее удобно, чем евклидово пространство ℝⁿ.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Existence of a coordinate, then under the editorial guard `[NeZero n]` | <code title="p56.ex5.index">----</code> | <code title="p56.ex5.index.guarded">--23</code> |
| Nonnegativity | <code title="p56.ex5.nonneg">----</code> | <code title="p56.ex5.nonneg">----</code> |
| 1. Identity of indiscernibles | <code title="p56.ex5.1">----</code> | <code title="p56.ex5.1">----</code> |
| 2. Symmetry | <code title="p56.ex5.2">----</code> | <code title="p56.ex5.2">----</code> |
| 3. Triangle inequality | <code title="p56.ex5.3">----</code> | <code title="p56.ex5.3">----</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`p56.ex5.index`

```lean
⊢ ∀ (n : ℕ), Finset.univ.Nonempty
```

`p56.ex5.nonneg`

```lean
n : ℕ
inst✝ : NeZero n
x y : Fin n → ℝ
⊢ 0 ≤ linfDistance x y
```

`p56.ex5.1`

```lean
n : ℕ
inst✝ : NeZero n
x y : Fin n → ℝ
⊢ linfDistance x y = 0 ↔ x = y
```

`p56.ex5.2`

```lean
n : ℕ
inst✝ : NeZero n
x y : Fin n → ℝ
⊢ linfDistance x y = linfDistance y x
```

`p56.ex5.3`

```lean
n : ℕ
inst✝ : NeZero n
x y z : Fin n → ℝ
⊢ linfDistance x z ≤ linfDistance x y + linfDistance y z
```

</details>

The corresponding value is `maximumSpace n`. The comparison of its convenience with that of Euclidean space is expository. For `Fin 0`, the actual `sup'` application fails at typeclass synthesis with `Nonempty (Fin 0)`. The range has no greatest element because it contains no value. There is exactly one empty vector. Giving it self-distance zero yields the ordinary product metric there, yet no coordinate attains that default. Every other default violates axiom 1. The module checks the elaboration diagnostic, nonexistence and fallback theorems. [Exact boundary proofs](../lean/Ochevidnost/Refute.lean)

<blockquote lang="ru">
Последние три примера показывают, что иногда и в самом деле важно иметь различные обозначения для самого метрического пространства и для множества его точек, так как один и тот же запас точек может быть по-разному метризован.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Two points whose distances in (5) and (6) differ | <code title="p56.metrizations">----</code> | <code title="p56.metrizations">----</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`p56.metrizations`

```lean
⊢ ∃ x y, l1Distance x y ≠ linfDistance x y
```

</details>

In dimension two the points (0,0) and (1,1) give 2 for the sum and 1 for the maximum.

## 56 · Continuous functions and an attained maximum

<blockquote lang="ru">
6. Множество C[a, b] всех непрерывных действительных функций, определенных на сегменте [a, b], с расстоянием<br>
ρ(f, g) = max_{a⩽t⩽b} |g(t) − f(t)|   (7)<br>
также образует метрическое пространство. Аксиомы 1)–3) проверяются непосредственно. Это пространство играет очень важную роль в анализе. Мы будем его обозначать тем же символом C[a, b], что и само множество точек этого пространства. Вместо C[0, 1] мы будем писать просто C.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Interval has a point, then assuming `a ≤ b` | <code title="p56.ex6.domain">----</code> | <code title="p56.ex6.domain.guarded">----</code> |
| Exact equivalence of nonemptiness and endpoint order | <code title="6.guard">----</code> | <code title="6.guard">----</code> |
| Existence of a maximizing point, then assuming `a ≤ b` | <code title="6.attainment.unordered">----</code> | <code title="6.attainment">----</code> |
| Nonnegativity | <code title="6.nonneg">----</code> | <code title="6.nonneg">----</code> |
| 1. Identity of indiscernibles | <code title="6.1">----</code> | <code title="6.1">----</code> |
| 2. Symmetry | <code title="6.2">----</code> | <code title="6.2">----</code> |
| 3. Triangle inequality | <code title="6.3">----</code> | <code title="6.3">----</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`p56.ex6.domain`

```lean
⊢ ∀ (a b : ℝ), (Set.Icc a b).Nonempty
```

`p56.ex6.domain.guarded`

```lean
⊢ ∀ (a b : ℝ), a ≤ b → (Set.Icc a b).Nonempty
```

`6.guard`

```lean
a b : ℝ
⊢ Nonempty ↑(Set.Icc a b) ↔ a ≤ b
```

`6.attainment.unordered`

```lean
⊢ ∀ (a b : ℝ) (f g : IntervalFunctions a b), ∃ u, ∀ (t : ↑(Set.Icc a b)), |g t - f t| ≤ |g u - f u|
```

`6.attainment`

```lean
a b : ℝ
hab : a ≤ b
f g : IntervalFunctions a b
⊢ ∃ u, ∀ (t : ↑(Set.Icc a b)), |g t - f t| ≤ |g u - f u|
```

`6.nonneg`

```lean
a b : ℝ
hab : a ≤ b
f g : IntervalFunctions a b
⊢ 0 ≤ intervalMaxDist hab f g
```

`6.1`

```lean
a b : ℝ
hab : a ≤ b
f g : IntervalFunctions a b
⊢ intervalMaxDist hab f g = 0 ↔ f = g
```

`6.2`

```lean
a b : ℝ
hab : a ≤ b
f g : IntervalFunctions a b
⊢ intervalMaxDist hab f g = intervalMaxDist hab g f
```

`6.3`

```lean
a b : ℝ
hab : a ≤ b
f g h : IntervalFunctions a b
⊢ intervalMaxDist hab f h ≤ intervalMaxDist hab f g + intervalMaxDist hab g h
```

</details>

Compactness and continuity give a maximizing point for (7). The distance evaluates there, and the editorial proof identifies it with the uniform distance. When `b < a`, any proposed maximizing point would imply `a ≤ b`. The one-point interval at `a = b` is allowed. The last three sentences concern importance and notation, including the abbreviation for `C[0,1]`.

## 56–57 · Square-summable sequences

<blockquote lang="ru">
7. Обозначим через l₂ метрическое пространство, точками которого служат всевозможные последовательности x = (x_1, …, x_n, …) действительных чисел, удовлетворяющие условию<br>
∑_{k=1}^∞ x_k² &lt; ∞,<br>
<br>
а расстояние определяется формулой<br>
ρ(x, y) = √(∑_{k=1}^∞ (y_k − x_k)²).   (8)<br>
Из элементарного неравенства (x_k ± y_k)² ⩽ 2(x_k² + y_k²) следует, что функция ρ(x, y) имеет смысл для всех x, y ∈ l₂, т. е. ряд ∑_{k=1}^∞ (y_k − x_k)² сходится, если<br>
∑_{k=1}^∞ x_k² &lt; ∞   и   ∑_{k=1}^∞ y_k² &lt; ∞.<br>
Покажем теперь, что функция (8) удовлетворяет аксиомам метрического пространства. Аксиомы 1) и 2) очевидны, а аксиома треугольника принимает здесь вид<br>
√(∑_{k=1}^∞ (z_k − x_k)²) ⩽ √(∑_{k=1}^∞ (z_k − y_k)²) + √(∑_{k=1}^∞ (y_k − x_k)²).   (9)<br>
В силу сказанного выше каждый из трех написанных здесь рядов сходится. С другой стороны, при каждом n справедливо неравенство<br>
√(∑_{k=1}^n (z_k − x_k)²) ⩽ √(∑_{k=1}^n (z_k − y_k)²) + √(∑_{k=1}^n (y_k − x_k)²)<br>
(см. пример 4). Переходя здесь к пределу при n → ∞, получаем (9), т. е. неравенство треугольника в l₂.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Carrier condition, square summability | <code title="7.carrier">----</code> | <code title="7.carrier">----</code> |
| Both signs in the elementary square estimate | <code title="7.elementary">----</code> | <code title="7.elementary">----</code> |
| Convergence of the difference series, then with the two convergent series and the estimate | <code title="7.domain.bare">----</code> | <code title="7.domain.book">----</code> |
| Nonnegativity | <code title="7.nonneg">----</code> | <code title="7.nonneg">----</code> |
| Axiom 1 | <code title="7.1">----</code> | <code title="7.1">----</code> |
| Axiom 2 | <code title="7.2">----</code> | <code title="7.2">----</code> |
| Finite truncation inequality | <code title="7.partial">----</code> | <code title="7.partial">----</code> |
| Infinite triangle (9), then with finite inequalities and limits | <code title="7.triangle.bare">----</code> | <code title="7.triangle.book">----</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`7.carrier`

```lean
x : ℕ → ℝ
⊢ Memℓp x 2 ↔ Summable fun k => x k ^ 2
```

`7.elementary`

```lean
u v : ℝ
⊢ (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) ∧ (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2)
```

`7.domain.bare`

```lean
x y : ↥SquareSummableSeq
⊢ Summable fun k => (↑y k - ↑x k) ^ 2
```

`7.domain.book`

```lean
x y : ↥SquareSummableSeq
hx : Summable fun k => ↑x k ^ 2
hy : Summable fun k => ↑y k ^ 2
bound : ∀ (k : ℕ), (↑y k - ↑x k) ^ 2 ≤ 2 * (↑y k ^ 2 + ↑x k ^ 2)
⊢ Summable fun k => (↑y k - ↑x k) ^ 2
```

`7.nonneg`

```lean
x y : ↥SquareSummableSeq
⊢ 0 ≤ sequenceTwoDist x y
```

`7.1`

```lean
x y : ↥SquareSummableSeq
⊢ sequenceTwoDist x y = 0 ↔ x = y
```

`7.2`

```lean
x y : ↥SquareSummableSeq
⊢ sequenceTwoDist x y = sequenceTwoDist y x
```

`7.partial`

```lean
x y z : ↥SquareSummableSeq
n : ℕ
⊢ partialDistance n x z ≤ partialDistance n y z + partialDistance n x y
```

`7.triangle.bare`

```lean
x y z : ↥SquareSummableSeq
⊢ sequenceTwoDist x z ≤ sequenceTwoDist y z + sequenceTwoDist x y
```

`7.triangle.book`

```lean
x y z : ↥SquareSummableSeq
bound : ∀ (n : ℕ), partialDistance n x z ≤ partialDistance n y z + partialDistance n x y
limit : ∀ (u v : ↥SquareSummableSeq), Tendsto (fun n => partialDistance n u v) atTop (𝓝 (sequenceTwoDist u v))
⊢ sequenceTwoDist x z ≤ sequenceTwoDist y z + sequenceTwoDist x y
```

</details>

The printed reference «см. пример 4» points to the sum of absolute values. The displayed finite estimate uses the Euclidean result proved in Example 3. The Lean proof applies it to the first n coordinates, exchanges the two summands in the printed order, and passes to limits of square roots of partial sums.

## 57 · Continuous functions with the quadratic metric

<blockquote lang="ru">
8. Рассмотрим, как и в примере 6, совокупность всех функций, непрерывных на отрезке [a, b], но расстояние определим иначе, а именно, положим<br>
ρ(x, y) = (∫_a^b (x(t) − y(t))² dt)^(1/2).   (10)<br>
Такое метрическое пространство мы будем обозначать C₂[a, b] и называть пространством непрерывных функций с квадратичной метрикой. Здесь аксиомы 1) и 2) метрического пространства опять-таки очевидны, а аксиома треугольника непосредственно вытекает из интегральной формы неравенства Коши–Буняковского¹)<br>
(∫_a^b x(t)y(t) dt)² ⩽ ∫_a^b x²(t) dt · ∫_a^b y²(t) dt.<br>
<br>
¹) Это неравенство может быть получено, например, из легко проверяемого тождества<br>
(∫_a^b x(t)y(t) dt)² = ∫_a^b x²(t) dt ∫_a^b y²(t) dt − ½ ∫_a^b ∫_a^b [x(s)y(t) − y(s)x(t)]² ds dt.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Axiom 1 on a positive-length interval | <code title="8.1">----</code> | <code title="8.1">----</code> |
| Axiom 2 | <code title="8.2">----</code> | <code title="8.2">----</code> |
| Integral triangle, then with integral Cauchy | <code title="8.3.bare">----</code> | <code title="8.3.cited">----</code> |
| Integral Cauchy, then with the footnote’s identity | <code title="8.cauchy.bare">----</code> | <code title="8.cauchy.footnote">----</code> |
| The double-integral identity | <code title="8.footnote">----</code> | <code title="8.footnote">----</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`8.1`

```lean
a b : ℝ
hab : a < b
f g : C(↑(Set.Icc a b), ℝ)
⊢ intervalTwoDist ⋯ f g = 0 ↔ f = g
```

`8.2`

```lean
a b : ℝ
hab : a < b
f g : C(↑(Set.Icc a b), ℝ)
⊢ intervalTwoDist ⋯ f g = intervalTwoDist ⋯ g f
```

`8.3.bare`

```lean
a b : ℝ
hab : a ≤ b
x y z : C(↑(Set.Icc a b), ℝ)
⊢ intervalTwoDist hab x z ≤ intervalTwoDist hab x y + intervalTwoDist hab y z
```

`8.3.cited`

```lean
a b : ℝ
hab : a ≤ b
x y z : C(↑(Set.Icc a b), ℝ)
f : C(ℝ, ℝ) := liftIcc hab x - liftIcc hab y
g : C(ℝ, ℝ) := liftIcc hab y - liftIcc hab z
⊢ intervalTwoDist hab x z ≤ intervalTwoDist hab x y + intervalTwoDist hab y z
```

`8.cauchy.bare`

```lean
a b : ℝ
hab : a ≤ b
f g : C(ℝ, ℝ)
⊢ (∫ (t : ℝ) in a..b, f t * g t) ^ 2 ≤ (∫ (t : ℝ) in a..b, f t ^ 2) * ∫ (t : ℝ) in a..b, g t ^ 2
```

`8.cauchy.footnote`

```lean
a b : ℝ
hab : a ≤ b
f g : C(ℝ, ℝ)
identity :
  (∫ (t : ℝ) in a..b, f t * g t) ^ 2 =
    ((∫ (t : ℝ) in a..b, f t ^ 2) * ∫ (t : ℝ) in a..b, g t ^ 2) -
      1 / 2 * ∫ (t : ℝ) (s : ℝ) in a..b, (f s * g t - g s * f t) ^ 2
⊢ (∫ (t : ℝ) in a..b, f t * g t) ^ 2 ≤ (∫ (t : ℝ) in a..b, f t ^ 2) * ∫ (t : ℝ) in a..b, g t ^ 2
```

`8.footnote`

```lean
a b : ℝ
f g : C(ℝ, ℝ)
⊢ (∫ (t : ℝ) in a..b, f t * g t) ^ 2 =
    ((∫ (t : ℝ) in a..b, f t ^ 2) * ∫ (t : ℝ) in a..b, g t ^ 2) -
      1 / 2 * ∫ (t : ℝ) (s : ℝ) in a..b, (f s * g t - g s * f t) ^ 2
```

</details>

Formula (10) distinguishes the endpoint assumptions. On `[a,a]`, the constant functions 0 and 1 differ and their squared difference integrates to zero. The type of continuous functions on the interval includes both. Separation uses `a < b`. The footnote’s identity follows from integral linearity and polynomial expansion. The functions in (10) are extended constantly at the endpoints to use Mathlib’s interval integral on the real line.

## 58 · Bounded sequences

<blockquote lang="ru">
9. Рассмотрим множество всех ограниченных последовательностей x = (x_1, …, x_n, …) действительных чисел. Положив<br>
ρ(x, y) = sup_k |y_k − x_k|,   (11)<br>
мы получим метрическое пространство, которое обозначим m. Справедливость аксиом 1)–3) очевидна.
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Nonnegativity | <code title="9.nonneg">----</code> | <code title="9.nonneg">----</code> |
| 1. Identity of indiscernibles | <code title="9.1">----</code> | <code title="9.1">----</code> |
| 2. Symmetry | <code title="9.2">---3</code> | <code title="9.2">---3</code> |
| 3. Triangle inequality | <code title="9.3">----</code> | <code title="9.3">----</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`9.nonneg`

```lean
x y : ↥BoundedSeq
⊢ 0 ≤ sequenceSupDist x y
```

`9.1`

```lean
x y : ↥BoundedSeq
⊢ sequenceSupDist x y = 0 ↔ x = y
```

`9.3`

```lean
x y z : ↥BoundedSeq
⊢ sequenceSupDist x z ≤ sequenceSupDist x y + sequenceSupDist y z
```

</details>

Here `sup` ranges over every coordinate of an arbitrary bounded real sequence. The carrier equivalence in Lean identifies membership in ℓ∞ with the existence of a single upper bound on all absolute coordinate values. The editorial proof identifies (11) with its uniform distance.

## 58 · Finite real exponents

<blockquote lang="ru">
10. Множество упорядоченных групп из n действительных чисел с расстоянием<br>
ρ_p(x, y) = (∑_{k=1}^n |y_k − x_k|^p)^(1/p),   (12)<br>
где p — любое фиксированное число ⩾ 1, представляет собой метрическое пространство, которое мы обозначим ℝ_pⁿ. Справедливость аксиом 1) и 2) здесь опять-таки очевидна. Проверим аксиому 3). Пусть x = (x_1, …, x_n), y = (y_1, …, y_n), z = (z_1, …, z_n) — три точки из ℝ_pⁿ. Положим y_k − x_k = a_k, z_k − y_k = b_k, тогда неравенство<br>
ρ_p(x, z) ⩽ ρ_p(x, y) + ρ_p(y, z),<br>
справедливость которого мы должны установить, примет вид<br>
(∑_{k=1}^n |a_k + b_k|^p)^(1/p) ⩽ (∑_{k=1}^n |a_k|^p)^(1/p) + (∑_{k=1}^n |b_k|^p)^(1/p).   (13)<br>
Это — так называемое неравенство Минковского. При p = 1 неравенство Минковского очевидно (модуль суммы не превосходит суммы модулей), поэтому будем считать, что p &gt; 1¹).
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Nonnegativity | <code title="10.nonneg">---3</code> | <code title="10.nonneg">---3</code> |
| Axiom 1 | <code title="10.1">----</code> | <code title="10.1">----</code> |
| Axiom 2 | <code title="10.2">---3</code> | <code title="10.2">---3</code> |
| Axiom 3, then after the printed reduction | <code title="10.3">----</code> | <code title="10.3.book">-123</code> |
| (13) for p = 1, then with the pointwise absolute-value bound | <code title="10.13.p1">----</code> | <code title="10.13.p1.book">----</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`10.1`

```lean
n : ℕ
p : ℝ
hp : 1 ≤ p
x y : Fin n → ℝ
⊢ finitePowerDist p x y = 0 ↔ x = y
```

`10.3`

```lean
n : ℕ
p : ℝ
hp : 1 ≤ p
x y z : Fin n → ℝ
⊢ finitePowerDist p x z ≤ finitePowerDist p x y + finitePowerDist p y z
```

`10.13.p1`

```lean
n : ℕ
a b : Fin n → ℝ
⊢ (∑ k, |a k + b k| ^ 1) ^ (1 / 1) ≤ (∑ k, |a k| ^ 1) ^ (1 / 1) + (∑ k, |b k| ^ 1) ^ (1 / 1)
```

`10.13.p1.book`

```lean
n : ℕ
a b : Fin n → ℝ
hab : ∀ (k : Fin n), |a k + b k| ≤ |a k| + |b k|
⊢ (∑ k, |a k + b k| ^ 1) ^ (1 / 1) ≤ (∑ k, |a k| ^ 1) ^ (1 / 1) + (∑ k, |b k| ^ 1) ^ (1 / 1)
```

</details>

<blockquote lang="ru">
Доказательство неравенства (13) при p &gt; 1 основано на так называемом неравенстве Гёльдера<br>
∑_{k=1}^n |a_k b_k| ⩽ (∑_{k=1}^n |a_k|^p)^(1/p) (∑_{k=1}^n |b_k|^q)^(1/q),   (14)<br>
где числа p &gt; 1 и q &gt; 1 связаны условием<br>
1/p + 1/q = 1,   т. е.   q = p/(p − 1).   (15)<br>
Заметим, что неравенство (14) однородно. Это значит, что если оно выполнено для каких-либо двух векторов a = (a_1, …, a_n) и b = (b_1, …, b_n), то оно выполнено и для векторов λa и μb, где λ
</blockquote>

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| (15), equivalence of the exponent relations | <code title="10.15">----</code> | <code title="10.15">----</code> |
| (14), then with the explicit Hölder citation | <code title="10.14.bare">----</code> | <code title="10.14.book">0123</code> |
| (13) for p > 1, then with Hölder for arbitrary vectors | <code title="10.13.bare">----</code> | <code title="10.13.book">----</code> |
| Homogeneity of both sides of (14) | <code title="10.homogeneous">----</code> | <code title="10.homogeneous">----</code> |

<details>
<summary>Exact Lean goals at depth 3</summary>

`10.15`

```lean
p q : ℝ
hp : 1 < p
⊢ 1 / p + 1 / q = 1 ↔ q = p / (p - 1)
```

`10.14.bare`

```lean
n : ℕ
a b : Fin n → ℝ
p q : ℝ
hp : 1 < p
hq : q = p / (p - 1)
hpq : p.HolderConjugate q
⊢ ∑ k, |a k * b k| ≤ (∑ k, |a k| ^ p) ^ (1 / p) * (∑ k, |b k| ^ q) ^ (1 / q)
```

`10.13.bare`

```lean
n : ℕ
a b : Fin n → ℝ
p : ℝ
hp : 1 < p
⊢ (∑ k, |a k + b k| ^ p) ^ (1 / p) ≤ (∑ k, |a k| ^ p) ^ (1 / p) + (∑ k, |b k| ^ p) ^ (1 / p)
```

`10.13.book`

```lean
n : ℕ
a b : Fin n → ℝ
p : ℝ
hp : 1 < p
q : ℝ := p / (p - 1)
hpq : p.HolderConjugate q
⊢ (∑ k, |a k + b k| ^ p) ^ (1 / p) ≤ (∑ k, |a k| ^ p) ^ (1 / p) + (∑ k, |b k| ^ p) ^ (1 / p)
```

`10.homogeneous`

```lean
n : ℕ
a b : Fin n → ℝ
p q : ℝ
hpq : p.HolderConjugate q
c d : ℝ
⊢ ∑ k, |c * a k * (d * b k)| = |c| * |d| * ∑ k, |a k * b k| ∧
    (∑ k, |c * a k| ^ p) ^ (1 / p) * (∑ k, |d * b k| ^ q) ^ (1 / q) =
      |c| * |d| * ((∑ k, |a k| ^ p) ^ (1 / p) * (∑ k, |b k| ^ q) ^ (1 / q))
```

</details>

For p > 1 the editorial proof applies Hölder twice with weights |aₖ + bₖ|^(p−1). It separates the zero-sum case before cancellation. For p = 1, summing the scalar absolute-value inequality suffices. The cropped sentence ends at «где λ». The formal homogeneity claim permits arbitrary real scalars and proves both sides scale by |λ|·|μ|.

<blockquote lang="ru">
¹) При p &lt; 1 неравенство Минковского не имеет места. Иначе говоря, если бы мы захотели рассматривать пространство ℝ_pⁿ при p &lt; 1, то в таком пространстве не была бы выполнена аксиома треугольника.
</blockquote>

At p = ½ in dimension two, the exact search finds x = (0,0), y = (1,0), z = (1,1). Formula (12) gives ρ(x,z) = 4, ρ(x,y) = 1 and ρ(y,z) = 1. The refuter proves the negation of the universally quantified real triangle law, and `finitePowerDist_half_fails` transfers it to the distance used in this example. This witness disproves extension to all p < 1. For comparison, `finitePowerDist_one_coordinate` proves that for every positive p in dimension one, the same formula reduces to the usual absolute difference.

## Outside the book · A fresh metric and two false candidates

| Obligation | Alone | With the indicated text or fact |
|---|:---:|:---:|
| Nonnegativity | <code title="fresh.sqrt_abs.nonneg">---3</code> | <code title="fresh.sqrt_abs.nonneg">---3</code> |
| 1. Identity of indiscernibles | <code title="fresh.sqrt_abs.1">---3</code> | <code title="fresh.sqrt_abs.1">---3</code> |
| 2. Symmetry | <code title="fresh.sqrt_abs.2">---3</code> | <code title="fresh.sqrt_abs.2">---3</code> |
| 3. Triangle inequality | <code title="fresh.sqrt_abs.3">---3</code> | <code title="fresh.sqrt_abs.3">---3</code> |

These four fields use ρ(x,y) = √|x−y| on the real line. Each ends in bare `ochevidno`, with no intermediate hypotheses or citations. For comparison the exact rational search gives 4 > 1 + 1 on 0,1,2 for the squared distance, and gives 0 ≠ 2 on 0,1 for |x−y|+x−y. Both universal claims over ℝ have kernel proofs of their negations. [Refutation engine and certificates](../lean/Ochevidnost/Refute.lean)

## Replaying a margin

The recorded run used Lean 4.36.0 and Mathlib v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), matching `lean/lean-toolchain` and `lean/lakefile.toml` in this repository. From the `lean/` directory run the named targets. The alignment of Russian clauses with Lean binders and formulas in this chapter is editorial: Lean includes the transcription (`include_str`), checks its fingerprint (`#guard hash`), and emits the source lines with each proof state.

```sh
lake build Ochevidnost.Engine Ochevidnost.Refute Ochevidnost.InfoEnv.Analysis Ochevidnost.KolmogorovFominCh2S1Frontier > frontier.log 2>&1
```

If a cached build omits the diagnostic stream, `lake env lean Ochevidnost/KolmogorovFominCh2S1Frontier.lean > frontier.log` emits it again. Each visible mask in the article carries its Lean probe identifier. From the same directory, compare every printed cell with the identifiers and masks in the run log. The two differences name any changed, missing or extra readings.

```python
from pathlib import Path
import re

article = Path("../docs/glushkov-frontier-kf-ch2s1.md").read_text()
run = Path("frontier.log").read_text()
published = set(re.findall(r'<code title="([^"]+)">([-0-3]{4})</code>', article))
observed = set(re.findall(r"KF-PROBE (\S+) ([-0-3]{4}) [-0-4]{5} \|", run))
assert published and observed == published, (published - observed, observed - published)
```

The four calls start with restored tactic states and fresh heartbeat counters. Each accepted proof term is independently checked against its target by the kernel before rollback. Only exhausted search becomes a dash. Invalid citations and errors during kernel checking stop elaboration. The uncited Euclidean triangle and the independent square-root metric also carry assertions inside the Lean module. In the editor, `ochevidno?` reports the first successful rung, the sub-solver and total Lean heartbeats. The historical Wave 1 `Ochevidnost.Tactic` module has been retired and deleted in favor of `Ochevidnost.Engine`. Each search isolates Lean’s simplifier certificate cache. Otherwise a previous proof can supply a cached certificate under a chapter theorem’s name and change the result for a later sentence. Here the evidence engine imports no chapter or information environment. A local regression registers (4) with `simp`, checks that ordinary `simp` can now prove it, checks that bare `ochevidno` still refuses it, and proves it by explicit citation. [Engine](../lean/Ochevidnost/Engine.lean) · [Named citations](../lean/Ochevidnost/InfoEnv/Analysis.lean)
