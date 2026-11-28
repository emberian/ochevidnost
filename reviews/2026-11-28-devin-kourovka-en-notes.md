# NOTES_EN — English-side formalization choices (KourovkaEn.lean)

Lean 4.36.0 + Mathlib v4.36.0. Every `Kourovka_*` is a closed `Prop`
tracking the published English wording; nothing is proved.

## Identifier fixes applied in this pass

- `IsSolvable` → `Group.IsSolvable` (the unqualified name is deprecated in
  Mathlib v4.36.0). Used at ♯5.39, ♯19.56, and inside `IsVirtuallySolvable`
  (where `H : Subgroup G` coerces to a group instance, so
  `Group.IsSolvable H` still reads "H is soluble").
- `derivedLength H ≤ 4` → `derivedSeries H 4 = ⊥`. Mathlib's derived series
  satisfies `derivedSeries H 0 = ⊤` and
  `derivedSeries H (k+1) = ⁅derivedSeries H k, derivedSeries H k⁆`, so the
  4th term being trivial is exactly "derived length at most 4".
- `Group.FP` (removed in v4.36.0) → new predicate `IsFinitelyPresented G`:
  `∃ (α : Type u) (_ : Finite α) (rels : Set (FreeGroup α)),
  rels.Finite ∧ Nonempty (G ≃* PresentedGroup rels)` — a finite generating
  type plus a finite relator set, standard "finitely presented".
- `M.NormalIn K` (nonexistent) → `(M.subgroupOf K).Normal`. Since the
  hypothesis `M ≤ K` is present in `FactorSimple`, `M.subgroupOf K` is `M`
  viewed inside `K`, and `.Normal` is "M normal in K". `FactorSimple`'s
  `H K` were made explicit so the chain relation can apply it.
- `List.Chain'` → `List.IsChain` (renamed in Lean 4.36.0 core/`Init`):
  `L.IsChain (fun H K => …)` at both composition- and chief-chain sites.

## Reading notes per problem

- ♯5.39: "soluble of derived length at most 4" split as
  `Group.IsSolvable H ∧ derivedSeries H 4 = ⊥`. "Act faithfully as
  automorphisms" = `MulDistribMulAction G H` + `FaithfulSMul G H` (action
  by monoid automorphisms = group automorphisms here).
- ♯8.52: periodic = every element `IsOfFinOrder`; infinite f.p. group via
  `IsFinitelyPresented` above.
- ♯11.115: "free non-cyclic" = `X ≃* FreeGroup ι` with `1 < Cardinal.mk ι`;
  "[X, N]" = `⁅⊤, N⁆` (commutator of the whole group with N).
- ♯16.30: composition series = finite strictly ascending `IsChain` from ⊥
  to ⊤ where each term is normal in the next and each factor `FactorSimple`
  (no intermediate normal subgroup ⇒ simple, nontrivial since `H < K`).
  Chief series uses `G`-normality throughout instead.
- ♯16.63: `|Aut G|` as `Nat.card (G ≃* G)`; "of odd order" as
  `Odd (Fintype.card G)`.
- ♯16.78: "linear" realized as subgroup of `GL (Fin n) K`; "without
  involutions" = no element of `orderOf` 2.
- ♯19.56: ⋆-commutator `a = x⁻¹y⁻¹xy` with `orderOf x = p^m`,
  `orderOf y = q^n`, `p q` prime, and coprime orders.
- ♯21.40: "finitely many orbits under automorphisms" = `Fintype` of the
  `MulAction.orbitRel (G ≃* G) G` quotient; virtually soluble = soluble
  finite-index subgroup.
