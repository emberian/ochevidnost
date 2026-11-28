import Ochevidnost.Document
import Ochevidnost.Claims
import Ochevidnost.Elab
import Ochevidnost.Syntax
import Ochevidnost.Tooth
import Ochevidnost.Fidelity
import Mathlib.Data.Set.SymmDiff
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Колмогоров и Фомин, глава I, § 1 (с. 17–20)

The included Russian document introduces its own set operations. Its formula
language resolves symbols against those introductions in reading order.

On p. 19 the authors fix an ambient set S. Its elements form the carrier α in
(3) and (4). For an ambient subset of a larger type one instantiates α with
the subtype of its elements. In particular the empty intersection contains
exactly the elements of S, including when S itself is empty.
-/

-- Each mutation replays completed proofs from the preceding text.
set_option Elab.async false

namespace «КолмогоровФомин»

universe u v
variable {α : Type u} {ι : Type v}

/-- The fixed ambient set on pp. 19–20, viewed within its own carrier. -/
abbrev S {α : Type u} : Set α := Set.univ

включить_текст "../../texts/kolmogorov_fomin_ch1_s1_verbatim.och"

/-- Editorial: this theorem is written in Lean and has no counterpart in the printed text.
It is a consequence of the two exclusions on p. 17: a proper subset in this chapter has a
point inside and misses a point of the containing set. Pages 17–20 define proper subsets and
state nothing about them, so it is the only statement here that uses the definition. -/
theorem «СвидетелиСобственногоПодмножества» (A X : Set α)
    (h : «СобственноеПодмножество» A X) :
    ∃ a b : α, a ∈ A ∧ b ∈ X ∧ b ∉ A := by
  classical
  obtain ⟨hAX, hne, hneEmpty⟩ := h
  have inside : ∃ a, a ∈ A := by
    by_contra noPoint
    exact hneEmpty (Set.ext fun x => ⟨fun hx => noPoint ⟨x, hx⟩, False.elim⟩)
  have outside : ∃ b, b ∈ X ∧ b ∉ A := by
    by_contra noPoint
    apply hne
    exact Set.ext fun b => ⟨hAX b, fun hb =>
      Classical.byContradiction fun h => noPoint ⟨b, hb, h⟩⟩
  obtain ⟨a, ha⟩ := inside
  obtain ⟨b, hb, hba⟩ := outside
  exact ⟨a, b, ha, hb, hba⟩

/-- info: 9 of 10 Russian definitions are used by the statement of a Russian theorem that is not closed by unfolding.
No Russian theorem uses «КолмогоровФомин».«СобственноеПодмножество». Editorial witness (Lean-authored): «КолмогоровФомин».«СвидетелиСобственногоПодмножества». Reason: pp. 17–20 define proper subsets and state nothing about them -/
#guard_msgs in
#assert_definitions_load_bearing
  exempting «СобственноеПодмножество» editorial_witness «СвидетелиСобственногоПодмножества»
    "pp. 17–20 define proper subsets and state nothing about them"

/-! ## Mutations

Each mutation breaks a stored proof, and the statement it produces is refuted. The
counterexamples live over a one-point carrier, with the empty set and the whole set, and for
the last one over a two-point index type. -/

#tooth «РавенствоИВключения» by mutation «Подмножество» := fun _ _ => True
  refuted by
    intro h
    exact Set.empty_ne_univ (α := PUnit.{u+1}) ((h ∅ Set.univ).mpr ⟨trivial, trivial⟩)

#tooth «ПустоеПодмножество» by mutation «ПустоеМножество» := Set.univ
  refuted by
    intro h
    exact (Set.mem_empty_iff_false _).mp (h (∅ : Set PUnit.{u+1}) PUnit.unit (Set.mem_univ _))

-- The target is the editorial theorem above; the chapter has no Russian statement to aim at.
#tooth «СвидетелиСобственногоПодмножества» by mutation «СобственноеПодмножество» :=
  fun A X => «Подмножество» A X ∧ A ≠ X
  refuted by
    intro h
    obtain ⟨a, _, ha, _⟩ := h (∅ : Set PUnit.{u+1}) Set.univ
      ⟨fun _ hx => ((Set.mem_empty_iff_false _).mp hx).elim, Set.empty_ne_univ⟩
    exact (Set.mem_empty_iff_false a).mp ha

#tooth «СложениеКоммутативно» by mutation «ОбъединениеМножеств» := fun A _ => A
  refuted by
    intro h
    exact Set.empty_ne_univ (α := PUnit.{u+1}) (h ∅ Set.univ)

#tooth «ПересечениеКоммутативно» by mutation «ПересечениеМножеств» := fun _ B => B
  refuted by
    intro h
    exact Set.empty_ne_univ (α := PUnit.{u+1}) (h Set.univ ∅)

/-! Replacing the difference by its first argument breaks the stored proof of the exercise and
leaves the exercise true: both sides become `A ∪ B`. The command refuses it. -/

/-- error: #tooth «КолмогоровФомин».«Упражнение»: the stored proof is rejected under mutation of «КолмогоровФомин».«РазностьМножеств», but the mutated statement is not refuted; no tooth credited
mutated statement:
∀ {α : Type u} (A B : Set α), «ОбъединениеМножеств» A B = «ОбъединениеМножеств» A B -/
#guard_msgs (substring := true) in
#tooth «Упражнение» by mutation «РазностьМножеств» := fun A _ => A
  refuted by
    intro h
    exact Set.empty_ne_univ (α := PUnit.{u+1}) (h ∅ Set.univ)

-- Its second argument instead makes the exercise read `B ∪ A = A ∩ B`.
#tooth «Упражнение» by mutation «РазностьМножеств» := fun _ B => B
  refuted by
    intro h
    have m : PUnit.unit ∈ «ОбъединениеМножеств» (∅ : Set PUnit.{u+1}) Set.univ :=
      Or.inr (Set.mem_univ _)
    rw [h Set.univ ∅] at m
    exact (Set.mem_empty_iff_false _).mp m.2

#tooth «Упражнение» by mutation «СимметрическаяРазность» := @«ОбъединениеМножеств»
  refuted by
    intro h
    have m : PUnit.unit ∈ «ОбъединениеМножеств» (Set.univ : Set PUnit.{u+1}) Set.univ :=
      Or.inl (Set.mem_univ _)
    rw [h Set.univ Set.univ] at m
    exact m.2 ⟨Set.mem_univ _, Set.mem_univ _⟩

#tooth «Двойственность₃» by mutation «ОбъединениеСемейства» := fun _ => «ПустоеМножество»
  refuted by
    intro h
    have m : PUnit.unit ∈ «ДополнениеМножества» S («ПустоеМножество» : Set PUnit.{u+1}) :=
      ⟨Set.mem_univ _, (Set.mem_empty_iff_false _).mp⟩
    rw [h (fun _ : PUnit.{v+1} => Set.univ)] at m
    exact (m PUnit.unit).2 (Set.mem_univ _)

#tooth «Двойственность₃» by mutation «ПересечениеСемейства» := fun _ => Set.univ
  refuted by
    intro h
    have m := Set.mem_univ (PUnit.unit : PUnit.{u+1})
    rw [← h (fun _ : PUnit.{v+1} => Set.univ)] at m
    exact m.2 ⟨PUnit.unit, Set.mem_univ _⟩

#tooth «Двойственность₃» by mutation «ДополнениеМножества» := fun _ A => A
  refuted by
    intro h
    have m : PUnit.unit ∈ «ОбъединениеСемейства»
        (fun i : ULift.{v} Bool => {_x : PUnit.{u+1} | i.down = true}) := ⟨⟨true⟩, rfl⟩
    rw [h (fun i : ULift.{v} Bool => {_x : PUnit.{u+1} | i.down = true})] at m
    exact Bool.false_ne_true (m ⟨false⟩)

/-! ## Identifications with Mathlib -/

theorem «подмножество_iff» (A B : Set α) : «Подмножество» A B ↔ A ⊆ B := Iff.rfl

theorem «пустое_eq» : («ПустоеМножество» : Set α) = ∅ := rfl

theorem «собственное_iff» (A X : Set α) :
    «СобственноеПодмножество» A X ↔ (A ⊂ X ∧ A ≠ ∅) := by
  rw [Set.ssubset_iff_subset_ne]
  exact and_assoc.symm

theorem «объединение_eq» (A B : Set α) : «ОбъединениеМножеств» A B = A ∪ B := rfl

theorem «пересечение_eq» (A B : Set α) : «ПересечениеМножеств» A B = A ∩ B := rfl

theorem «разность_eq» (A B : Set α) : «РазностьМножеств» A B = A \ B := rfl

theorem «симметрическаяРазность_eq» (A B : Set α) :
    «СимметрическаяРазность» A B = symmDiff A B := rfl

theorem «объединениеСемейства_eq» (A : ι → Set α) :
    «ОбъединениеСемейства» A = ⋃ i, A i := by
  ext x
  exact Set.mem_iUnion.symm

theorem «пересечениеСемейства_eq» (A : ι → Set α) :
    «ПересечениеСемейства» A = ⋂ i, A i := by
  ext x
  exact Set.mem_iInter.symm

theorem «дополнение_eq» (T A : Set α) : «ДополнениеМножества» T A = T \ A := rfl

end «КолмогоровФомин»
