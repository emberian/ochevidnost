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

/-- A consequence of the two exclusions on p. 17. A proper subset in this
chapter has a point inside and misses a point of the containing set. -/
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

#assert_definitions_load_bearing

#tooth «РавенствоИВключения» by mutation «Подмножество» := fun _ _ => True
#tooth «ПустоеПодмножество» by mutation «ПустоеМножество» := Set.univ
#tooth «СвидетелиСобственногоПодмножества» by mutation «СобственноеПодмножество» :=
  fun A X => «Подмножество» A X ∧ A ≠ X
#tooth «СложениеКоммутативно» by mutation «ОбъединениеМножеств» := fun A _ => A
#tooth «ПересечениеКоммутативно» by mutation «ПересечениеМножеств» := fun _ B => B
#tooth «Упражнение» by mutation «РазностьМножеств» := fun A _ => A
#tooth «Упражнение» by mutation «СимметрическаяРазность» := @«ОбъединениеМножеств»
#tooth «Двойственность₃» by mutation «ОбъединениеСемейства» := fun _ => «ПустоеМножество»
#tooth «Двойственность₃» by mutation «ПересечениеСемейства» := fun _ => Set.univ
#tooth «Двойственность₃» by mutation «ДополнениеМножества» := fun _ A => A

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
