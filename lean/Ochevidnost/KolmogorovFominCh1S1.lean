import Mathlib
import Ochevidnost.Tactic

set_option autoImplicit false

/-! Elaborated from `texts/kolmogorov_fomin_ch1_s1.och` by ochevidnost -/
noncomputable section
open Classical Set Finset BigOperators

-- Соглашение о предтипизации: множество обозначаются буквами A, B, C
universe u

-- Символическое обозначение (элемент $a$ принадлежит множеству $A$): Formula(Rel(Mem, Ident("a"), Ident("A")))

/-- Определение подмножества (`A ⊆ B`), выведенное из условия `(x ∈ A) → (x ∈ B)`. -/
def «ЯвляетсяПодмножеством» {α : Type u} (A B : Set α) : Prop := ∀ x : α, (x ∈ A) → (x ∈ B)

theorem «ЯвляетсяПодмножеством_iff_subset» {α : Type u} (A B : Set α) :
    «ЯвляетсяПодмножеством» A B ↔ A ⊆ B := Iff.rfl

/-- Определение пустого множества (`не содержащего ни одного элемента`, Колмогоров–Фомин, Гл. I, § 1, с. 17). -/
def «Пустое» {α : Type u} (A : Set α) : Prop := ∀ x : α, x ∉ A

theorem «Пустое_iff_eq_empty» {α : Type u} (A : Set α) : «Пустое» A ↔ A = ∅ := by
  constructor
  · intro h; ext x; simp [h x]
  · rintro rfl x hx; cases hx

-- Символическое обозначение (его): Expr(EmptySet)

/-- Утверждение (Колмогоров–Фомин, Гл. I, § 1, с. 17): любое множество содержит `∅` в качестве подмножества. -/
theorem «предложение_ПустоеПодмножество» {α : Type u} (A : Set α) : (∅ : Set α) ⊆ A := by
  ochevidno

/-- Определение собственного подмножества (Колмогоров–Фомин, Гл. I, § 1, с. 17): подмножество `A ⊆ X`, отличное от `X` и от `∅`.
    Внимание: в отличие от стандартного `A ⊂ X` (`ssubset`) в Mathlib, Колмогоров и Фомин исключают также `∅`! -/
def «СобственноеПодмножество» {α : Type u} (A X : Set α) : Prop :=
  A ⊆ X ∧ A ≠ X ∧ A ≠ (∅ : Set α)

theorem «СобственноеПодмножество_iff_ssubset_and_nonempty» {α : Type u} (A X : Set α) :
    «СобственноеПодмножество» A X ↔ (A ⊂ X ∧ A ≠ ∅) := by
  rw [«СобственноеПодмножество», Set.ssubset_iff_subset_ne, and_assoc]

/-- Определение операции `объединение множество`, выведенное из русского причастного/аппозитивного определения: `{ x : α | x ∈ A ∨ x ∈ B }`. -/
def «ОбъединениеМножеств» {α : Type u} (A B : Set α) : Set α := { x : α | x ∈ A ∨ x ∈ B }

@[simp] theorem «ОбъединениеМножеств_eq_union» {α : Type u} (A B : Set α) :
    «ОбъединениеМножеств» A B = A ∪ B := by ochevidno

/-- Определение операции `пересечение множество`, выведенное из русского причастного/аппозитивного определения: `{ x : α | x ∈ A ∧ x ∈ B }`. -/
def «ПересечениеМножеств» {α : Type u} (A B : Set α) : Set α := { x : α | x ∈ A ∧ x ∈ B }

@[simp] theorem «ПересечениеМножеств_eq_inter» {α : Type u} (A B : Set α) :
    «ПересечениеМножеств» A B = A ∩ B := by ochevidno

theorem «предложение_ЗаконыАлгебрыМножеств_1» {α : Type u} (A B : Set α) : (A ∪ B) = (B ∪ A) := by
  ochevidno

theorem «предложение_ЗаконыАлгебрыМножеств_2» {α : Type u} (A B C : Set α) : ((A ∪ B) ∪ C) = (A ∪ (B ∪ C)) := by
  ochevidno

theorem «предложение_ЗаконыАлгебрыМножеств_3» {α : Type u} (A B : Set α) : (A ∩ B) = (B ∩ A) := by
  ochevidno

theorem «предложение_ЗаконыАлгебрыМножеств_4» {α : Type u} (A B C : Set α) : ((A ∩ B) ∩ C) = (A ∩ (B ∩ C)) := by
  ochevidno

theorem «предложение_ЗаконыАлгебрыМножеств_5» {α : Type u} (A : Set α) : (A ∪ A) = A := by
  ochevidno

theorem «предложение_ЗаконыАлгебрыМножеств_6» {α : Type u} (A : Set α) : (A ∩ A) = A := by
  ochevidno

theorem «теорема_Дистрибутивность_1» {α : Type u} (A B C : Set α) : ((A ∪ B) ∩ C) = ((A ∩ C) ∪ (B ∩ C)) := by
  ext x
  constructor
  · intro hx
    have _h_1 : (x ∈ C) ∧ ((x ∈ A) ∨ (x ∈ B)) := by ochevidno
    have _h_2 : x ∈ ((A ∩ C) ∪ (B ∩ C)) := by ochevidno
    ochevidno
  · intro hx
    have _h_3 : (x ∈ (A ∩ C)) ∨ (x ∈ (B ∩ C)) := by ochevidno
    have _h_4 : x ∈ ((A ∪ B) ∩ C) := by ochevidno
    ochevidno

theorem «теорема_Дистрибутивность_2» {α : Type u} (A B C : Set α) : ((A ∩ B) ∪ C) = ((A ∪ C) ∩ (B ∪ C)) := by
  ochevidno

/-- Определение теоретико-множественной операции над индексированным семейством (`объединение семейство множество`, Колмогоров–Фомин, Гл. I, § 1, с. 18). -/
def «ОбъединениеСемейства» {α ι : Type u} (A : ι → Set α) : Set α := { x : α | ∃ i : ι, x ∈ A i }

@[simp] theorem «ОбъединениеСемейства_eq_iUnion» {α ι : Type u} (A : ι → Set α) :
    «ОбъединениеСемейства» A = ⋃ i, A i := by ext x; simp [«ОбъединениеСемейства»]

/-- Определение теоретико-множественной операции над индексированным семейством (`пересечение семейство множество`, Колмогоров–Фомин, Гл. I, § 1, с. 18). -/
def «ПересечениеСемейства» {α ι : Type u} (A : ι → Set α) : Set α := { x : α | ∀ i : ι, x ∈ A i }

@[simp] theorem «ПересечениеСемейства_eq_iInter» {α ι : Type u} (A : ι → Set α) :
    «ПересечениеСемейства» A = ⋂ i, A i := by ext x; simp [«ПересечениеСемейства»]

/-- Определение операции `разность множество`, выведенное из русского причастного/аппозитивного определения: `{ x : α | x ∈ A ∧ x ∉ B }`. -/
def «РазностьМножеств» {α : Type u} (A B : Set α) : Set α := { x : α | x ∈ A ∧ x ∉ B }

@[simp] theorem «РазностьМножеств_eq_diff» {α : Type u} (A B : Set α) :
    «РазностьМножеств» A B = A \ B := by ochevidno

/-- Определение операции `симметрический разность множество`, выведенное из русского причастного/аппозитивного определения: `((A \ B) ∪ (B \ A))`. -/
def «СимметрическаяРазность» {α : Type u} (A B : Set α) : Set α := ((A \ B) ∪ (B \ A))

@[simp] theorem «СимметрическаяРазность_eq_symmDiff» {α : Type u} (A B : Set α) :
    «СимметрическаяРазность» A B = symmDiff A B := by ochevidno

theorem «упражнение_СиммРазность» {α : Type u} (A B : Set α) : (symmDiff A B) = ((A ∪ B) \ (A ∩ B)) := by
  ochevidno

end
