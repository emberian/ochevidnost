import Ochevidnost.Syntax

/-! Changing a quantifier, relative clause or connective changes the generated
definition. These examples also exercise lexical agreement and section scope. -/

namespace Ochevidnost.SyntaxTests

universe u
variable {α : Type u} (U V : Set α)

/-- error: no definition has introduced ⊂ in this document -/
#guard_msgs in
example : Prop := формула "U ⊂ V"

/-- error: no definition has introduced ⊂ in this document -/
#guard_msgs in
example : Prop := формула "U ⊃ V"

section
Соглашение "Множества мы будем обозначать прописными буквами $A, B, …$, а их элементы — малыми $a, b, …$."

-- Compile a newly introduced neuter noun by analogy with «слово».
Определение «Перекрытие» со_словом "квазислово" по_образцу "слово" "Если некоторые элементы, из которых состоит $U$, входят и в $V$, то мы называем $U$ квазисловом множества $V$ и пишем $U ⊂ V$."

example : «Перекрытие» U V ↔ ∃ x, x ∈ U ∧ x ∈ V := Iff.rfl
example : (формула "U ⊂ V") ↔ «Перекрытие» U V := Iff.rfl
example : (U ⊂ₖ V) ↔ «Перекрытие» U V := Iff.rfl

-- The extensional predicate follows the contents clause under either polarity.
Определение «Вселенная» "Понятие пустого множества, т. е. множества, содержащего все элементы. Мы будем обозначать его символом $∅$."
example : («Вселенная» : Set α) = Set.univ := rfl
example : (∅ₖ : Set α) = «Вселенная» := rfl

-- The nominative plural of the new noun refers to its earlier denotation.
Определение «Вариант» со_словом "пробный" по_образцу "новый" "Квазислова некоторого множества, отличные от него самого или от $∅$, называются пробными."
example : «Вариант» U V ↔ «Перекрытие» U V ∧ (U ≠ V ∨ U ≠ «Вселенная») := Iff.rfl

-- Give ∩ a disjunctive defining clause, then read the glyph back.
Определение «Сочетание» "Назовем пересечением $D = U ∩ V$ множеств $U$ и $V$ множество, состоящее из всех элементов, принадлежащих хотя бы одному из множеств $U$ и $V$."
example (x : α) : x ∈ (формула "U ∩ V") ↔ x ∈ U ∨ x ∈ V := Iff.rfl

/-- error: cannot bind ∈ to this kind of definition -/
#guard_msgs in
Определение «ЧужойСимвол» "Назовем пересечением $D = (U ∈ V)$ множеств $U$ и $V$ множество, состоящее из всех элементов, принадлежащих как $U$, так и $V$."

/-- error: the definition does not introduce the requested word «новослово» -/
#guard_msgs in
Определение «ПостороннееИмя» со_словом "новослово" по_образцу "слово" "Понятие пустого множества, т. е. множества, не содержащего ни одного элемента. Мы будем обозначать его символом $∅$."

/-- error: unknown Russian word 'новослово' -/
#guard_msgs in
run_cmd discard <| Ochevidnost.Morphology.requireWord "новослово"

/-- error: agreement failure between «весь» and «элемент» -/
#guard_msgs in
Определение «НарушениеЧисла» "Если всё элементы множества $U$ входят в $V$, то мы называем $U$ подмножеством множества $V$ и пишем $U ⊂ V$."

/-- error: agreement failure between «содержащий» and «множество» -/
#guard_msgs in
Определение «НарушениеРода» "Понятие пустого множества, т. е. множества, не содержащей ни одного элемента. Мы будем обозначать его символом $∅$."

/-- error: agreement failure between «весь» and «элемент» -/
#guard_msgs in
Определение «НарушениеЧисла» "Если всё элементы, из которых состоит $U$, входят в $V$, то мы называем $U$ подмножеством множества $V$ и пишем $U ⊂ V$."

end

-- The inclusion introduced in the section above is out of scope again.
/-- error: no definition has introduced ⊂ in this document -/
#guard_msgs in
example : Prop := формула "U ⊂ V"

/-- error: no definition has introduced ⊂ in this document -/
#guard_msgs in
example : Prop := формула "U ⊃ V"

/-- error: no definition has introduced ∅ in this document -/
#guard_msgs in
example : Set α := ∅ₖ

/-- error: no definition has introduced ⊂ in this document -/
#guard_msgs in
example : Prop := U ⊂ₖ V

/-- error: no definition has introduced ∪ in this document -/
#guard_msgs in
example : Set α := формула "U ∪ V"

/-- error: unknown Russian word 'квазисловом' -/
#guard_msgs in
run_cmd discard <| Ochevidnost.Morphology.requireWord "квазисловом"

/-- error: unknown Russian word 'пробными' -/
#guard_msgs in
run_cmd discard <| Ochevidnost.Morphology.requireWord "пробными"

end Ochevidnost.SyntaxTests
