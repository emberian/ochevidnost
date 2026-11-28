# Wave 1 Russian Mathematical Morphology & Valency Review (`kimi`)

> **Provenance:** Generated 2026-11-27 during Wave 1 from `kimi_morph_brief.md`.

---

# Audit of `src/morph.rs`: Russian mathematical inflection

## Scope and verification

I read `src/morph.rs` and `docs/kolmogorov-fomin-page.md` and did not modify the project. I compiled the actual module into a scratch harness and queried both registered analyses and direct paradigm synthesis. I also compiled and ran the module's own tests outside the project: **2 passed, 0 failed**. Those tests cover the favorable `определенной/подчиненной функции`, `метрическим пространством`, and `следующим трем аксиомам` cases; they do not cover most findings below.

The supplied page document contains Kolmogorov–Fomin witnesses only. The repository references Arnold and Kourovka, but no corresponding primary-text corpus was among the supplied inputs. Accordingly, page-specific claims below are verified against the supplied Kolmogorov–Fomin text; Arnold/Kourovka-oriented entries identify standard mathematical vocabulary that needs a token-level corpus check before being called a verbatim attestation.

Notation below uses the actual types: `(CaseMask, NumMask, GenderMask)`. `ALL` means `CaseMask::ALL` only where explicitly named; otherwise I write `NOM|ACC`, `MASC|NEUT`, and so on. Gerunds and other non-agreeing forms use `(EMPTY, EMPTY, EMPTY)`.

## Executive findings

1. **Personal pronouns are entirely unimplemented.** `Pos::Pronoun` exists, but no pronoun is seeded. `него`, `нем`, `ней`, `них`, `ними`, `его`, `ее`, and `их` all become wildcard nouns. This breaks actual supplied sentences, including `от него самого`, `Его можно назвать`, and `их обобщения`.
2. **The `два/три/четыре` paucal rule documented in the design is absent from this module.** Ordinary agreement rejects `два элемента`; `три аксиомы` can instead unify through the wrong nominative/accusative-plural reading. Only oblique agreement such as `трем аксиомам` currently works.
3. **`третий` has a broken paradigm.** Every derived cell omits `ь`: `третего`, `третяя`, `третие`, etc. Correct input such as `третьего` is assigned the nonexistent lemma `третьий`.
4. **Reflexive participles use the verb `-сь` rule and retain a wildcard citation reading.** The generator emits nonexistent `содержащаясь` and `содержащиесь`, while real `содержащаяся` and `содержащиеся` fall through as wildcard nouns.
5. **Several productive noun rules create invalid forms:** `концев`, `образцев`, `узела`, `перестановк`, `доль`, `петль`, `дерева`, `путя`, `критерие`, and `задачою`.
6. **The fallback is unsafe for mathematical prose.** It recognizes neither most adjective endings nor gerunds, and otherwise returns a noun with `(ALL, BOTH, ALL)`. This both misses forms and creates unrestricted false attachment.
7. **Important core mathematical vocabulary is missing:** `нуль/ноль`, `метрика`, `мера`, `производная`, `переменная`, `предельный`, `многие`, plural `один`, and numerals from `пять` upward. Dynamic registration can repair some, but ordinary `analyze` does not invoke noun synthesis for unknown words.

## 1. Pronouns: absent, and personal versus possessive cannot be conflated

`Pos::Pronoun` is declared at `src/morph.rs:174`, but `seed_core_vocabulary` has no pronoun table (`src/morph.rs:981-1362`). Confirmed analyses of all of `него`, `нем`, `ней`, `них`, `ними`, `его`, `ее`, `их`, `они`, and `мы` are:

```text
Pos::Noun, (CaseMask::ALL, NumMask::BOTH, GenderMask::ALL)
```

This is not harmless ambiguity: it lets a pronoun masquerade as any nominal head and destroys case/government information.

### Required personal-pronoun readings

| Surface | Required reading(s) | Typical context |
|---|---|---|
| `его` | `(GEN\|ACC, SG, MASC\|NEUT)` | `нет его`, `вижу его` |
| `него` | `(GEN\|ACC, SG, MASC\|NEUT)` | `от него`, `за него` |
| `ее` / `её` | `(GEN\|ACC, SG, FEM)` | `от нее`, `за нее` after a preposition |
| `нее` / `неё` | `(GEN\|ACC, SG, FEM)` | `у нее`, `на нее` |
| `ему` | `(DAT, SG, MASC\|NEUT)` | bare dative |
| `нему` | `(DAT, SG, MASC\|NEUT)` | `к нему` |
| `им` | `(DAT, PL, ALL)` and `(INSTR, SG, MASC\|NEUT)` | `им известно` (dative plural); `доволен им` (instrumental singular) |
| `ним` | `(DAT, PL, ALL)` and `(INSTR, SG, MASC\|NEUT)` | `к ним`, `с ним` |
| `нем` | `(PREP, SG, MASC\|NEUT)` | `о нем` |
| `ей` | `(DAT\|INSTR, SG, FEM)` | bare forms: `ей довольна`, `доволен ей` |
| `ней` | `(DAT\|INSTR\|PREP, SG, FEM)` | `к ней`, `с ней`, `о ней` |
| `ею` | `(INSTR, SG, FEM)` | bare instrumental variant |
| `ими` | `(INSTR, PL, ALL)` | bare instrumental |
| `ними` | `(INSTR, PL, ALL)` | `с ними` |
| `их` | `(GEN\|ACC, PL, ALL)` | bare personal genitive/accusative |
| `них` | `(GEN\|ACC\|PREP, PL, ALL)` | `у них`, `за них`, `о них` |

Also needed are nominative `он/она/оно/они`, `мы`, and the remaining oblique forms. At minimum, `они` on supplied page 54 requires `(NOM, PL, ALL)`, and `мы` requires `(NOM, PL, ALL)` as a personal-pronoun reading.

### Possessive `его`, `ее`, `их` are indeclinable

For agreement with the possessed head, these forms should have an indeclinable-modifier slice `(CaseMask::ALL, NumMask::BOTH, GenderMask::ALL)`, **plus separate possessor metadata**:

| Possessive | Possessor features, not head-agreement features |
|---|---|
| `его` | singular masculine/neuter possessor |
| `ее` / `её` | singular feminine possessor |
| `их` | plural possessor |

The possessor features must not be placed directly into the ordinary head-agreement `Agr`: doing so would wrongly reject `его функции`, where the head is feminine. A separate possessor field or possessive lexical entry is needed.

The initial `н` belongs to the **personal** pronoun after a preposition, not to possessives:

- Personal: `о нем`, `к ней`, `с ними`, `о них`.
- Possessive: `о его пространстве`, `к ее аксиомам`, `о их свойствах`. The preposition governs the following noun, not the possessive.

Concrete supplied-corpus consequences:

- `Подмножества ... отличные от него самого` (`docs/kolmogorov-fomin-page.md:58`): `него` is personal `(GEN, SG, NEUT)` after `от`; `самого` must also have a `сам` reading `(GEN, SG, NEUT)`.
- `Его можно назвать пространством...` (`:59`): `Его` is personal accusative `(ACC, SG, NEUT)`, not possessive.
- `их обобщения` (`:27-28`): `их` is possessive and indeclinable; a personal `(GEN, PL)` reading is wrong here.

## 2. Numeral + noun government

Numerals are seeded at `src/morph.rs:1364-1431`. The design correctly states the required rule at `docs/kolmogorov-fomin-page.md:257-259`, but `morph.rs` has no paucal-government operation. `Agr::unify_modifier_with_head` only intersects case and number (`src/morph.rs:205-241`), so it cannot express the required numeral-plural/noun-genitive-singular mismatch.

### Exact required cells

| Phrase | Numeral `(CaseMask, NumMask, GenderMask)` | Noun `(CaseMask, NumMask, GenderMask)` |
|---|---|---|
| `два элемента` | `два`: `(NOM\|ACC, PL, MASC\|NEUT)` | `элемента`: `(GEN, SG, MASC)` |
| `две аксиомы` | `две`: `(NOM\|ACC, PL, FEM)` | `аксиомы`: `(GEN, SG, FEM)` |
| `три аксиомы` | `три`: `(NOM\|ACC, PL, ALL)` | `аксиомы`: `(GEN, SG, FEM)` |
| `двух элементов` | `двух`: `(GEN\|PREP, PL, ALL)`; genitive here | `элементов`: `(GEN, PL, MASC)` |
| `трех аксиом` | `трех`: `(GEN\|PREP, PL, ALL)`; genitive here | `аксиом`: `(GEN, PL, FEM)` |
| `трем аксиомам` | `трем`: `(DAT, PL, ALL)` | `аксиомам`: `(DAT, PL, FEM)` |
| `двум элементам` | `двум`: `(DAT, PL, ALL)` | `элементам`: `(DAT, PL, MASC)` |
| `двумя элементами` | `двумя`: `(INSTR, PL, ALL)` | `элементами`: `(INSTR, PL, MASC)` |
| `о двух элементах` | `двух`: prepositional plural | `элементах`: `(PREP, PL, MASC)` |
| `пять элементов` | `пять`: `(NOM\|ACC, PL, ALL)` | `элементов`: `(GEN, PL, MASC)` |
| `пяти элементов` | `пяти`: genitive plural | `элементов`: `(GEN, PL, MASC)` |
| `пяти элементам` | `пяти`: `(DAT, PL, ALL)` | `элементам`: `(DAT, PL, MASC)` |
| `пятью элементами` | `пятью`: `(INSTR, PL, ALL)` | `элементами`: `(INSTR, PL, MASC)` |

For animate accusatives, `двух/трех/четырех` additionally need accusative-plural readings. Mathematical objects are usually inanimate, but that should be a deliberate restriction rather than an accidental mask.

### Concrete current failures

- `два` is assigned `(NOM|ACC, PL, ALL)` at `src/morph.rs:1391-1397`. It must be restricted to `MASC|NEUT`; only `две` is feminine.
- `два элемента` intersects numeral `PL, NOM|ACC` with noun `SG, GEN` and returns `None`: a correct phrase is rejected.
- `три аксиомы` can unify with the noun's separate `(NOM|ACC, PL, FEM)` reading. That accepts the phrase for the wrong reason and does not enforce genitive singular.
- Because plural unification ignores gender, `два аксиомы` is not reliably rejected either.
- `трем аксиомам` is correct and covered by the existing test.
- A paucal adjective needs its own rule: `два различных элемента` has adjective `(GEN, PL, ALL)` but noun `(GEN, SG, MASC)`; `две различные точки` has adjective `(NOM|ACC, PL, ALL)` but noun `(GEN, SG, FEM)`.
- `5+` nominative/accusative requires genitive plural, not genitive singular. No `пять` paradigm exists to trigger either rule.

### Missing `один` plural and higher numerals

Only singular `один` is seeded (`src/morph.rs:1366-1385`). Required additions include:

| Surface | Expected numeral reading |
|---|---|
| `одни` | `(NOM\|ACC, PL, ALL)` |
| `одних` | `(GEN\|PREP, PL, ALL)`; also accusative for animates |
| `одним` | existing `(INSTR, SG, MASC\|NEUT)` **plus** `(DAT, PL, ALL)` |
| `одними` | `(INSTR, PL, ALL)` |

Currently `одних` and `одними` become adjectives with the bogus lemma `одний`; `одним` has only the singular instrumental reading. This affects standard mathematical wording such as `одних и тех же элементов`.

Also missing are `пять/пяти/пятью`, higher simple numerals, `оба/обе`, `полтора/полторы`, and quantifiers such as `несколько/нескольких` and `сколько/скольких`. These need cardinal-specific government, not generic adjective agreement.

## 3. Broken adjective and determiner paradigms

### 3.1 `третий`: every derived form is wrong

The generic soft-`-ий` logic at `src/morph.rs:672-769` strips `ий` to `трет` but never inserts the required soft sign. Confirmed generated versus required forms:

| Generated | Required | Expected `(CaseMask, NumMask, GenderMask)` |
|---|---|---|
| `третее` | `третье` | `(NOM\|ACC, SG, NEUT)` |
| `третяя` | `третья` | `(NOM, SG, FEM)` |
| `третюю` | `третью` | `(ACC, SG, FEM)` |
| `третего` | `третьего` | `(GEN\|ACC, SG, MASC\|NEUT)`; accusative is animate |
| `третему` | `третьему` | `(DAT, SG, MASC\|NEUT)` |
| `третим` | `третьим` | `(INSTR, SG, MASC\|NEUT)` |
| `третем` | `третьем` | `(PREP, SG, MASC\|NEUT)` |
| `третей` | `третьей` | `(GEN\|DAT\|INSTR\|PREP, SG, FEM)` |
| `третие` | `третьи` | `(NOM\|ACC, PL, ALL)` |
| `третих` | `третьих` | `(GEN\|PREP\|ACC, PL, ALL)`; accusative is animate |
| `третим` | `третьим` | `(DAT, PL, ALL)` |
| `третими` | `третьими` | `(INSTR, PL, ALL)` |

The citation `третий` itself is fine as `(NOM|ACC, SG, MASC)` for an inanimate head. Correct user input is still mishandled: `третье`, `третьей`, and `третьи` become wildcard nouns; `третьего`, `третьих`, and `третьим` are assigned the nonexistent lemma `третьий` by fallback. `третий` needs an irregular paradigm, not the ordinary soft-`ний` rule. This also affects fractions such as `одна третья` and `две третьих`.

### 3.2 `сам` is only a wildcard; `многие` and `предельный` are absent

`сам` is passed to the generic adjective synthesizer at `src/morph.rs:1238`, but it has no recognized citation suffix, so `src/morph.rs:682` returns only `сам` with `(ALL, BOTH, ALL)`. Required cells include:

- `сам`: `(NOM|ACC, SG, MASC)` for inanimate accusative.
- `само`: `(NOM|ACC, SG, NEUT)`; supplied `Само метрическое пространство` is nominative neuter.
- `сама`: `(NOM, SG, FEM)`; `саму`: `(ACC, SG, FEM)`.
- `самого`: `(GEN|ACC, SG, MASC|NEUT)`; supplied `от него самого` selects genitive neuter.
- `самому`: `(DAT, SG, MASC|NEUT)`; `самим`: `(INSTR, SG, MASC|NEUT)`; `самом`: `(PREP, SG, MASC|NEUT)`.
- `самой`: `(GEN|DAT|INSTR|PREP, SG, FEM)`.
- `сами`: `(NOM|ACC, PL, ALL)`; `самих`: `(GEN|PREP, PL, ALL)`; `самим`: `(DAT, PL, ALL)`; `самими`: `(INSTR, PL, ALL)`.

Currently `само` is a wildcard noun. `самого` has only the legitimate but different reading from `самый`, not the required `сам` reading.

Two other supplied-page words are missing:

- `Многие фундаментальные факты` (`docs/...:21`): `многие` should be a determiner/adjective `(NOM|ACC, PL, ALL)`, not a wildcard noun.
- `предельный переход` (`:18`): `предельный` should be `(NOM|ACC, SG, MASC)`, but nominative `-ый` is not a fallback ending and the adjective is not seeded.

## 4. Participles and gerunds

### 4.1 Reflexive participles: wrong suffix and wildcard ambiguity

`register_adj` at `src/morph.rs:835-862` first registers the unprocessed `-ся` lemma through the generic synthesizer. Since that form has no recognized adjective ending, it receives `(ALL, BOTH, ALL)`. The reflexive pass then applies `сь` after a vowel (`:848-854`), which is a verb rule, not a participle rule.

Confirmed for `содержащийся`:

```text
Participle (ALL, BOTH, ALL)                  -- spurious wildcard
Participle (NOM|ACC, SG, MASC)               -- legitimate citation reading
```

The same wildcard affects `являющийся`, `делящийся`, and `сходящийся`. It defeats the agreement-based attachment that the module is designed to provide.

Participles retain `-ся` after vowels. Concrete errors are:

| Generated | Required | Expected `(CaseMask, NumMask, GenderMask)` |
|---|---|---|
| `содержащаясь` | `содержащаяся` | `(NOM, SG, FEM)` |
| `содержащеесь` | `содержащееся` | `(NOM\|ACC, SG, NEUT)` |
| `содержащуюсь` | `содержащуюся` | `(ACC, SG, FEM)` |
| `содержащиесь` | `содержащиеся` | `(NOM\|ACC, PL, ALL)` |

The real required forms currently become wildcard nouns. Non-reflexive core forms such as `состоящая`, `определенной`, and `подчиненной` are generated correctly.

### 4.2 Fallback misses common participial endings

The fallback suffix list (`src/morph.rs:894-941`) omits at least:

- feminine oblique `-ой/-ей`;
- prepositional masculine/neuter `-ом/-ем`;
- nominative masculine `-ый/-ий/-ой`;
- nominative/accusative soft plural `-ие`;
- short passive/participial forms as a distinct class.

Thus an unregistered `заданной` should be `(GEN|DAT|INSTR|PREP, SG, FEM)` but becomes a wildcard noun. `разбитого` can receive an adjective reading but is not recognized as a participle because the classifier only checks `ющ/ащ/ящ/вш/нн` (`:916-924`), omitting passive `-н-`, `-т-`, and present passive `-ем-/-им-` patterns.

Supplied page 54 contains `введено расстояние` (`docs/...:25`). `введено` is not seeded and becomes a wildcard noun; it needs a short passive reading `(NOM, SG, NEUT)`, with `введена` `(NOM, SG, FEM)` and `введены` `(NOM, PL, ALL)`.

### 4.3 Only three gerunds exist

Only `положив`, `полагая`, and `обобщая` are registered (`src/morph.rs:1352-1361`), and all correctly have `(EMPTY, EMPTY, EMPTY)` with `Pos::Gerund`. There is no gerund fallback.

Required mathematical gerund patterns include:

- imperfective `-я`: `рассматривая`, `используя`, `решая`, `считая`, `доказывая`, `подставляя`;
- perfective `-в`: `разделив`, `умножив`, `сложив`, `получив`, `доказав`, `показав`, `обозначив`;
- `-тя`: `вычтя`.

All should be `Pos::Gerund`, `(EMPTY, EMPTY, EMPTY)`. Confirmed current behavior is worse than simple absence: `рассматривая` and `решая` are misanalyzed as feminine nominative adjectives with bogus lemmas `рассматривый` and `решый`; `используя`, `разделив`, `умножив`, `сложив`, `вычтя`, `доказав`, and `получив` become wildcard nouns. Gerund recognition must precede the `-ая` adjective fallback.

## 5. Concrete noun stem and ending defects

### 5.1 Special `конец/образец` stems produce the wrong genitive plural

At `src/morph.rs:558-573`, the fleeting-vowel stem is reused for the genitive plural and then receives the generic `-ц → -ев` rule.

| Generated | Required | Expected mask |
|---|---|---|
| `концев` | `концов` | `(GEN, PL, MASC)` |
| `образцев` | `образцов` | `(GEN, PL, MASC)` |

Their singular obliques `конца/образца`, `концу/образцу`, etc. are correct. The genitive plural needs its own full form rather than the reduced-stem plus generic ending.

### 5.2 `узел`: fleeting `е` is retained throughout

There is no special stem for `узел` in the consonant-final rule. Generated `узела`, `узелу`, `узелом`, `узеле`, `узелов`, `узелам`, `узелами`, `узлах`'s counterpart `узелах` are wrong. Required forms are:

| Required | Expected mask |
|---|---|
| `узла` | `(GEN, SG, MASC)` |
| `узлу` | `(DAT, SG, MASC)` |
| `узлом` | `(INSTR, SG, MASC)` |
| `узле` | `(PREP, SG, MASC)` |
| `узлы` | `(NOM\|ACC, PL, MASC)` |
| `узлов` | `(GEN, PL, MASC)` |
| `узлам` | `(DAT, PL, MASC)` |
| `узлами` | `(INSTR, PL, MASC)` |
| `узлах` | `(PREP, PL, MASC)` |

Only nominative/accusative singular `узел` and nominative plural `узлы` are correct. `узел` is standard graph/knot vocabulary and should be a dedicated fleeting-vowel class member.

### 5.3 Default `-а` genitive plural omits inserted vowels

The default at `src/morph.rs:433-452` uses the bare stem. Existing exceptions correctly cover `точек`, `стрелок`, `скобок`, `ошибок`, `клеток`, and `связок`, but the list is far from sufficient.

| Generated | Required | Expected mask |
|---|---|---|
| `перестановк` | `перестановок` | `(GEN, PL, FEM)` |
| `подстановк` | `подстановок` | `(GEN, PL, FEM)` |
| `цепочк` | `цепочек` | `(GEN, PL, FEM)` |
| `оценк` | `оценок` | `(GEN, PL, FEM)` |
| `решетк` | `решеток` / `решёток` | `(GEN, PL, FEM)` |
| `разметк` | `разметок` | `(GEN, PL, FEM)` |

`перестановка`, `подстановка`, and `цепочка` are especially relevant to permutation/group-theory problem language. The rest of these paradigms are mostly regular; the defect is specifically the zero-ending genitive plural.

### 5.4 Default `-я` genitive plural always adds `ь`

The rule at `src/morph.rs:456-467` emits `{stem}ь` indiscriminately.

| Generated | Required | Expected mask |
|---|---|---|
| `доль` | `долей` | `(GEN, PL, FEM)` |
| `петль` | `петель` | `(GEN, PL, FEM)` |
| `статьь` | `статей` | `(GEN, PL, FEM)` |

The same blanket rule will fail other `Cья/Cля/Cня` nouns. A lexical genitive-plural exception or a real phonological class is needed. The alternate instrumental `-ею` is also absent for this declension, although `-ей` is present.

### 5.5 `дерево` and `звено`: the whole plural stem is irregular

The generic `-о` rule (`src/morph.rs:468-483`) produces `дерева`, `дерев`, `деревам`, `деревами`, `деревах` and analogous `звена`, `звен`, etc. Required mathematical-graph forms are:

| Lemma | Required plural forms and masks |
|---|---|
| `дерево` | `деревья` `(NOM\|ACC, PL, NEUT)`, `деревьев` `(GEN, PL, NEUT)`, `деревьям` `(DAT, PL, NEUT)`, `деревьями` `(INSTR, PL, NEUT)`, `деревьях` `(PREP, PL, NEUT)` |
| `звено` | `звенья` `(NOM\|ACC, PL, NEUT)`, `звеньев` `(GEN, PL, NEUT)`, `звеньям` `(DAT, PL, NEUT)`, `звеньями` `(INSTR, PL, NEUT)`, `звеньях` `(PREP, PL, NEUT)` |

Existing special genitive plurals `чисел`, `колец`, `полуколец`, `ядер`, and `ребер` are correct, but they do not address plural stem changes.

### 5.6 `путь` cannot use the ordinary masculine `-ь` rule

The masculine soft rule at `src/morph.rs:532-555` generates `путя`, `путю`, and `путе`. Required singular forms are:

- `пути`: `(GEN, SG, MASC)`, `(DAT, SG, MASC)`, and `(PREP, SG, MASC)`;
- `путем`: `(INSTR, SG, MASC)`;
- `путь`: `(NOM|ACC, SG, MASC)` for an inanimate path.

The same surface `пути` also has `(NOM|ACC, PL, MASC)`. The generated plural `пути/путей/путям/путями/путях` is otherwise appropriate. `путь` is important for graph, topology, and Arnold-style problem language.

### 5.7 Extra invalid prepositional form for `-ий` nouns

For every masculine `-й` noun, `src/morph.rs:523` first adds `{stem}е`; `:524-526` then adds `{stem}и` for stems ending in `и`. Consequently `критерий` gets both:

- invalid `критерие` `(PREP, SG, MASC)`;
- correct `критерии` `(PREP, SG, MASC)`.

Only `критерии` should be emitted. The ordinary prepositional `случае` is correct.

### 5.8 Invalid instrumental alternatives after hushers and `ц`

The `-а` rule chooses the primary instrumental ending correctly in many cases, but then unconditionally adds `{stem}ою` at `src/morph.rs:441`. Confirmed invalid alternatives include:

| Generated | Required alternate | Mask |
|---|---|---|
| `задачою` | `задачею` | `(INSTR, SG, FEM)` |
| `границою` | `границею` | `(INSTR, SG, FEM)` |

The primary `задачей` and `границей` are already correct. The alternate must agree with the chosen `-ей/-ой` series: `-ею` after an unstressed husher/`ц` ending, `-ою` for `-ой`. A stress-blind universal `-ою` is invalid.

### 5.9 Locative `-у` coverage is incomplete

Only `ряд` and `шар` get an additional prepositional `-у` (`src/morph.rs:590-592`). A concrete seeded omission is:

- `виду`: currently only `(DAT, SG, MASC)`; it also needs `(PREP, SG, MASC)` for `иметь в виду`.

Likewise, if `угол` is registered, `в углу` requires prepositional `углу`, not only dative `углу`. These are semantic locative exceptions and should not replace ordinary forms such as `в виде` or `в угле` where those are intended.

### 5.10 Animacy is only partially implemented

The `animate` flag handles consonant-final masculines and `-а` nouns, but not several other declensions. For example, with `animate=true`, masculine `-й` still gets `NOM|ACC` on `герой` and `герои`; required animate forms are:

- `герой`: `(NOM, SG, MASC)`; `героя`: `(ACC, SG, MASC)` as well as genitive;
- `герои`: `(NOM, PL, MASC)`; `героев`: `(ACC, PL, MASC)` as well as genitive.

Similar accusative-genitive syncretism is missing for animate masculine `-ь`, and animate `-я/-ия` plural accusatives are incorrectly left as `NOM|ACC`. This is lower priority for inanimate mathematical objects but is a real API-level bug because `synthesize_noun_paradigm` publicly accepts `animate`.

## 6. Missing mathematical Russian forms

The static noun table is at `src/morph.rs:1052-1161`. Unknown nouns do **not** get their paradigm synthesized; except for the special `-ство` fallback, they become `(ALL, BOTH, ALL)` at `src/morph.rs:972-977`. Therefore “the generator could handle this if explicitly registered” does not make the current analyzer accept it correctly.

Representative confirmed or directly implied gaps:

| Surface | Required reading | Current behavior |
|---|---|---|
| `нулю` | noun `(DAT, SG, MASC)` | wildcard noun; needed by documented `равен нулю` |
| `нуля` | noun `(GEN, SG, MASC)` | wildcard noun |
| `нолю` | noun `(DAT, SG, MASC)` | wildcard noun |
| `метрике` | noun `(DAT\|PREP, SG, FEM)` | wildcard noun |
| `метрикой` | noun `(INSTR, SG, FEM)` | wildcard noun |
| `мерой` | noun `(INSTR, SG, FEM)` | wildcard noun |
| `подгруппой` | noun `(INSTR, SG, FEM)` | wildcard noun; basic Kourovka vocabulary |
| `автоморфизмов` | noun `(GEN, PL, MASC)` | wildcard noun; basic Kourovka vocabulary |
| `производная` | **noun** `(NOM, SG, FEM)` | fallback adjective `производный`, not a noun |
| `производной` | noun `(GEN\|DAT\|INSTR\|PREP, SG, FEM)` | wildcard noun |
| `переменная` | **noun** `(NOM, SG, FEM)` | fallback participle `переменный`, not a noun |
| `переменной` | noun `(GEN\|DAT\|INSTR\|PREP, SG, FEM)` | wildcard noun |
| `циклической` | adjective `(GEN\|DAT\|INSTR\|PREP, SG, FEM)` | wildcard noun |
| `нильпотентной` | adjective `(GEN\|DAT\|INSTR\|PREP, SG, FEM)` | wildcard noun |
| `разрешимой` | adjective `(GEN\|DAT\|INSTR\|PREP, SG, FEM)` | wildcard noun |
| `абелевой` | possessive adjective `(GEN\|DAT\|INSTR\|PREP, SG, FEM)` | wildcard noun |

Many of these are regular after explicit `register_noun`/`register_adj`; `абелев` fits the existing possessive-adjective branch. The defects here are missing static entries and missing fallback coverage. By contrast, explicit registration of `узел`, `путь`, `дерево`, `перестановка`, and `доля` still produces the wrong forms documented above.

Other high-value mathematical noun omissions include `ряд` (despite special code for `ряду`), `решение`, `значение`, `единица`, `матрица`, `вектор`, `граф`, `вершина`, `дерево`, `путь`, `окружность`, `площадь`, `периметр`, `многочлен`, `интеграл`, `идеал`, `автоморфизм`, and `гомоморфизм`. Their absence should be measured against the actual target corpora rather than patched as isolated surface strings.

## 7. Preposition forms and government

`preposition_cases` knows `безо`, `надо`, `передо`, and `подо` (`src/morph.rs:775-782`), but the seed list omits them (`:982-997`). Confirmed results:

| Surface | Required preposition case | Current behavior |
|---|---|---|
| `безо` | `GEN` | wildcard noun |
| `надо` | `INSTR` | wildcard noun |
| `передо` | `INSTR` | wildcard noun |
| `подо` | `ACC\|INSTR` | wildcard noun |

`обо` and `ото` are seeded and work. Also absent from both the table and seed are common mathematical/proof prepositions:

- `после`: `GEN`;
- `благодаря`: `DAT`;
- `согласно`: `DAT`;
- `вопреки`: `DAT`.

Their preposition `Agr` should use `(required_case, NumMask::BOTH, GenderMask::ALL)`, with `Pos::Preposition`, as in the existing table.

## 8. Stress and `ё`

`normalize_ru` strips stress marks and folds `ё → е` (`src/morph.rs:293-310`). Folding for **lookup keys** is useful and makes `трех/трёх` or `ее/её` matching straightforward. The problem is that normalized strings are also stored as lemmas and emitted as generated surfaces (`:335`, `:631`, `:821-831`). Consequences:

- Canonical generation cannot preserve `чётный`, `нечётный`, `счётный`, `порождённый`, `подчинённый`, `определённый`, `исключённый`, `её`, or `всё`; all are emitted with `е`. Unyotted Russian is often acceptable, so this is primarily a canonical-output and distinction problem, not automatically an inflection error.
- `все` and `всё` collapse to one lookup key. At present `всё` can only obtain the `весь` determiner reading; a separate neuter pronoun reading is absent. Multiple part-of-speech readings must survive normalization.
- Stress information is discarded before generation, so stress-sensitive spelling cannot be recovered. The unconditional `-ою` bug above is one example. Genitive plurals such as `концов` additionally require lexical exceptions, not just stress guessing.
- Any eventual pronoun implementation must normalize `её` and `ее` to the same key while retaining both personal and possessive readings.

A sound design is to keep a canonical `ё`-preserving lemma/surface for output and a separate folded key for lookup. Stress marks may be accepted as hints, but irregular paradigms should remain explicit.

## 9. Fallback and mask-level hazards

1. **Unknown wildcard nouns poison agreement.** `src/morph.rs:972-977` returns every case, number, and gender. This is why missing pronouns, gerunds, and mathematical vocabulary do not fail closed; they can attach anywhere.
2. **The adjective fallback is incomplete and asymmetric.** It omits common endings listed in §4.2. Its plural `ых/их` readings also omit animate accusative, whereas the full adjective synthesizer includes accusative (`:895-913` versus `:753-759`).
3. **Correct forms can receive bogus lemmas.** Examples confirmed above include `третьего → третьий`, `одних → одний`, `рассматривая → рассматривый`, and `решая → решый`.
4. **Unioning masks loses correlations.** `unify_readings_with_head` and `unify_mod_and_noun` independently union cases, numbers, and genders (`src/morph.rs:245-280`). If compatible readings are `(NOM, SG, FEM)` and `(GEN, PL, ALL)`, the accumulated slice can describe `NOM PL` or `GEN SG` even when neither came from the same successful reading. Keeping individual successful slices, or a relation rather than a single cross-product mask, is safer for attachment decisions.
5. **The tests are optimistic-path tests only.** Add negative tests for `два аксиомы`, positive paucal tests for `два элемента` and `две различные точки`, personal/possessive pronoun tests, all `третий` cells, reflexive participles after vowels, and every generated surface against a small exception table.

## Recommended repair order

1. Implement closed-class personal and possessive pronouns with distinct lexical identities and preposition-sensitive `н-` forms.
2. Implement cardinal government as a dedicated NP operation: `2/3/4 + GEN SG` in nominative/accusative, `5+ + GEN PL`, and direct plural agreement in oblique cases. Correct `два` to `MASC|NEUT` and complete `один`.
3. Replace `третий` with an explicit paradigm; fix reflexive participles to invariant `-ся` and remove their wildcard citation reading.
4. Move to lexical paradigm classes/exceptions for fleeting vowels and irregular plurals rather than growing the single `special_gen_pl` map indefinitely. Immediately cover `узел`, `путь`, `конец`, `образец`, `дерево`, `звено`, and the listed genitive plurals.
5. Add gerund recognition before adjective fallback, complete participial endings, and stop returning unrestricted nominal readings for recognized non-noun suffixes.
6. Seed missing mathematical vocabulary from tokenized Kolmogorov–Fomin, Arnold, and Kourovka corpora, with exact-surface regression tests for every exception.
