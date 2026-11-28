#!/usr/bin/env python3
"""Export Drussky's mathematical readings and inflection tables for Lean.

Run with --drussky-dir pointing to Drussky or its Resources directory.
Cell order is case, number, gender, animacy (innermost index varies fastest).
An exact gloss or lemma without a paradigm carries zero agreement evidence.
"""
import argparse
from collections import defaultdict
import json
from itertools import takewhile
from pathlib import Path
import re
import unicodedata


CASES = ("nom", "gen", "dat", "acc", "instr", "prep")
GENDERS = ("m", "f", "n")
NUMBERS = ("sg", "pl")
WORD = re.compile("[а-яё]+")
# These mathematical headwords have the same endings as the indicated
# attested model. This overlay supplies paradigms for words missing in Drussky.
ANALOGIES = {
    "слово": "множество подмножество семейство тождество равенство",
    "чтение": "объединение пересечение дополнение обозначение соотношение определение",
    "соль": "разность совокупность двойственность",
    "система": "группа буква формула сторона замена",
    "аргумент": "символ закон принцип",
    "новый": "собственный отличный произвольный прописный малый данный порождённый некоторый выбранный исходный взятый",
    "простой": "пустой основной",
    "русский": "симметрический теоретический",
}
# Case-bearing suppletive determiner absent from Drussky's paradigm tables.
# The reverse morphology index there groups всё and все under весь.
VES = {
    "nom-m": "весь", "nom-f": "вся", "nom-n": "всё", "nom-pl": "все",
    "gen-m": "всего", "gen-f": "всей", "gen-n": "всего", "gen-pl": "всех",
    "dat-m": "всему", "dat-f": "всей", "dat-n": "всему", "dat-pl": "всем",
    "acc-m": "весь / всего", "acc-f": "всю", "acc-n": "всё", "acc-pl": "все / всех",
    "instr-m": "всем", "instr-f": "всей / всею", "instr-n": "всем", "instr-pl": "всеми",
    "prep-m": "всём", "prep-f": "всей", "prep-n": "всём", "prep-pl": "всех",
}
# Один has the same agreement cells but an irregular citation form.
ODIN = {
    "nom-m": "один", "nom-f": "одна", "nom-n": "одно", "nom-pl": "одни",
    "gen-m": "одного", "gen-f": "одной", "gen-n": "одного", "gen-pl": "одних",
    "dat-m": "одному", "dat-f": "одной", "dat-n": "одному", "dat-pl": "одним",
    "acc-m": "один / одного", "acc-f": "одну", "acc-n": "одно", "acc-pl": "одни / одних",
    "instr-m": "одним", "instr-f": "одной / одною", "instr-n": "одним", "instr-pl": "одними",
    "prep-m": "одном", "prep-f": "одной", "prep-n": "одном", "prep-pl": "одних",
}
# Like русск-ий, participles in -щ-ий take и in the instrumental and
# plural. After щ, the unstressed vowel in -ого, -ому, -ой, -ом, -ое is е.
PARTICIPLES = ("содержащий", "содержащийся", "принадлежащий", "состоящий")
SIBILANT_ENDINGS = {"ого": "его", "ому": "ему", "ой": "ей", "ом": "ем", "ое": "ее"}

# Ordinary verb forms used by the chapter, without nominal agreement.
VERBS = {
    "нести": "нёс несла несло несли",
    "входить": "входит входят",
    "состоять": "состоит состоят",
    "обозначать": "обозначать обозначаем",
    "принадлежать": "принадлежит принадлежат",
    "содержать": "содержит содержат",
    "содержаться": "содержится содержатся",
    "называть": "называем",
    "называться": "называется называются",
    "назвать": "назовем назовём",
    "писать": "пишем",
    "рассмотреть": "рассмотрим",
}


# Productive paradigms available to explicit local definitions. The signature
# is the ending of the new citation form, or a class of compatible consonants.
MODELS = {
    "аргумент": "hard", "кот": "hard", "ученик": "velar",
    "система": "а", "станция": "ия", "слово": "о", "чтение": "ие",
    "соль": "ь", "читатель": "тель",
    "новый": "ый", "простой": "ой", "русский": "кий",
}


def commonprefix(forms):
    return "".join(chars[0] for chars in takewhile(lambda row: len(set(row)) == 1, zip(*forms)))


def key(value):
    return unicodedata.normalize("NFC", value.lower().replace("\u0301", "")).strip()


def mask(case, numbers, genders, animacies):
    return sum(
        1 << (((CASES.index(case) * 2 + NUMBERS.index(n)) * 3 + GENDERS.index(g)) * 2 + a)
        for n in numbers for g in genders for a in animacies
    )


def cells(lemma, word):
    """Iterate individual spellings, retaining both accusative alternatives."""
    for cell, raw in word["forms"].items():
        variants = [key(x) for x in raw.split("/")]
        case, _, col = cell.partition("-")
        for i, form in enumerate(variants):
            if not WORD.fullmatch(form):
                continue
            pos = word["pos"]
            if pos == "noun":
                bits = mask(case, [col], [word["gender"]], [int(word["animate"])])
            elif pos in {"adj", "poss"}:
                animacies = (0, 1)
                if case == "acc" and col in ("m", "pl"):
                    # Drussky's ordering is nominative / genitive; check this
                    # before assigning the two readings different animacies.
                    assert variants == [key(word["forms"][c + "-" + col]) for c in ("nom", "gen")]
                    animacies = [i]
                bits = mask(case, ["pl" if col == "pl" else "sg"],
                            GENDERS if col == "pl" else [col], animacies)
            elif pos == "pron" and case in CASES:
                number = "pl" if lemma in {"мы", "вы", "они"} else "sg"
                gender = {"он": ["m"], "она": ["f"], "оно": ["n"]}.get(lemma, GENDERS)
                bits = mask(case, [number], gender, (0, 1))
            else:
                bits = 0
            yield form, bits


def read_data(directory):
    def load(stem):
        return json.loads((directory / (stem + ".json")).read_text(encoding="utf-8"))
    math, paradigms, morphology = (load(n) for n in ("math", "paradigms", "morphology"))
    lexicon = defaultdict(lambda: defaultdict(int))
    known = set()

    def add(lemma, pos, form, bits=0):
        if not WORD.fullmatch(form):
            raise ValueError(f"Expected a word, got {form!r}")
        lexicon[lemma, pos][form] |= bits
        known.add(form)

    domain = set()
    for passage in math["texts"]:
        domain.update(WORD.findall(key(passage["text"])))
        domain.update(map(key, passage["glosses"]))

    # Include mathematical words, paradigms used as inflectional models, and
    # representative animate nouns for accusative agreement.
    words = {**paradigms["words"], "весь": {"pos": "adj", "forms": VES},
             "один": {"pos": "adj", "forms": ODIN}}
    wanted = set(ANALOGIES) | set(MODELS) | {"ученик", "кот", "читатель", "весь", "один", "книга"}
    for lemma, word in words.items():
        forms = list(cells(lemma, word))
        if lemma in wanted or any(form in domain for form, _ in forms):
            for form, bits in forms:
                add(lemma, word["pos"], form, bits)

    for model, lemmas in ANALOGIES.items():
        word = words[model]
        forms = list(cells(model, word))
        stem = commonprefix([form for form, _ in forms])
        ending = model[len(stem):]
        for lemma in lemmas.split():
            if not lemma.endswith(ending):
                raise ValueError(f"{lemma} does not inflect like {model}")
            new_stem = lemma.removesuffix(ending)
            for form, bits in forms:
                add(lemma, word["pos"], new_stem + form[len(stem):], bits)

    for lemma in PARTICIPLES:
        postfix = "ся" if lemma.endswith("ся") else ""
        stem = lemma.removesuffix(postfix).removesuffix("ий")
        for form, bits in cells("русский", words["русский"]):
            ending = form.removeprefix("русск")
            add(lemma, "adj", stem + SIBILANT_ENDINGS.get(ending, ending) + postfix, bits)

    for lemma, forms in VERBS.items():
        for form in [lemma, *forms.split()]:
            add(lemma, "verb", form)

    # Exact non-paradigm readings: a gloss can attest a spelling without
    # supplying a lemma or a case. Never grant such a form a case mask.
    for form, lemma in morphology["forms"].items():
        if form in domain or lemma in domain:
            add(lemma, morphology["lemmas"][lemma]["pos"], form)
    for lemma, record in morphology["lemmas"].items():
        if lemma in domain and WORD.fullmatch(lemma):
            add(lemma, record["pos"], lemma)
    for form in domain - known:
        if WORD.fullmatch(form):
            add(form, "surface", form)
    models = []
    for model, signature in MODELS.items():
        word = words[model]
        stem = commonprefix([form for form, _ in cells(model, word)])
        models.append(f"{model} {word['pos']} {stem} {signature}")
    return lexicon, models


def render(lexicon, models):
    # Repeated agreement masks are interned once. One UTF-8 string per table
    # avoids elaborating a large tree of applications on each build.
    masks = sorted({bits for forms in lexicon.values() for bits in forms.values()})
    indices = {bits: i for i, bits in enumerate(masks)}
    rows = []
    for (lemma, pos), forms in sorted(lexicon.items()):
        packed = " ".join(
            form if bits == 0 else f"{form}:{indices[bits]}"
            for form, bits in sorted(forms.items())
        )
        rows.append(f"{lemma} {pos} {packed}")
    return ('/-! Generated by `scripts/export_drussky_lexicon.py` from Drussky.\n'
            'Rows contain a lemma, part of speech, and forms with optional agreement-mask indices. -/\n'
            'namespace Ochevidnost.Morphology.Data\n\n'
            + 'def masks : Array (BitVec 72) := #[' + ', '.join(map(str, masks)) + ']\n\n'
            + 'def models : String := r#"' + '\n'.join(models) + '"#\n\n'
            + 'def rows : String := r#"' + '\n'.join(rows) + '"#\n\n'
            + 'end Ochevidnost.Morphology.Data\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--drussky-dir", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=Path("lean/Ochevidnost/MorphologyData.lean"))
    args = parser.parse_args()
    directory = args.drussky_dir
    if (directory / "Resources").is_dir():
        directory /= "Resources"
    args.output.write_text(render(*read_data(directory)), encoding="utf-8")


if __name__ == "__main__":
    main()
