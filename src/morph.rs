//! Russian inflectional morphology, dynamic paradigm synthesis, and packed
//! `(CaseMask, NumMask, GenderMask)` agreement unification for mathematical prose.
//!
//! Ported and extended from rule-based Russian lemmatization and 3-declension
//! paradigm tables to emit full grammatical feature bitmasks rather than bare
//! headwords, and to synthesize all inflected forms dynamically when new
//! mathematical notions or adjectives are defined mid-text.

use std::collections::HashMap;

/// 6-bit mask of Russian grammatical cases.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct CaseMask(pub u8);

impl CaseMask {
    pub const EMPTY: Self = Self(0);
    pub const NOM: Self = Self(1 << 0);
    pub const GEN: Self = Self(1 << 1);
    pub const DAT: Self = Self(1 << 2);
    pub const ACC: Self = Self(1 << 3);
    pub const INSTR: Self = Self(1 << 4);
    pub const PREP: Self = Self(1 << 5);
    pub const ALL: Self = Self(0b0011_1111);
    pub const NOM_ACC: Self = Self(Self::NOM.0 | Self::ACC.0);
    pub const OBLIQUE: Self = Self(Self::GEN.0 | Self::DAT.0 | Self::INSTR.0 | Self::PREP.0);

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn inter(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0 && other.0 != 0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

impl std::fmt::Debug for CaseMask {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut names = Vec::new();
        for (bit, name) in [
            (Self::NOM, "nom"),
            (Self::GEN, "gen"),
            (Self::DAT, "dat"),
            (Self::ACC, "acc"),
            (Self::INSTR, "instr"),
            (Self::PREP, "prep"),
        ] {
            if self.contains(bit) {
                names.push(name);
            }
        }
        if names.is_empty() {
            write!(f, "∅")
        } else {
            write!(f, "{}", names.join("|"))
        }
    }
}

/// 2-bit mask of Russian grammatical number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct NumMask(pub u8);

impl NumMask {
    pub const EMPTY: Self = Self(0);
    pub const SG: Self = Self(1 << 0);
    pub const PL: Self = Self(1 << 1);
    pub const BOTH: Self = Self(0b11);

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn inter(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0 && other.0 != 0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

impl std::fmt::Debug for NumMask {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match (self.contains(Self::SG), self.contains(Self::PL)) {
            (true, true) => write!(f, "sg|pl"),
            (true, false) => write!(f, "sg"),
            (false, true) => write!(f, "pl"),
            (false, false) => write!(f, "∅"),
        }
    }
}

/// 3-bit mask of Russian grammatical gender.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct GenderMask(pub u8);

impl GenderMask {
    pub const EMPTY: Self = Self(0);
    pub const MASC: Self = Self(1 << 0);
    pub const FEM: Self = Self(1 << 1);
    pub const NEUT: Self = Self(1 << 2);
    pub const MASC_NEUT: Self = Self(Self::MASC.0 | Self::NEUT.0);
    pub const ALL: Self = Self(0b111);

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn inter(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0 && other.0 != 0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

impl std::fmt::Debug for GenderMask {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut out = Vec::new();
        if self.contains(Self::MASC) {
            out.push("m");
        }
        if self.contains(Self::FEM) {
            out.push("f");
        }
        if self.contains(Self::NEUT) {
            out.push("n");
        }
        if out.is_empty() {
            write!(f, "-")
        } else {
            write!(f, "{}", out.join("|"))
        }
    }
}

/// Part of speech in mathematical Russian.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Pos {
    Noun,
    Adj,
    ShortAdj,
    Participle,
    Determiner,
    Pronoun,
    Numeral,
    Verb,
    Gerund,
    Preposition,
    Conjunction,
    Particle,
    Adverb,
}

/// Packed agreement slice `(cases, nums, genders)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Agr {
    pub cases: CaseMask,
    pub nums: NumMask,
    pub genders: GenderMask,
}

impl Agr {
    pub const fn new(cases: CaseMask, nums: NumMask, genders: GenderMask) -> Self {
        Self {
            cases,
            nums,
            genders,
        }
    }

    /// Unify modifier (adjective / determiner / participle) with a nominal head.
    /// In Russian plural cells, gender distinctions neutralize on adjectives and
    /// participles, so plural intersection succeeds whenever `cases` and `PL`
    /// overlap, preserving the head noun's lexical gender.
    #[inline]
    pub fn unify_modifier_with_head(mod_agr: Self, head_agr: Self) -> Option<Self> {
        let cases = mod_agr.cases.inter(head_agr.cases);
        if cases.is_empty() {
            return None;
        }
        let nums = mod_agr.nums.inter(head_agr.nums);
        if nums.is_empty() {
            return None;
        }
        let sg_genders = if nums.contains(NumMask::SG) {
            mod_agr.genders.inter(head_agr.genders)
        } else {
            GenderMask::EMPTY
        };
        let has_sg = nums.contains(NumMask::SG) && !sg_genders.is_empty();
        let has_pl = nums.contains(NumMask::PL);
        if !has_sg && !has_pl {
            return None;
        }
        let final_nums = match (has_sg, has_pl) {
            (true, true) => NumMask::BOTH,
            (true, false) => NumMask::SG,
            (false, true) => NumMask::PL,
            (false, false) => unreachable!(),
        };
        let final_genders = if has_sg && !has_pl {
            sg_genders
        } else {
            head_agr.genders
        };
        Some(Self {
            cases,
            nums: final_nums,
            genders: final_genders,
        })
    }

    /// Unify all morphological readings of a modifier token against a head `Agr`,
    /// unioning every compatible narrowed `(cases, nums, genders)` slice.
    pub fn unify_readings_with_head(mods: &[MorphReading], head_agr: Self) -> Option<Self> {
        let mut acc: Option<Self> = None;
        for mr in mods {
            if let Some(u) = Self::unify_modifier_with_head(mr.agr, head_agr) {
                acc = Some(match acc {
                    None => u,
                    Some(prev) => Self {
                        cases: prev.cases.union(u.cases),
                        nums: prev.nums.union(u.nums),
                        genders: prev.genders.union(u.genders),
                    },
                });
            }
        }
        acc
    }

    /// Unify all readings of a modifier token against all readings of a head noun token,
    /// returning every compatible `(cases, nums, genders)` slice in deterministic order.
    pub fn unify_mod_and_noun(mods: &[MorphReading], heads: &[MorphReading]) -> Option<Self> {
        let mut acc: Option<Self> = None;
        for hr in heads {
            if hr.pos != Pos::Noun {
                continue;
            }
            if let Some(u) = Self::unify_readings_with_head(mods, hr.agr) {
                acc = Some(match acc {
                    None => u,
                    Some(prev) => Self {
                        cases: prev.cases.union(u.cases),
                        nums: prev.nums.union(u.nums),
                        genders: prev.genders.union(u.genders),
                    },
                });
            }
        }
        acc
    }
}

/// One morphological reading of a Russian token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MorphReading {
    pub lemma: String,
    pub pos: Pos,
    pub agr: Agr,
}

/// Canonicalize a Russian word for dictionary lookup: lowercase, strip acute
/// stress marks (`U+0301`), and fold `ё` → `е`.
pub fn normalize_ru(word: &str) -> String {
    let mut out = String::with_capacity(word.len());
    for ch in word.chars() {
        if ch == '\u{0301}' || ch == '\u{0300}' {
            continue;
        }
        for lc in ch.to_lowercase() {
            if lc == 'ё' {
                out.push('е');
            } else {
                out.push(lc);
            }
        }
    }
    out
}

fn is_vowel(c: char) -> bool {
    matches!(c, 'а' | 'е' | 'и' | 'о' | 'у' | 'ы' | 'э' | 'ю' | 'я')
}

fn is_velar(c: char) -> bool {
    matches!(c, 'к' | 'г' | 'х')
}

fn is_hushing(c: char) -> bool {
    matches!(c, 'ж' | 'ш' | 'ч' | 'щ')
}

fn is_velar_or_hushing(c: char) -> bool {
    is_velar(c) || is_hushing(c)
}

/// Synthesize the 12 case-number forms of an inanimate or animate Russian noun
/// from its nominative singular headword and gender, returning `(surface, Agr)`.
pub fn synthesize_noun_paradigm(
    lemma_raw: &str,
    gender: GenderMask,
    animate: bool,
) -> Vec<(String, Agr)> {
    let lemma = normalize_ru(lemma_raw);
    let mut cells: Vec<(String, CaseMask, NumMask)> = Vec::with_capacity(12);

    // Special irregular / fleeting-vowel stems common in mathematics:
    let special_gen_pl: Option<&str> = match lemma.as_str() {
        "точка" => Some("точек"),
        "число" => Some("чисел"),
        "кольцо" => Some("колец"),
        "полукольцо" => Some("полуколец"),
        "ядро" => Some("ядер"),
        "ребро" => Some("ребер"),
        "стрелка" => Some("стрелок"),
        "скобка" => Some("скобок"),
        "ошибка" => Some("ошибок"),
        "клетка" => Some("клеток"),
        "связка" => Some("связок"),
        "буква" => Some("букв"),
        "прямая" => None, // substantivized adjective handled below
        _ => None,
    };

    // Substantivized feminine adjectives like `прямая`, `кривая`, `производная`, `переменная`:
    if lemma.ends_with("ая") && gender == GenderMask::FEM {
        let stem = lemma.strip_suffix("ая").unwrap();
        let y_or_i = if stem.chars().last().is_some_and(is_velar_or_hushing) {
            "и"
        } else {
            "ы"
        };
        return vec![
            (format!("{stem}ая"), Agr::new(CaseMask::NOM, NumMask::SG, gender)),
            (
                format!("{stem}ой"),
                Agr::new(
                    CaseMask::GEN
                        .union(CaseMask::DAT)
                        .union(CaseMask::INSTR)
                        .union(CaseMask::PREP),
                    NumMask::SG,
                    gender,
                ),
            ),
            (format!("{stem}ую"), Agr::new(CaseMask::ACC, NumMask::SG, gender)),
            (
                format!("{stem}{y_or_i}е"),
                Agr::new(CaseMask::NOM_ACC, NumMask::PL, gender),
            ),
            (
                format!("{stem}{y_or_i}х"),
                Agr::new(CaseMask::GEN.union(CaseMask::PREP), NumMask::PL, gender),
            ),
            (format!("{stem}{y_or_i}м"), Agr::new(CaseMask::DAT, NumMask::PL, gender)),
            (
                format!("{stem}{y_or_i}ми"),
                Agr::new(CaseMask::INSTR, NumMask::PL, gender),
            ),
        ];
    }

    if lemma.ends_with("ия") {
        // Declension 1 `-ия`: функция, операция, симметрия, индукция, изометрия
        let s = lemma.strip_suffix("ия").unwrap();
        cells.push((format!("{s}ия"), CaseMask::NOM, NumMask::SG));
        cells.push((
            format!("{s}ии"),
            CaseMask::GEN.union(CaseMask::DAT).union(CaseMask::PREP),
            NumMask::SG,
        ));
        cells.push((format!("{s}ию"), CaseMask::ACC, NumMask::SG));
        cells.push((format!("{s}ией"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}иею"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}ии"), CaseMask::NOM_ACC, NumMask::PL));
        cells.push((format!("{s}ий"), CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}иям"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}иями"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}иях"), CaseMask::PREP, NumMask::PL));
    } else if lemma.ends_with("ие") {
        // Declension 2 `-ие`: расстояние, отображение, пересечение, объединение, условие
        let s = lemma.strip_suffix("ие").unwrap();
        cells.push((format!("{s}ие"), CaseMask::NOM_ACC, NumMask::SG));
        cells.push((format!("{s}ия"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}ию"), CaseMask::DAT, NumMask::SG));
        cells.push((format!("{s}ием"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}ии"), CaseMask::PREP, NumMask::SG));
        cells.push((format!("{s}ия"), CaseMask::NOM_ACC, NumMask::PL));
        cells.push((format!("{s}ий"), CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}иям"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}иями"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}иях"), CaseMask::PREP, NumMask::PL));
    } else if lemma.ends_with('а') {
        let s = lemma.strip_suffix('а').unwrap();
        let last = s.chars().last().unwrap_or('т');
        let gen_sg_end = if is_velar_or_hushing(last) { "и" } else { "ы" };
        let instr_sg_end = if is_hushing(last) || last == 'ц' {
            "ей"
        } else {
            "ой"
        };
        let gen_pl = special_gen_pl
            .map(str::to_string)
            .unwrap_or_else(|| s.to_string());
        cells.push((format!("{s}а"), CaseMask::NOM, NumMask::SG));
        cells.push((format!("{s}{gen_sg_end}"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}е"), CaseMask::DAT.union(CaseMask::PREP), NumMask::SG));
        cells.push((format!("{s}у"), CaseMask::ACC, NumMask::SG));
        cells.push((format!("{s}{instr_sg_end}"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}ою"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}{gen_sg_end}"), CaseMask::NOM, NumMask::PL));
        cells.push((
            if animate {
                gen_pl.clone()
            } else {
                format!("{s}{gen_sg_end}")
            },
            CaseMask::ACC,
            NumMask::PL,
        ));
        cells.push((gen_pl, CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}ам"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}ами"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}ах"), CaseMask::PREP, NumMask::PL));
    } else if lemma.ends_with('я') {
        let s = lemma.strip_suffix('я').unwrap();
        cells.push((format!("{s}я"), CaseMask::NOM, NumMask::SG));
        cells.push((format!("{s}и"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}е"), CaseMask::DAT.union(CaseMask::PREP), NumMask::SG));
        cells.push((format!("{s}ю"), CaseMask::ACC, NumMask::SG));
        cells.push((format!("{s}ей"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}и"), CaseMask::NOM_ACC, NumMask::PL));
        cells.push((format!("{s}ь"), CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}ям"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}ями"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}ях"), CaseMask::PREP, NumMask::PL));
    } else if lemma.ends_with('о') {
        // Declension 2 neuter `-о`: множество, пространство, число, неравенство, свойство
        let s = lemma.strip_suffix('о').unwrap();
        let gen_pl = special_gen_pl
            .map(str::to_string)
            .unwrap_or_else(|| s.to_string());
        cells.push((format!("{s}о"), CaseMask::NOM_ACC, NumMask::SG));
        cells.push((format!("{s}а"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}у"), CaseMask::DAT, NumMask::SG));
        cells.push((format!("{s}ом"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}е"), CaseMask::PREP, NumMask::SG));
        cells.push((format!("{s}а"), CaseMask::NOM_ACC, NumMask::PL));
        cells.push((gen_pl, CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}ам"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}ами"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}ах"), CaseMask::PREP, NumMask::PL));
    } else if lemma.ends_with('е') {
        // Declension 2 neuter `-е`: поле, подполе
        let s = lemma.strip_suffix('е').unwrap();
        cells.push((format!("{s}е"), CaseMask::NOM_ACC.union(CaseMask::PREP), NumMask::SG));
        cells.push((format!("{s}я"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}ю"), CaseMask::DAT, NumMask::SG));
        cells.push((format!("{s}ем"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}я"), CaseMask::NOM_ACC, NumMask::PL));
        cells.push((format!("{s}ей"), CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}ям"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}ями"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}ях"), CaseMask::PREP, NumMask::PL));
    } else if lemma.ends_with('ь') && gender == GenderMask::FEM {
        // Declension 3 feminine `-ь`: разность, часть, мощность, последовательность, окрестность
        let s = lemma.strip_suffix('ь').unwrap();
        let dat_pl = if s.chars().last().is_some_and(is_hushing) {
            ("ам", "ами", "ах")
        } else {
            ("ям", "ями", "ях")
        };
        cells.push((format!("{s}ь"), CaseMask::NOM_ACC, NumMask::SG));
        cells.push((
            format!("{s}и"),
            CaseMask::GEN.union(CaseMask::DAT).union(CaseMask::PREP),
            NumMask::SG,
        ));
        cells.push((format!("{s}ью"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}и"), CaseMask::NOM_ACC, NumMask::PL));
        cells.push((format!("{s}ей"), CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}{}", dat_pl.0), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}{}", dat_pl.1), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}{}", dat_pl.2), CaseMask::PREP, NumMask::PL));
    } else if lemma.ends_with('й') {
        // Masculine `-й`: случай, критерий
        let s = lemma.strip_suffix('й').unwrap();
        cells.push((format!("{s}й"), CaseMask::NOM_ACC, NumMask::SG));
        cells.push((format!("{s}я"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}ю"), CaseMask::DAT, NumMask::SG));
        cells.push((format!("{s}ем"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}е"), CaseMask::PREP, NumMask::SG));
        if s.ends_with('и') {
            cells.push((format!("{s}и"), CaseMask::PREP, NumMask::SG));
        }
        cells.push((format!("{s}и"), CaseMask::NOM_ACC, NumMask::PL));
        cells.push((format!("{s}ев"), CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}ям"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}ями"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}ях"), CaseMask::PREP, NumMask::PL));
    } else if lemma.ends_with('ь') {
        // Masculine `-ь`: нуль, модуль, корень (fleeting vowel handled for корень/нуль)
        let s = match lemma.as_str() {
            "корень" => "корн",
            _ => lemma.strip_suffix('ь').unwrap(),
        };
        cells.push((
            lemma.clone(),
            if animate {
                CaseMask::NOM
            } else {
                CaseMask::NOM_ACC
            },
            NumMask::SG,
        ));
        cells.push((format!("{s}я"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}ю"), CaseMask::DAT, NumMask::SG));
        cells.push((format!("{s}ем"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}е"), CaseMask::PREP, NumMask::SG));
        cells.push((format!("{s}и"), CaseMask::NOM_ACC, NumMask::PL));
        cells.push((format!("{s}ей"), CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}ям"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}ями"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}ях"), CaseMask::PREP, NumMask::PL));
    } else {
        // Declension 2 consonant-final masculine: элемент, шар, пример, символ, переход, предел
        let s = match lemma.as_str() {
            "конец" => "конц",
            "образец" => "образц",
            "член" => "член",
            _ => lemma.as_str(),
        };
        let last = s.chars().last().unwrap_or('т');
        let nom_pl_end = if is_velar_or_hushing(last) { "и" } else { "ы" };
        let instr_sg_end = if is_hushing(last) { "ем" } else { "ом" };
        let gen_pl_end = if is_hushing(last) {
            "ей"
        } else if last == 'ц' {
            "ев"
        } else {
            "ов"
        };
        cells.push((
            lemma.clone(),
            if animate {
                CaseMask::NOM
            } else {
                CaseMask::NOM_ACC
            },
            NumMask::SG,
        ));
        if animate {
            cells.push((format!("{s}а"), CaseMask::ACC, NumMask::SG));
        }
        cells.push((format!("{s}а"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}у"), CaseMask::DAT, NumMask::SG));
        cells.push((format!("{s}{instr_sg_end}"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}е"), CaseMask::PREP, NumMask::SG));
        if lemma == "ряд" || lemma == "шар" {
            cells.push((format!("{s}у"), CaseMask::PREP, NumMask::SG));
        }
        cells.push((
            format!("{s}{nom_pl_end}"),
            if animate {
                CaseMask::NOM
            } else {
                CaseMask::NOM_ACC
            },
            NumMask::PL,
        ));
        if animate {
            cells.push((format!("{s}{gen_pl_end}"), CaseMask::ACC, NumMask::PL));
        }
        cells.push((format!("{s}{gen_pl_end}"), CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}ам"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}ами"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}ах"), CaseMask::PREP, NumMask::PL));
    }

    // Merge identical surface strings by unioning their CaseMask / NumMask!
    let mut merged: HashMap<(String, NumMask), CaseMask> = HashMap::new();
    for (surf, cm, nm) in cells {
        merged
            .entry((surf, nm))
            .and_modify(|e| *e = e.union(cm))
            .or_insert(cm);
    }
    let mut out: Vec<(String, Agr)> = merged
        .into_iter()
        .map(|((surf, nm), cm)| (surf, Agr::new(cm, nm, gender)))
        .collect();
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// Synthesize all long-form adjectival / participial cells from a masculine
/// nominative singular citation form (`метрический`, `однозначный`, `пустой`,
/// `состоящий`, `определенный`, or possessive `евклидов`).
pub fn synthesize_adj_paradigm(lemma_raw: &str) -> Vec<(String, Agr)> {
    let lemma = normalize_ru(lemma_raw);
    // Possessive-style mathematical adjectives: `евклидов`, `гильбертов`, `банахов`, `декартов`, `булев`
    if lemma.ends_with("ов") || lemma.ends_with("ев") {
        let s = &lemma;
        return vec![
            (s.clone(), Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::MASC)),
            (format!("{s}о"), Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT)),
            (format!("{s}а"), Agr::new(CaseMask::NOM, NumMask::SG, GenderMask::FEM)),
            (format!("{s}у"), Agr::new(CaseMask::ACC, NumMask::SG, GenderMask::FEM)),
            (format!("{s}а"), Agr::new(CaseMask::GEN, NumMask::SG, GenderMask::MASC_NEUT)),
            (format!("{s}ого"), Agr::new(CaseMask::GEN, NumMask::SG, GenderMask::MASC_NEUT)),
            (format!("{s}у"), Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT)),
            (format!("{s}ому"), Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT)),
            (format!("{s}ым"), Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT)),
            (format!("{s}ом"), Agr::new(CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT)),
            (format!("{s}е"), Agr::new(CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT)),
            (
                format!("{s}ой"),
                Agr::new(
                    CaseMask::GEN
                        .union(CaseMask::DAT)
                        .union(CaseMask::INSTR)
                        .union(CaseMask::PREP),
                    NumMask::SG,
                    GenderMask::FEM,
                ),
            ),
            (format!("{s}ы"), Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL)),
            (
                format!("{s}ых"),
                Agr::new(
                    CaseMask::GEN.union(CaseMask::PREP).union(CaseMask::ACC),
                    NumMask::PL,
                    GenderMask::ALL,
                ),
            ),
            (format!("{s}ым"), Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL)),
            (format!("{s}ыми"), Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL)),
        ];
    }

    let (stem, soft) = if let Some(s) = lemma.strip_suffix("ый") {
        (s, false)
    } else if let Some(s) = lemma.strip_suffix("ой") {
        (s, false)
    } else if let Some(s) = lemma.strip_suffix("ий") {
        // Distinguish soft `-ний` / hushing (`состоящий`, `следующий`, `внутренний`) vs velar (`метрический`, `строгий`)
        let last = s.chars().last().unwrap_or('к');
        let is_soft = !is_velar(last);
        (s, is_soft)
    } else {
        return vec![(lemma, Agr::new(CaseMask::ALL, NumMask::BOTH, GenderMask::ALL))];
    };

    let last = stem.chars().last().unwrap_or('н');
    let i_or_y = if soft || is_velar_or_hushing(last) {
        "и"
    } else {
        "ы"
    };
    let (gen_mn, dat_mn, prep_mn, nom_n, nom_f, acc_f, obl_f) = if soft {
        if is_hushing(last) {
            ("его", "ему", "ем", "ее", "ая", "ую", "ей")
        } else {
            ("его", "ему", "ем", "ее", "яя", "юю", "ей")
        }
    } else {
        ("ого", "ому", "ом", "ое", "ая", "ую", "ой")
    };

    vec![
        (
            lemma.clone(),
            Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::MASC),
        ),
        (
            format!("{stem}{nom_n}"),
            Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT),
        ),
        (
            format!("{stem}{nom_f}"),
            Agr::new(CaseMask::NOM, NumMask::SG, GenderMask::FEM),
        ),
        (
            format!("{stem}{acc_f}"),
            Agr::new(CaseMask::ACC, NumMask::SG, GenderMask::FEM),
        ),
        (
            format!("{stem}{gen_mn}"),
            Agr::new(
                CaseMask::GEN.union(CaseMask::ACC),
                NumMask::SG,
                GenderMask::MASC_NEUT,
            ),
        ),
        (
            format!("{stem}{dat_mn}"),
            Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT),
        ),
        (
            format!("{stem}{i_or_y}м"),
            Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT),
        ),
        (
            format!("{stem}{prep_mn}"),
            Agr::new(CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT),
        ),
        (
            format!("{stem}{obl_f}"),
            Agr::new(
                CaseMask::GEN
                    .union(CaseMask::DAT)
                    .union(CaseMask::INSTR)
                    .union(CaseMask::PREP),
                NumMask::SG,
                GenderMask::FEM,
            ),
        ),
        (
            format!("{stem}{i_or_y}е"),
            Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL),
        ),
        (
            format!("{stem}{i_or_y}х"),
            Agr::new(
                CaseMask::GEN.union(CaseMask::PREP).union(CaseMask::ACC),
                NumMask::PL,
                GenderMask::ALL,
            ),
        ),
        (
            format!("{stem}{i_or_y}м"),
            Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL),
        ),
        (
            format!("{stem}{i_or_y}ми"),
            Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL),
        ),
    ]
}

/// Preposition case-government table in Russian mathematical prose.
pub fn preposition_cases(prep: &str) -> Option<CaseMask> {
    match normalize_ru(prep).as_str() {
        "из" | "изо" | "от" | "ото" | "до" | "для" | "без" | "безо" | "у" | "кроме"
        | "вместо" | "около" | "внутри" | "вне" => Some(CaseMask::GEN),
        "к" | "ко" => Some(CaseMask::DAT),
        "по" => Some(CaseMask::DAT.union(CaseMask::ACC).union(CaseMask::PREP)),
        "через" | "про" => Some(CaseMask::ACC),
        "над" | "надо" | "между" | "перед" | "передо" => Some(CaseMask::INSTR),
        "с" | "со" => Some(CaseMask::INSTR.union(CaseMask::GEN)),
        "за" | "под" | "подо" => Some(CaseMask::ACC.union(CaseMask::INSTR)),
        "в" | "во" | "на" => Some(CaseMask::ACC.union(CaseMask::PREP)),
        "при" => Some(CaseMask::PREP),
        "о" | "об" | "обо" => Some(CaseMask::PREP.union(CaseMask::ACC)),
        _ => None,
    }
}

/// Morphological dictionary and dynamic paradigm registry.
#[derive(Clone, Default)]
pub struct MorphAnalyzer {
    forms: HashMap<String, Vec<MorphReading>>,
}

impl MorphAnalyzer {
    pub fn new() -> Self {
        let mut m = Self::default();
        m.seed_core_vocabulary();
        m
    }

    pub fn add_reading(&mut self, surface: &str, reading: MorphReading) {
        let key = normalize_ru(surface);
        let entry = self.forms.entry(key).or_default();
        for r in entry.iter_mut() {
            if r.lemma == reading.lemma && r.pos == reading.pos && r.agr.genders == reading.agr.genders {
                if r.agr.nums == reading.agr.nums {
                    r.agr.cases = r.agr.cases.union(reading.agr.cases);
                    return;
                }
                if r.agr.cases == reading.agr.cases {
                    r.agr.nums = r.agr.nums.union(reading.agr.nums);
                    return;
                }
            }
        }
        entry.push(reading);
    }

    pub fn register_noun(&mut self, lemma: &str, gender: GenderMask, animate: bool) {
        let norm_lemma = normalize_ru(lemma);
        for (surf, agr) in synthesize_noun_paradigm(&norm_lemma, gender, animate) {
            self.add_reading(
                &surf,
                MorphReading {
                    lemma: norm_lemma.clone(),
                    pos: Pos::Noun,
                    agr,
                },
            );
        }
    }

    pub fn register_adj(&mut self, lemma: &str, pos: Pos) {
        let norm_lemma = normalize_ru(lemma);
        for (surf, agr) in synthesize_adj_paradigm(&norm_lemma) {
            self.add_reading(
                &surf,
                MorphReading {
                    lemma: norm_lemma.clone(),
                    pos,
                    agr,
                },
            );
        }
        // Also register reflexive participial forms (`-ся` / `-сь`) if applicable:
        if let Some(base) = norm_lemma.strip_suffix("ся") {
            for (surf, agr) in synthesize_adj_paradigm(base) {
                let last = surf.chars().last().unwrap_or('й');
                let refl = if is_vowel(last) { "сь" } else { "ся" };
                self.add_reading(
                    &format!("{surf}{refl}"),
                    MorphReading {
                        lemma: norm_lemma.clone(),
                        pos,
                        agr,
                    },
                );
            }
        }
    }

    /// Analyze a Russian surface token, handling hyphenated compounds (`n-мерным`,
    /// `теоретико-множественные`) and falling back to rule-based suffix feature
    /// inference for out-of-vocabulary stems.
    pub fn analyze(&self, token: &str) -> Vec<MorphReading> {
        let key = normalize_ru(token);
        if let Some(hits) = self.forms.get(&key) {
            return hits.clone();
        }
        // Hyphenated prefix compound (`n-мерным`, `k-мерного`, `σ-алгебры`):
        if let Some((prefix, tail)) = key.rsplit_once('-') {
            if !tail.is_empty() {
                if let Some(tail_hits) = self.forms.get(tail) {
                    return tail_hits
                        .iter()
                        .map(|r| MorphReading {
                            lemma: format!("{prefix}-{}", r.lemma),
                            pos: r.pos,
                            agr: r.agr,
                        })
                        .collect();
                }
            }
        }
        self.fallback_analyze(&key)
    }

    /// Rule-based suffix analyzer emitting full `(CaseMask, NumMask, GenderMask)`
    /// readings for unseen Russian words.
    fn fallback_analyze(&self, w: &str) -> Vec<MorphReading> {
        let mut out = Vec::new();
        // Decisive adjective / participle endings:
        for (suf, cm, nm, gm, rest) in [
            ("ого", CaseMask::GEN.union(CaseMask::ACC), NumMask::SG, GenderMask::MASC_NEUT, "ый"),
            ("его", CaseMask::GEN.union(CaseMask::ACC), NumMask::SG, GenderMask::MASC_NEUT, "ий"),
            ("ому", CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT, "ый"),
            ("ему", CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT, "ий"),
            ("ыми", CaseMask::INSTR, NumMask::PL, GenderMask::ALL, "ый"),
            ("ими", CaseMask::INSTR, NumMask::PL, GenderMask::ALL, "ий"),
            ("ых", CaseMask::GEN.union(CaseMask::PREP), NumMask::PL, GenderMask::ALL, "ый"),
            ("их", CaseMask::GEN.union(CaseMask::PREP), NumMask::PL, GenderMask::ALL, "ий"),
            ("ую", CaseMask::ACC, NumMask::SG, GenderMask::FEM, "ый"),
            ("юю", CaseMask::ACC, NumMask::SG, GenderMask::FEM, "ий"),
            ("ая", CaseMask::NOM, NumMask::SG, GenderMask::FEM, "ый"),
            ("яя", CaseMask::NOM, NumMask::SG, GenderMask::FEM, "ий"),
            ("ое", CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT, "ый"),
            ("ее", CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT, "ий"),
            ("ые", CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL, "ый"),
            ("ым", CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT, "ый"),
            ("им", CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT, "ий"),
        ] {
            if let Some(stem) = w.strip_suffix(suf) {
                if stem.chars().count() >= 3 {
                    let pos = if stem.ends_with("ющ")
                        || stem.ends_with("ащ")
                        || stem.ends_with("ящ")
                        || stem.ends_with("вш")
                        || stem.ends_with("нн")
                    {
                        Pos::Participle
                    } else {
                        Pos::Adj
                    };
                    out.push(MorphReading {
                        lemma: format!("{stem}{rest}"),
                        pos,
                        agr: Agr::new(cm, nm, gm),
                    });
                    if suf == "ым" || suf == "им" {
                        out.push(MorphReading {
                            lemma: format!("{stem}{rest}"),
                            pos,
                            agr: Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL),
                        });
                    }
                    return out;
                }
            }
        }
        // `-ство` nouns are always neuter:
        for (suf, cm, nm) in [
            ("ство", CaseMask::NOM_ACC, NumMask::SG),
            ("ства", CaseMask::GEN, NumMask::SG),
            ("ству", CaseMask::DAT, NumMask::SG),
            ("ством", CaseMask::INSTR, NumMask::SG),
            ("стве", CaseMask::PREP, NumMask::SG),
            ("ств", CaseMask::GEN, NumMask::PL),
            ("ствам", CaseMask::DAT, NumMask::PL),
            ("ствами", CaseMask::INSTR, NumMask::PL),
            ("ствах", CaseMask::PREP, NumMask::PL),
        ] {
            if let Some(stem) = w.strip_suffix(suf) {
                if stem.chars().count() >= 2 {
                    out.push(MorphReading {
                        lemma: format!("{stem}ство"),
                        pos: Pos::Noun,
                        agr: Agr::new(cm, nm, GenderMask::NEUT),
                    });
                    if suf == "ства" {
                        out.push(MorphReading {
                            lemma: format!("{stem}ство"),
                            pos: Pos::Noun,
                            agr: Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::NEUT),
                        });
                    }
                    return out;
                }
            }
        }
        // Default unknown noun fallback:
        out.push(MorphReading {
            lemma: w.to_string(),
            pos: Pos::Noun,
            agr: Agr::new(CaseMask::ALL, NumMask::BOTH, GenderMask::ALL),
        });
        out
    }

    fn seed_core_vocabulary(&mut self) {
        // Prepositions
        for p in [
            "в", "во", "на", "из", "изо", "от", "ото", "до", "для", "без", "у", "к", "ко", "по",
            "через", "над", "между", "перед", "с", "со", "за", "под", "при", "о", "об", "обо",
            "кроме", "вместо", "внутри", "вне",
        ] {
            let cm = preposition_cases(p).unwrap_or(CaseMask::ALL);
            self.add_reading(
                p,
                MorphReading {
                    lemma: p.to_string(),
                    pos: Pos::Preposition,
                    agr: Agr::new(cm, NumMask::BOTH, GenderMask::ALL),
                },
            );
        }

        // Conjunctions, particles, adverbs
        for c in ["и", "или", "а", "но", "что", "если", "то", "когда", "либо", "причем", "так", "как"] {
            self.add_reading(
                c,
                MorphReading {
                    lemma: c.to_string(),
                    pos: Pos::Conjunction,
                    agr: Agr::new(CaseMask::EMPTY, NumMask::EMPTY, GenderMask::EMPTY),
                },
            );
        }
        for pt in ["не", "ни", "же", "ли", "бы", "лишь", "только", "хотя"] {
            self.add_reading(
                pt,
                MorphReading {
                    lemma: pt.to_string(),
                    pos: Pos::Particle,
                    agr: Agr::new(CaseMask::EMPTY, NumMask::EMPTY, GenderMask::EMPTY),
                },
            );
        }
        for adv in [
            "очевидно",
            "тогда",
            "следовательно",
            "обратно",
            "действительно",
            "символически",
            "зачастую",
            "сразу",
            "непосредственно",
            "аналогично",
            "ниже",
            "снова",
            "взаимно",
            "например",
            "заранее",
            "поэтому",
            "целесообразно",
            "удобно",
            "просто",
            "здесь",
        ] {
            self.add_reading(
                adv,
                MorphReading {
                    lemma: adv.to_string(),
                    pos: Pos::Adverb,
                    agr: Agr::new(CaseMask::EMPTY, NumMask::EMPTY, GenderMask::EMPTY),
                },
            );
        }

        // Core mathematical nouns (Kolmogorov-Fomin Ch. I & II + general foundations)
        for (noun, g) in [
            ("множество", GenderMask::NEUT),
            ("подмножество", GenderMask::NEUT),
            ("пространство", GenderMask::NEUT),
            ("подпространство", GenderMask::NEUT),
            ("неравенство", GenderMask::NEUT),
            ("равенство", GenderMask::NEUT),
            ("тождество", GenderMask::NEUT),
            ("свойство", GenderMask::NEUT),
            ("семейство", GenderMask::NEUT),
            ("число", GenderMask::NEUT),
            ("кольцо", GenderMask::NEUT),
            ("полукольцо", GenderMask::NEUT),
            ("поле", GenderMask::NEUT),
            ("расстояние", GenderMask::NEUT),
            ("отображение", GenderMask::NEUT),
            ("пересечение", GenderMask::NEUT),
            ("объединение", GenderMask::NEUT),
            ("дополнение", GenderMask::NEUT),
            ("вычитание", GenderMask::NEUT),
            ("сложение", GenderMask::NEUT),
            ("обозначение", GenderMask::NEUT),
            ("определение", GenderMask::NEUT),
            ("утверждение", GenderMask::NEUT),
            ("предложение", GenderMask::NEUT),
            ("следствие", GenderMask::NEUT),
            ("упражнение", GenderMask::NEUT),
            ("доказательство", GenderMask::NEUT),
            ("условие", GenderMask::NEUT),
            ("уравнение", GenderMask::NEUT),
            ("понятие", GenderMask::NEUT),
            ("представление", GenderMask::NEUT),
            ("обобщение", GenderMask::NEUT),
            ("изложение", GenderMask::NEUT),
            ("недоразумение", GenderMask::NEUT),
            ("включение", GenderMask::NEUT),
            ("соотношение", GenderMask::NEUT),
            ("приложение", GenderMask::NEUT),
            ("отношение", GenderMask::NEUT),
            ("разбиение", GenderMask::NEUT),
            ("замыкание", GenderMask::NEUT),
            ("пополнение", GenderMask::NEUT),
            ("основа", GenderMask::FEM),
            ("пара", GenderMask::FEM),
            ("точка", GenderMask::FEM),
            ("аксиома", GenderMask::FEM),
            ("буква", GenderMask::FEM),
            ("сумма", GenderMask::FEM),
            ("группа", GenderMask::FEM),
            ("формула", GenderMask::FEM),
            ("теорема", GenderMask::FEM),
            ("лемма", GenderMask::FEM),
            ("система", GenderMask::FEM),
            ("алгебра", GenderMask::FEM),
            ("глава", GenderMask::FEM),
            ("природа", GenderMask::FEM),
            ("математика", GenderMask::FEM),
            ("задача", GenderMask::FEM),
            ("прямая", GenderMask::FEM),
            ("кривая", GenderMask::FEM),
            ("функция", GenderMask::FEM),
            ("операция", GenderMask::FEM),
            ("симметрия", GenderMask::FEM),
            ("индукция", GenderMask::FEM),
            ("изометрия", GenderMask::FEM),
            ("теория", GenderMask::FEM),
            ("топология", GenderMask::FEM),
            ("дисциплина", GenderMask::FEM),
            ("разность", GenderMask::FEM),
            ("часть", GenderMask::FEM),
            ("мощность", GenderMask::FEM),
            ("совокупность", GenderMask::FEM),
            ("справедливость", GenderMask::FEM),
            ("последовательность", GenderMask::FEM),
            ("окрестность", GenderMask::FEM),
            ("непрерывность", GenderMask::FEM),
            ("компактность", GenderMask::FEM),
            ("ограниченность", GenderMask::FEM),
            ("эквивалентность", GenderMask::FEM),
            ("двойственность", GenderMask::FEM),
            ("роль", GenderMask::FEM),
            ("запись", GenderMask::FEM),
            ("грань", GenderMask::FEM),
            ("элемент", GenderMask::MASC),
            ("символ", GenderMask::MASC),
            ("запас", GenderMask::MASC),
            ("пример", GenderMask::MASC),
            ("случай", GenderMask::MASC),
            ("треугольник", GenderMask::MASC),
            ("многогранник", GenderMask::MASC),
            ("сегмент", GenderMask::MASC),
            ("отрезок", GenderMask::MASC),
            ("интервал", GenderMask::MASC),
            ("шар", GenderMask::MASC),
            ("предел", GenderMask::MASC),
            ("переход", GenderMask::MASC),
            ("анализ", GenderMask::MASC),
            ("факт", GenderMask::MASC),
            ("результат", GenderMask::MASC),
            ("класс", GenderMask::MASC),
            ("порядок", GenderMask::MASC),
            ("принцип", GenderMask::MASC),
            ("вид", GenderMask::MASC),
            ("корень", GenderMask::MASC),
            ("остаток", GenderMask::MASC),
            ("образ", GenderMask::MASC),
        ] {
            self.register_noun(noun, g, false);
        }

        // Core mathematical adjectives & determiners
        for adj in [
            "метрический",
            "топологический",
            "однозначный",
            "неотрицательный",
            "положительный",
            "действительный",
            "вещественный",
            "комплексный",
            "натуральный",
            "целый",
            "рациональный",
            "четный",
            "нечетный",
            "непрерывный",
            "равномерный",
            "произвольный",
            "пустой",
            "собственный",
            "изолированный",
            "арифметический",
            "евклидов",
            "симметрический",
            "коммутативный",
            "ассоциативный",
            "дистрибутивный",
            "тождественный",
            "открытый",
            "замкнутый",
            "плотный",
            "полный",
            "компактный",
            "счетный",
            "конечный",
            "бесконечный",
            "упорядоченный",
            "основной",
            "важный",
            "важнейший",
            "общий",
            "прописная", // overridden below via прописной
            "прописной",
            "малый",
            "отличный",
            "равный",
            "левый",
            "правый",
            "первый",
            "второй",
            "третий",
            "последний",
            "известный",
            "числовой",
            "алгебраический",
            "фундаментальный",
            "современный",
            "дальнейший",
            "множественный",
            "мерный",
        ] {
            if adj != "прописная" {
                self.register_adj(adj, Pos::Adj);
            }
        }

        for det in [
            "любой",
            "каждый",
            "всякий",
            "некоторый",
            "такой",
            "какой",
            "который",
            "данный",
            "самый",
            "иной",
            "другой",
            "всевозможный",
        ] {
            self.register_adj(det, Pos::Determiner);
        }

        // Irregular determiners `этот`, `тот`, `весь`, `один`
        self.seed_irregular_determiners();

        // Participles used in Kolmogorov-Fomin Ch. I & II
        for ptcp in [
            "состоящий",
            "следующий",
            "определенный",
            "подчиненный",
            "принадлежащий",
            "содержащий",
            "содержащийся",
            "являющийся",
            "стоящий",
            "рассматриваемый",
            "удовлетворяющий",
            "делящийся",
            "сходящийся",
            "сжимающий",
            "вложенный",
            "порожденный",
            "связанный",
            "исключенный",
            "называемый",
        ] {
            self.register_adj(ptcp, Pos::Participle);
        }

        // Short-form adjectives and passive participles (`очевидна`, `выполнена`, `доказано`, ...)
        for (lemma, m, f, n, pl) in [
            ("очевидный", "очевиден", "очевидна", "очевидно", "очевидны"),
            ("выполненный", "выполнен", "выполнена", "выполнено", "выполнены"),
            ("определенный", "определен", "определена", "определено", "определены"),
            ("доказанный", "доказан", "доказана", "доказано", "доказаны"),
            ("исключенный", "исключен", "исключена", "исключено", "исключены"),
            ("связанный", "связан", "связана", "связано", "связаны"),
            ("коммутативный", "коммутативен", "коммутативна", "коммутативно", "коммутативны"),
            ("ассоциативный", "ассоциативен", "ассоциативна", "ассоциативно", "ассоциативны"),
            ("дистрибутивный", "дистрибутивен", "дистрибутивна", "дистрибутивно", "дистрибутивны"),
            ("равносильный", "равносилен", "равносильна", "равносильно", "равносильны"),
            ("существенный", "существен", "существенна", "существенно", "существенны"),
            ("равный", "равен", "равна", "равно", "равны"),
        ] {
            for (surf, gm, nm) in [
                (m, GenderMask::MASC, NumMask::SG),
                (f, GenderMask::FEM, NumMask::SG),
                (n, GenderMask::NEUT, NumMask::SG),
                (pl, GenderMask::ALL, NumMask::PL),
            ] {
                self.add_reading(
                    surf,
                    MorphReading {
                        lemma: lemma.to_string(),
                        pos: Pos::ShortAdj,
                        agr: Agr::new(CaseMask::NOM, nm, gm),
                    },
                );
            }
        }

        // Core mathematical verbs & gerunds
        for (lemma, forms) in [
            ("называться", &["называется", "называются", "называться"][..]),
            ("называть", &["называем", "назовем", "называют", "назвать"]),
            ("являться", &["является", "являются"]),
            ("быть", &["есть", "будем", "будет", "будут", "быть"]),
            ("пусть", &["пусть"]),
            ("состоять", &["состоит", "состоят"]),
            ("принадлежать", &["принадлежит", "принадлежат"]),
            ("входить", &["входит", "входят"]),
            ("содержать", &["содержит", "содержат"]),
            ("содержаться", &["содержится", "содержатся"]),
            ("образовывать", &["образует", "образуют"]),
            ("обозначать", &["обозначать", "обозначаем", "обозначим", "обозначают", "обозначается"]),
            ("определять", &["определяется", "определяются", "определим", "определять"]),
            ("записываться", &["записывается", "записываются"]),
            ("означать", &["означает", "означают"]),
            ("писать", &["пишем", "пишут", "писать"]),
            ("следовать", &["следует", "следуют"]),
            ("получать", &["получаем", "получим"]),
            ("иметь", &["имеем", "имеет", "имеют", "иметь"]),
            ("принимать", &["принимает", "принимают"]),
            ("показать", &["покажем", "показать", "показывают"]),
            ("проверить", &["проверим", "проверяется", "проверяются"]),
            ("доказать", &["докажем", "доказать"]),
            ("рассмотреть", &["рассмотрим", "рассматривать"]),
            ("взять", &["возьмем"]),
            ("выбрать", &["выберем"]),
            ("служить", &["служит", "служат"]),
            ("исключаться", &["исключается", "исключаются"]),
            ("предполагаться", &["предполагается"]),
            ("существовать", &["существует", "существуют"]),
            ("положить", &["положим"]),
        ] {
            for &f in forms {
                self.add_reading(
                    f,
                    MorphReading {
                        lemma: lemma.to_string(),
                        pos: Pos::Verb,
                        agr: Agr::new(CaseMask::EMPTY, NumMask::BOTH, GenderMask::ALL),
                    },
                );
            }
        }
        for (lemma, surf) in [("положить", "положив"), ("полагать", "полагая"), ("обобщать", "обобщая")] {
            self.add_reading(
                surf,
                MorphReading {
                    lemma: lemma.to_string(),
                    pos: Pos::Gerund,
                    agr: Agr::new(CaseMask::EMPTY, NumMask::EMPTY, GenderMask::EMPTY),
                },
            );
        }
    }

    fn seed_irregular_determiners(&mut self) {
        // `один`, `два`, `три`
        for (surf, cm, nm, gm) in [
            ("один", CaseMask::NOM_ACC, NumMask::SG, GenderMask::MASC),
            ("одно", CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT),
            ("одна", CaseMask::NOM, NumMask::SG, GenderMask::FEM),
            ("одну", CaseMask::ACC, NumMask::SG, GenderMask::FEM),
            ("одного", CaseMask::GEN, NumMask::SG, GenderMask::MASC_NEUT),
            ("одной", CaseMask::OBLIQUE, NumMask::SG, GenderMask::FEM),
            ("одному", CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT),
            ("одним", CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT),
            ("одном", CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT),
        ] {
            self.add_reading(
                surf,
                MorphReading {
                    lemma: "один".to_string(),
                    pos: Pos::Numeral,
                    agr: Agr::new(cm, nm, gm),
                },
            );
        }
        for (lemma, nom, gen_prep, dat, instr) in [
            ("два", "два", "двух", "двум", "двумя"),
            ("три", "три", "трех", "трем", "тремя"),
            ("четыре", "четыре", "четырех", "четырем", "четырьмя"),
        ] {
            self.add_reading(
                nom,
                MorphReading {
                    lemma: lemma.to_string(),
                    pos: Pos::Numeral,
                    agr: Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL),
                },
            );
            self.add_reading(
                gen_prep,
                MorphReading {
                    lemma: lemma.to_string(),
                    pos: Pos::Numeral,
                    agr: Agr::new(CaseMask::GEN.union(CaseMask::PREP), NumMask::PL, GenderMask::ALL),
                },
            );
            self.add_reading(
                dat,
                MorphReading {
                    lemma: lemma.to_string(),
                    pos: Pos::Numeral,
                    agr: Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL),
                },
            );
            self.add_reading(
                instr,
                MorphReading {
                    lemma: lemma.to_string(),
                    pos: Pos::Numeral,
                    agr: Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL),
                },
            );
        }
        self.add_reading(
            "две",
            MorphReading {
                lemma: "два".to_string(),
                pos: Pos::Numeral,
                agr: Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::FEM),
            },
        );
        // `весь`, `этот`, `тот`, `сам`
        for (lemma, m, n, f, acc_f, gen_mn, dat_mn, instr_mn, prep_mn, obl_f, pl, gen_pl, dat_pl, instr_pl) in [
            ("весь", "весь", "все", "вся", "всю", "всего", "всему", "всем", "всем", "всей", "все", "всех", "всем", "всеми"),
            ("этот", "этот", "это", "эта", "эту", "этого", "этому", "этим", "этом", "этой", "эти", "этих", "этим", "этими"),
            ("тот", "тот", "то", "та", "ту", "того", "тому", "тем", "том", "той", "те", "тех", "тем", "теми"),
            ("сам", "сам", "само", "сама", "саму", "самого", "самому", "самим", "самом", "самой", "сами", "самих", "самим", "самими"),
        ] {
            for (s, cm, nm, gm) in [
                (m, CaseMask::NOM_ACC, NumMask::SG, GenderMask::MASC),
                (n, CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT),
                (f, CaseMask::NOM, NumMask::SG, GenderMask::FEM),
                (acc_f, CaseMask::ACC, NumMask::SG, GenderMask::FEM),
                (gen_mn, CaseMask::GEN, NumMask::SG, GenderMask::MASC_NEUT),
                (dat_mn, CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT),
                (instr_mn, CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT),
                (prep_mn, CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT),
                (obl_f, CaseMask::OBLIQUE, NumMask::SG, GenderMask::FEM),
                (pl, CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL),
                (gen_pl, CaseMask::GEN.union(CaseMask::PREP), NumMask::PL, GenderMask::ALL),
                (dat_pl, CaseMask::DAT, NumMask::PL, GenderMask::ALL),
                (instr_pl, CaseMask::INSTR, NumMask::PL, GenderMask::ALL),
            ] {
                self.add_reading(
                    s,
                    MorphReading {
                        lemma: lemma.to_string(),
                        pos: Pos::Determiner,
                        agr: Agr::new(cm, nm, gm),
                    },
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kf_page54_agreement_disambiguates_participle_attachment() {
        let m = MorphAnalyzer::new();
        // On p. 54 [S7]: `множества` (n), `элементов` (m.pl), `расстояния` (n), `функции` (f),
        // followed by `определенной` and `подчиненной`!
        let mnozhestva = m.analyze("множества");
        let elementov = m.analyze("элементов");
        let rasstoyaniya = m.analyze("расстояния");
        let funktsii = m.analyze("функции");
        let opredelennoj: Vec<_> = m
            .analyze("определенной")
            .into_iter()
            .filter(|r| r.pos == Pos::Participle)
            .collect();
        let podchinennoj: Vec<_> = m
            .analyze("подчиненной")
            .into_iter()
            .filter(|r| r.pos == Pos::Participle)
            .collect();

        // `определенной` & `подчиненной` MUST reject neuter `множества`, plural `элементов`, and neuter `расстояния`:
        assert_eq!(Agr::unify_mod_and_noun(&opredelennoj, &mnozhestva), None);
        assert_eq!(Agr::unify_mod_and_noun(&opredelennoj, &elementov), None);
        assert_eq!(Agr::unify_mod_and_noun(&opredelennoj, &rasstoyaniya), None);

        // And MUST unify with `функции` (narrowing its 5-way syncretism to Gen|Dat|Prep · Sg · Fem)!
        let unified_op = Agr::unify_mod_and_noun(&opredelennoj, &funktsii).unwrap();
        let unified_pod = Agr::unify_mod_and_noun(&podchinennoj, &funktsii).unwrap();
        assert_eq!(unified_op.nums, NumMask::SG);
        assert_eq!(unified_op.genders, GenderMask::FEM);
        assert!(unified_op.cases.contains(CaseMask::GEN));
        assert_eq!(unified_op, unified_pod);

        // Furthermore, left adjective `действительной` + `т. е.` apposition to `расстояния` (`gen-sg`) narrows case to `GEN` uniquely!
        let gen_only = unified_op.cases.inter(CaseMask::GEN);
        assert_eq!(gen_only, CaseMask::GEN);
    }

    #[test]
    fn kf_page54_instrumental_vs_nominative_and_accusative() {
        let m = MorphAnalyzer::new();
        // `Метрическим пространством` -> uniquely INSTR · SG · NEUT (filtering out DAT · PL reading of `-им`!)
        let metr = m.analyze("Метрическим");
        let prostr = &m.analyze("пространством")[0];
        let np = Agr::unify_readings_with_head(&metr, prostr.agr).unwrap();
        assert_eq!(np.cases, CaseMask::INSTR);
        assert_eq!(np.nums, NumMask::SG);
        assert_eq!(np.genders, GenderMask::NEUT);

        // `следующим трем аксиомам` -> uniquely DAT · PL · FEM (filtering out INSTR · SG reading of `-им`!)
        let sled = m.analyze("следующим");
        let trem = m.analyze("трем");
        let aks = &m.analyze("аксиомам")[0];
        let u1 = Agr::unify_readings_with_head(&sled, aks.agr).unwrap();
        let u2 = Agr::unify_readings_with_head(&trem, u1).unwrap();
        assert_eq!(u2.cases, CaseMask::DAT);
        assert_eq!(u2.nums, NumMask::PL);

        // Hyphenated compound on p. 55: `n-мерным арифметическим евклидовым пространством`
        let n_mer = m.analyze("n-мерным");
        let evkl = m.analyze("евклидовым");
        let u3 = Agr::unify_readings_with_head(&n_mer, prostr.agr).unwrap();
        let u4 = Agr::unify_readings_with_head(&evkl, u3).unwrap();
        assert_eq!(u4.cases, CaseMask::INSTR);
        assert_eq!(u4.nums, NumMask::SG);
    }
}
