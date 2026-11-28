//! Russian inflectional morphology, dynamic paradigm synthesis, and exact 36-cell
//! (`6 cases × 2 numbers × 3 genders` in `u64`) agreement unification for mathematical prose.
//!
//! Eliminates cross-cell Cartesian phantoms by storing the exact 36-bit
//! relation `cells: u64` alongside its `(CaseMask, NumMask, GenderMask)` projections.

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

/// Exact 36-cell Russian agreement relation (`6 cases × 2 numbers × 3 genders` in `cells: u64`)
/// together with synchronized `(cases, nums, genders)` projections.
///
/// Bit index: `case_idx * 6 + num_idx * 3 + gender_idx` (`0..36`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Agr {
    pub cells: u64,
    pub cases: CaseMask,
    pub nums: NumMask,
    pub genders: GenderMask,
}

impl Agr {
    pub const ALL_CELLS: u64 = (1u64 << 36) - 1;
    pub const EMPTY: Self = Self {
        cells: 0,
        cases: CaseMask::EMPTY,
        nums: NumMask::EMPTY,
        genders: GenderMask::EMPTY,
    };
    pub const ALL: Self = Self {
        cells: Self::ALL_CELLS,
        cases: CaseMask::ALL,
        nums: NumMask::BOTH,
        genders: GenderMask::ALL,
    };

    #[inline]
    pub const fn cell_bit(case_idx: u8, num_idx: u8, gender_idx: u8) -> u64 {
        1u64 << (case_idx * 6 + num_idx * 3 + gender_idx)
    }

    #[inline]
    pub const fn new(cases: CaseMask, nums: NumMask, genders: GenderMask) -> Self {
        if cases.0 == 0 || nums.0 == 0 || genders.0 == 0 {
            return Self {
                cells: 0,
                cases,
                nums,
                genders,
            };
        }
        let mut cells = 0u64;
        let mut c = 0u8;
        while c < 6 {
            if (cases.0 & (1 << c)) != 0 {
                let mut n = 0u8;
                while n < 2 {
                    if (nums.0 & (1 << n)) != 0 {
                        let mut g = 0u8;
                        while g < 3 {
                            if (genders.0 & (1 << g)) != 0 {
                                cells |= Self::cell_bit(c, n, g);
                            }
                            g += 1;
                        }
                    }
                    n += 1;
                }
            }
            c += 1;
        }
        Self {
            cells,
            cases,
            nums,
            genders,
        }
    }

    #[inline]
    pub const fn from_cells(cells: u64) -> Self {
        let masked = cells & Self::ALL_CELLS;
        if masked == 0 {
            return Self::EMPTY;
        }
        let mut cm = 0u8;
        let mut nm = 0u8;
        let mut gm = 0u8;
        let mut c = 0u8;
        while c < 6 {
            let mut n = 0u8;
            while n < 2 {
                let mut g = 0u8;
                while g < 3 {
                    if (masked & Self::cell_bit(c, n, g)) != 0 {
                        cm |= 1 << c;
                        nm |= 1 << n;
                        gm |= 1 << g;
                    }
                    g += 1;
                }
                n += 1;
            }
            c += 1;
        }
        Self {
            cells: masked,
            cases: CaseMask(cm),
            nums: NumMask(nm),
            genders: GenderMask(gm),
        }
    }

    /// Exact cell-set union (never introduces cross-cell Cartesian phantoms).
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        if self.cells == 0 && other.cells == 0 {
            Self {
                cells: 0,
                cases: self.cases.union(other.cases),
                nums: self.nums.union(other.nums),
                genders: self.genders.union(other.genders),
            }
        } else {
            Self::from_cells(self.cells | other.cells)
        }
    }

    /// Exact cell-set restriction to `allowed` grammatical cases, narrowing
    /// number and gender automatically when only a subset of cells survives!
    #[inline]
    pub const fn restrict_cases(self, allowed: CaseMask) -> Self {
        let mask = Self::new(allowed, NumMask::BOTH, GenderMask::ALL).cells;
        Self::from_cells(self.cells & mask)
    }

    /// Exact cellwise modifier-head unification in `O(1)` bitwise AND.
    /// Plural adjectives/determiners carry `GenderMask::ALL` on their plural cells,
    /// so `mod_agr.cells & head_agr.cells` simultaneously preserves the head noun's
    /// lexical gender AND enforces `два` (`MASC_NEUT`) vs `две` (`FEM`)!
    #[inline]
    pub fn unify_modifier_with_head(mod_agr: Self, head_agr: Self) -> Option<Self> {
        let inter = mod_agr.cells & head_agr.cells;
        if inter == 0 {
            None
        } else {
            Some(Self::from_cells(inter))
        }
    }

    /// Unify all morphological readings of a modifier token against `head_agr`,
    /// unioning surviving exact cells.
    pub fn unify_readings_with_head(mods: &[MorphReading], head_agr: Self) -> Option<Self> {
        let mut cells = 0u64;
        for mr in mods {
            cells |= mr.agr.cells & head_agr.cells;
        }
        if cells == 0 {
            None
        } else {
            Some(Self::from_cells(cells))
        }
    }

    /// Unify all readings of a modifier token against all nominal readings of a head token.
    pub fn unify_mod_and_noun(mods: &[MorphReading], heads: &[MorphReading]) -> Option<Self> {
        let mut cells = 0u64;
        for hr in heads {
            if !matches!(hr.pos, Pos::Noun | Pos::Pronoun) {
                continue;
            }
            if let Some(u) = Self::unify_readings_with_head(mods, hr.agr) {
                cells |= u.cells;
            }
        }
        if cells == 0 {
            None
        } else {
            Some(Self::from_cells(cells))
        }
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

fn is_velar(c: char) -> bool {
    matches!(c, 'к' | 'г' | 'х')
}

fn is_hushing(c: char) -> bool {
    matches!(c, 'ж' | 'ш' | 'ч' | 'щ')
}

fn is_velar_or_hushing(c: char) -> bool {
    is_velar(c) || is_hushing(c)
}

fn fem_a_gen_pl(lemma: &str, stem: &str) -> String {
    match lemma {
        "точка" => return "точек".to_string(),
        "стрелка" => return "стрелок".to_string(),
        "скобка" => return "скобок".to_string(),
        "ошибка" => return "ошибок".to_string(),
        "клетка" => return "клеток".to_string(),
        "связка" => return "связок".to_string(),
        "буква" => return "букв".to_string(),
        "перестановка" => return "перестановок".to_string(),
        "подстановка" => return "подстановок".to_string(),
        "цепочка" => return "цепочек".to_string(),
        "оценка" => return "оценок".to_string(),
        "решетка" => return "решеток".to_string(),
        "разметка" => return "разметок".to_string(),
        "окрестность" => return "окрестностей".to_string(),
        _ => {}
    }
    // Productive fleeting-vowel insertion before `-к` (`-вка -> -вок`, `-тка -> -ток`, `-чка -> -чек`, `-нка -> -нок`):
    if let Some(pre) = stem.strip_suffix('к') {
        if let Some(prev) = pre.chars().last() {
            if matches!(prev, 'в' | 'т' | 'д' | 'б' | 'п' | 'м' | 'с' | 'з') {
                return format!("{pre}ок");
            }
            if matches!(prev, 'ч' | 'ш' | 'ж' | 'щ' | 'ц') {
                return format!("{pre}ек");
            }
            if prev == 'н' {
                return format!("{pre}ок");
            }
        }
    }
    stem.to_string()
}

/// Synthesize the 12 case-number forms of an inanimate or animate Russian noun
/// from its nominative singular headword and gender, returning `(surface, Agr)`.
pub fn synthesize_noun_paradigm(
    lemma_raw: &str,
    gender: GenderMask,
    animate: bool,
) -> Vec<(String, Agr)> {
    let lemma = normalize_ru(lemma_raw);

    // Heteroclite masculine `путь`:
    if lemma == "путь" {
        return vec![
            ("путь".to_string(), Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::MASC)),
            (
                "пути".to_string(),
                Agr::new(
                    CaseMask::GEN.union(CaseMask::DAT).union(CaseMask::PREP),
                    NumMask::SG,
                    GenderMask::MASC,
                )
                .union(Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::MASC)),
            ),
            ("путем".to_string(), Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::MASC)),
            ("путей".to_string(), Agr::new(CaseMask::GEN, NumMask::PL, GenderMask::MASC)),
            ("путям".to_string(), Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::MASC)),
            ("путями".to_string(), Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::MASC)),
            ("путях".to_string(), Agr::new(CaseMask::PREP, NumMask::PL, GenderMask::MASC)),
        ];
    }

    // Neuter `-о` nouns with `-ья` plural stem (`дерево`, `звено`, `крыло`):
    if matches!(lemma.as_str(), "дерево" | "звено" | "крыло") {
        let s = lemma.strip_suffix('о').unwrap();
        return vec![
            (format!("{s}о"), Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT)),
            (format!("{s}а"), Agr::new(CaseMask::GEN, NumMask::SG, GenderMask::NEUT)),
            (format!("{s}у"), Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::NEUT)),
            (format!("{s}ом"), Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::NEUT)),
            (format!("{s}е"), Agr::new(CaseMask::PREP, NumMask::SG, GenderMask::NEUT)),
            (format!("{s}ья"), Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::NEUT)),
            (format!("{s}ьев"), Agr::new(CaseMask::GEN, NumMask::PL, GenderMask::NEUT)),
            (format!("{s}ьям"), Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::NEUT)),
            (format!("{s}ьями"), Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::NEUT)),
            (format!("{s}ьях"), Agr::new(CaseMask::PREP, NumMask::PL, GenderMask::NEUT)),
        ];
    }

    // Substantivized feminine adjectives (`прямая`, `кривая`, `производная`, `переменная`, `образующая`):
    if (lemma.ends_with("ая") || lemma.ends_with("яя")) && gender == GenderMask::FEM {
        let soft = lemma.ends_with("яя") || lemma.ends_with("щая") || lemma.ends_with("чая");
        let stem = lemma
            .strip_suffix("ая")
            .or_else(|| lemma.strip_suffix("яя"))
            .unwrap();
        let obl_sg = if soft { "ей" } else { "ой" };
        let acc_sg = if lemma.ends_with("яя") { "юю" } else { "ую" };
        let y_or_i = if soft || stem.chars().last().is_some_and(is_velar_or_hushing) {
            "и"
        } else {
            "ы"
        };
        return vec![
            (lemma.clone(), Agr::new(CaseMask::NOM, NumMask::SG, gender)),
            (
                format!("{stem}{obl_sg}"),
                Agr::new(
                    CaseMask::GEN
                        .union(CaseMask::DAT)
                        .union(CaseMask::INSTR)
                        .union(CaseMask::PREP),
                    NumMask::SG,
                    gender,
                ),
            ),
            (format!("{stem}{acc_sg}"), Agr::new(CaseMask::ACC, NumMask::SG, gender)),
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

    let mut cells: Vec<(String, CaseMask, NumMask)> = Vec::with_capacity(14);

    if lemma.ends_with("ия") {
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
        cells.push((
            format!("{s}ии"),
            if animate { CaseMask::NOM } else { CaseMask::NOM_ACC },
            NumMask::PL,
        ));
        if animate {
            cells.push((format!("{s}ий"), CaseMask::ACC, NumMask::PL));
        }
        cells.push((format!("{s}ий"), CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}иям"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}иями"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}иях"), CaseMask::PREP, NumMask::PL));
    } else if lemma.ends_with("ие") {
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
        let use_ej = is_hushing(last) || last == 'ц';
        let (instr_sg_end, instr_sg_alt) = if use_ej {
            ("ей", "ею")
        } else {
            ("ой", "ою")
        };
        let gen_pl = fem_a_gen_pl(&lemma, s);
        cells.push((format!("{s}а"), CaseMask::NOM, NumMask::SG));
        cells.push((format!("{s}{gen_sg_end}"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}е"), CaseMask::DAT.union(CaseMask::PREP), NumMask::SG));
        cells.push((format!("{s}у"), CaseMask::ACC, NumMask::SG));
        cells.push((format!("{s}{instr_sg_end}"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}{instr_sg_alt}"), CaseMask::INSTR, NumMask::SG));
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
        let gen_pl = match lemma.as_str() {
            "доля" => "долей".to_string(),
            "петля" => "петель".to_string(),
            "статья" => "статей".to_string(),
            "семья" => "семей".to_string(),
            _ if s.ends_with('ь') => format!("{}ей", s.strip_suffix('ь').unwrap()),
            _ => format!("{s}ь"),
        };
        cells.push((format!("{s}я"), CaseMask::NOM, NumMask::SG));
        cells.push((format!("{s}и"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}е"), CaseMask::DAT.union(CaseMask::PREP), NumMask::SG));
        cells.push((format!("{s}ю"), CaseMask::ACC, NumMask::SG));
        cells.push((format!("{s}ей"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}ею"), CaseMask::INSTR, NumMask::SG));
        cells.push((
            format!("{s}и"),
            if animate { CaseMask::NOM } else { CaseMask::NOM_ACC },
            NumMask::PL,
        ));
        if animate {
            cells.push((gen_pl.clone(), CaseMask::ACC, NumMask::PL));
        }
        cells.push((gen_pl, CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}ям"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}ями"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}ях"), CaseMask::PREP, NumMask::PL));
    } else if lemma.ends_with('о') {
        let s = lemma.strip_suffix('о').unwrap();
        let gen_pl = match lemma.as_str() {
            "число" => "чисел".to_string(),
            "кольцо" => "колец".to_string(),
            "полукольцо" => "полуколец".to_string(),
            "ядро" => "ядер".to_string(),
            "ребро" => "ребер".to_string(),
            _ => s.to_string(),
        };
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
        let s = lemma.strip_suffix('й').unwrap();
        cells.push((
            format!("{s}й"),
            if animate { CaseMask::NOM } else { CaseMask::NOM_ACC },
            NumMask::SG,
        ));
        if animate {
            cells.push((format!("{s}я"), CaseMask::ACC, NumMask::SG));
        }
        cells.push((format!("{s}я"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}ю"), CaseMask::DAT, NumMask::SG));
        cells.push((format!("{s}ем"), CaseMask::INSTR, NumMask::SG));
        if s.ends_with('и') {
            cells.push((format!("{s}и"), CaseMask::PREP, NumMask::SG));
        } else {
            cells.push((format!("{s}е"), CaseMask::PREP, NumMask::SG));
        }
        cells.push((
            format!("{s}и"),
            if animate { CaseMask::NOM } else { CaseMask::NOM_ACC },
            NumMask::PL,
        ));
        if animate {
            cells.push((format!("{s}ев"), CaseMask::ACC, NumMask::PL));
        }
        cells.push((format!("{s}ев"), CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}ям"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}ями"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}ях"), CaseMask::PREP, NumMask::PL));
    } else if lemma.ends_with('ь') {
        let s = match lemma.as_str() {
            "корень" => "корн",
            _ => lemma.strip_suffix('ь').unwrap(),
        };
        cells.push((
            lemma.clone(),
            if animate { CaseMask::NOM } else { CaseMask::NOM_ACC },
            NumMask::SG,
        ));
        if animate {
            cells.push((format!("{s}я"), CaseMask::ACC, NumMask::SG));
        }
        cells.push((format!("{s}я"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}ю"), CaseMask::DAT, NumMask::SG));
        cells.push((format!("{s}ем"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}е"), CaseMask::PREP, NumMask::SG));
        cells.push((
            format!("{s}и"),
            if animate { CaseMask::NOM } else { CaseMask::NOM_ACC },
            NumMask::PL,
        ));
        if animate {
            cells.push((format!("{s}ей"), CaseMask::ACC, NumMask::PL));
        }
        cells.push((format!("{s}ей"), CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}ям"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}ями"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}ях"), CaseMask::PREP, NumMask::PL));
    } else {
        // Declension 2 consonant-final masculine (with fleeting-vowel stem & gen_pl overrides):
        let (s, gen_pl_override): (String, Option<&str>) = match lemma.as_str() {
            "конец" => ("конц".to_string(), Some("концов")),
            "образец" => ("образц".to_string(), Some("образцов")),
            "узел" => ("узл".to_string(), Some("узлов")),
            "угол" => ("угл".to_string(), Some("углов")),
            "отрезок" => ("отрезк".to_string(), Some("отрезков")),
            "остаток" => ("остатк".to_string(), Some("остатков")),
            "порядок" => ("порядк".to_string(), Some("порядков")),
            "рисунок" => ("рисунк".to_string(), Some("рисунков")),
            "недостаток" => ("недостатк".to_string(), Some("недостатков")),
            _ if lemma.ends_with("ок") && lemma.chars().count() >= 5 => {
                let st = format!("{}к", lemma.strip_suffix("ок").unwrap());
                (st, None)
            }
            _ => (lemma.clone(), None),
        };
        let last = s.chars().last().unwrap_or('т');
        let nom_pl_end = if is_velar_or_hushing(last) { "и" } else { "ы" };
        let instr_sg_end = if is_hushing(last) { "ем" } else { "ом" };
        let gen_pl = if let Some(ov) = gen_pl_override {
            ov.to_string()
        } else if is_hushing(last) {
            format!("{s}ей")
        } else if last == 'ц' {
            format!("{s}ев")
        } else {
            format!("{s}ов")
        };
        cells.push((
            lemma.clone(),
            if animate { CaseMask::NOM } else { CaseMask::NOM_ACC },
            NumMask::SG,
        ));
        if animate {
            cells.push((format!("{s}а"), CaseMask::ACC, NumMask::SG));
        }
        cells.push((format!("{s}а"), CaseMask::GEN, NumMask::SG));
        cells.push((format!("{s}у"), CaseMask::DAT, NumMask::SG));
        cells.push((format!("{s}{instr_sg_end}"), CaseMask::INSTR, NumMask::SG));
        cells.push((format!("{s}е"), CaseMask::PREP, NumMask::SG));
        if matches!(lemma.as_str(), "ряд" | "шар" | "вид" | "угол") {
            cells.push((format!("{s}у"), CaseMask::PREP, NumMask::SG));
        }
        cells.push((
            format!("{s}{nom_pl_end}"),
            if animate { CaseMask::NOM } else { CaseMask::NOM_ACC },
            NumMask::PL,
        ));
        if animate {
            cells.push((gen_pl.clone(), CaseMask::ACC, NumMask::PL));
        }
        cells.push((gen_pl, CaseMask::GEN, NumMask::PL));
        cells.push((format!("{s}ам"), CaseMask::DAT, NumMask::PL));
        cells.push((format!("{s}ами"), CaseMask::INSTR, NumMask::PL));
        cells.push((format!("{s}ах"), CaseMask::PREP, NumMask::PL));
    }

    let mut merged: HashMap<String, Agr> = HashMap::new();
    for (surf, cm, nm) in cells {
        let cell_agr = Agr::new(cm, nm, gender);
        merged
            .entry(surf)
            .and_modify(|e| *e = e.union(cell_agr))
            .or_insert(cell_agr);
    }
    let mut out: Vec<(String, Agr)> = merged.into_iter().collect();
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// Synthesize all long-form adjectival / participial cells from a masculine
/// nominative singular citation form.
pub fn synthesize_adj_paradigm(lemma_raw: &str) -> Vec<(String, Agr)> {
    let lemma = normalize_ru(lemma_raw);

    // Irregular soft-`ь` ordinal/pronominal `третий`:
    if lemma == "третий" {
        return vec![
            ("третий".to_string(), Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::MASC)),
            ("третье".to_string(), Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT)),
            ("третья".to_string(), Agr::new(CaseMask::NOM, NumMask::SG, GenderMask::FEM)),
            ("третью".to_string(), Agr::new(CaseMask::ACC, NumMask::SG, GenderMask::FEM)),
            (
                "третьего".to_string(),
                Agr::new(CaseMask::GEN.union(CaseMask::ACC), NumMask::SG, GenderMask::MASC_NEUT),
            ),
            ("третьему".to_string(), Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT)),
            (
                "третьим".to_string(),
                Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT)
                    .union(Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL)),
            ),
            ("третьем".to_string(), Agr::new(CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT)),
            ("третьей".to_string(), Agr::new(CaseMask::OBLIQUE, NumMask::SG, GenderMask::FEM)),
            ("третьи".to_string(), Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL)),
            (
                "третьих".to_string(),
                Agr::new(
                    CaseMask::GEN.union(CaseMask::PREP).union(CaseMask::ACC),
                    NumMask::PL,
                    GenderMask::ALL,
                ),
            ),
            ("третьими".to_string(), Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL)),
        ];
    }

    // Possessive-style mathematical adjectives: `евклидов`, `гильбертов`, `банахов`, `декартов`, `булев`, `абелев`
    if lemma.ends_with("ов") || lemma.ends_with("ев") {
        let s = &lemma;
        return vec![
            (s.clone(), Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::MASC)),
            (format!("{s}о"), Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT)),
            (
                format!("{s}а"),
                Agr::new(CaseMask::NOM, NumMask::SG, GenderMask::FEM)
                    .union(Agr::new(CaseMask::GEN, NumMask::SG, GenderMask::MASC_NEUT)),
            ),
            (
                format!("{s}у"),
                Agr::new(CaseMask::ACC, NumMask::SG, GenderMask::FEM)
                    .union(Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT)),
            ),
            (format!("{s}ого"), Agr::new(CaseMask::GEN, NumMask::SG, GenderMask::MASC_NEUT)),
            (format!("{s}ому"), Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT)),
            (
                format!("{s}ым"),
                Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT)
                    .union(Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL)),
            ),
            (format!("{s}ом"), Agr::new(CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT)),
            (format!("{s}е"), Agr::new(CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT)),
            (
                format!("{s}ой"),
                Agr::new(CaseMask::OBLIQUE, NumMask::SG, GenderMask::FEM),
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
            (format!("{s}ыми"), Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL)),
        ];
    }

    let (stem, soft) = if let Some(s) = lemma.strip_suffix("ый") {
        (s, false)
    } else if let Some(s) = lemma.strip_suffix("ой") {
        (s, false)
    } else if let Some(s) = lemma.strip_suffix("ий") {
        let last = s.chars().last().unwrap_or('к');
        let is_soft = !is_velar(last);
        (s, is_soft)
    } else {
        return vec![(lemma, Agr::ALL)];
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
            Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT)
                .union(Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL)),
        ),
        (
            format!("{stem}{prep_mn}"),
            Agr::new(CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT),
        ),
        (
            format!("{stem}{obl_f}"),
            Agr::new(CaseMask::OBLIQUE, NumMask::SG, GenderMask::FEM),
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
            format!("{stem}{i_or_y}ми"),
            Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL),
        ),
    ]
}

/// Preposition case-government table in Russian mathematical prose.
pub fn preposition_cases(prep: &str) -> Option<CaseMask> {
    match normalize_ru(prep).as_str() {
        "из" | "изо" | "от" | "ото" | "до" | "для" | "без" | "безо" | "у" | "кроме"
        | "вместо" | "около" | "внутри" | "вне" | "после" | "среди" | "относительно" => {
            Some(CaseMask::GEN)
        }
        "к" | "ко" | "благодаря" | "согласно" | "вопреки" => Some(CaseMask::DAT),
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
            if r.lemma == reading.lemma && r.pos == reading.pos {
                r.agr = r.agr.union(reading.agr);
                return;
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
        // Russian long-form reflexive participles (`содержащийся`, `являющийся`, `делящийся`,
        // `сходящийся`) ALWAYS take `-ся` across all 13 surface cells, even after vowels
        // (`содержащаяся`, `содержащееся`, `содержащиеся`, NOT `-сь`!).
        if let Some(base) = norm_lemma.strip_suffix("ся") {
            for (surf, agr) in synthesize_adj_paradigm(base) {
                self.add_reading(
                    &format!("{surf}ся"),
                    MorphReading {
                        lemma: norm_lemma.clone(),
                        pos,
                        agr,
                    },
                );
            }
            return;
        }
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
    }

    /// Analyze a Russian surface token, handling hyphenated compounds (`n-мерным`,
    /// `Коши-Буняковского`, `теоретико-множественные`) and falling back to rule-based
    /// suffix feature inference for out-of-vocabulary stems.
    pub fn analyze(&self, token: &str) -> Vec<MorphReading> {
        let key = normalize_ru(token);
        if let Some(hits) = self.forms.get(&key) {
            return hits.clone();
        }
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

    fn classify_adj_or_ptcp(stem: &str) -> Pos {
        if stem.ends_with("ющ")
            || stem.ends_with("ущ")
            || stem.ends_with("ащ")
            || stem.ends_with("ящ")
            || stem.ends_with("вш")
            || stem.ends_with("ш")
            || stem.ends_with("нн")
            || stem.ends_with("ем")
            || stem.ends_with("им")
        {
            Pos::Participle
        } else {
            Pos::Adj
        }
    }

    /// Rule-based suffix analyzer emitting exact cell-masks for unseen Russian words.
    fn fallback_analyze(&self, w: &str) -> Vec<MorphReading> {
        let mut out = Vec::new();

        // 1. Check productive gerund suffixes BEFORE `-ая` adjective fallback!
        if (w.ends_with("уя") || w.ends_with("юя") || w.ends_with("ивая") || w.ends_with("ывая"))
            && w.chars().count() >= 5
        {
            out.push(MorphReading {
                lemma: w.to_string(),
                pos: Pos::Gerund,
                agr: Agr::EMPTY,
            });
            return out;
        }
        if (w.ends_with("ав") || w.ends_with("яв") || w.ends_with("ив") || w.ends_with("ыв") || w.ends_with("ев"))
            && w.chars().count() >= 5
            && !w.ends_with("оев")
            && !w.ends_with("аев")
        {
            // Exclude possessive `-ев` adjectives unless clearly verbal `-ив`/`-ав`:
            if w.ends_with("ив") || w.ends_with("ав") || w.ends_with("яв") || w.ends_with("ыв") {
                out.push(MorphReading {
                    lemma: w.to_string(),
                    pos: Pos::Gerund,
                    agr: Agr::EMPTY,
                });
                return out;
            }
        }

        // 2. Reflexive long-form participle fallback (`...щийся`, `...щаяся`, etc.):
        if let Some(non_refl) = w.strip_suffix("ся") {
            let sub = self.fallback_analyze(non_refl);
            if sub.iter().any(|r| matches!(r.pos, Pos::Adj | Pos::Participle)) {
                return sub
                    .into_iter()
                    .filter(|r| matches!(r.pos, Pos::Adj | Pos::Participle))
                    .map(|r| MorphReading {
                        lemma: format!("{}ся", r.lemma),
                        pos: Pos::Participle,
                        agr: r.agr,
                    })
                    .collect();
            }
        }

        // 3. Decisive adjective / participle endings:
        for (suf, agr, rest) in [
            (
                "ого",
                Agr::new(CaseMask::GEN.union(CaseMask::ACC), NumMask::SG, GenderMask::MASC_NEUT),
                "ый",
            ),
            (
                "его",
                Agr::new(CaseMask::GEN.union(CaseMask::ACC), NumMask::SG, GenderMask::MASC_NEUT),
                "ий",
            ),
            ("ому", Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT), "ый"),
            ("ему", Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT), "ий"),
            ("ыми", Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL), "ый"),
            ("ими", Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL), "ий"),
            (
                "ых",
                Agr::new(CaseMask::GEN.union(CaseMask::PREP).union(CaseMask::ACC), NumMask::PL, GenderMask::ALL),
                "ый",
            ),
            (
                "их",
                Agr::new(CaseMask::GEN.union(CaseMask::PREP).union(CaseMask::ACC), NumMask::PL, GenderMask::ALL),
                "ий",
            ),
            ("ую", Agr::new(CaseMask::ACC, NumMask::SG, GenderMask::FEM), "ый"),
            ("юю", Agr::new(CaseMask::ACC, NumMask::SG, GenderMask::FEM), "ий"),
            ("ая", Agr::new(CaseMask::NOM, NumMask::SG, GenderMask::FEM), "ый"),
            ("яя", Agr::new(CaseMask::NOM, NumMask::SG, GenderMask::FEM), "ий"),
            ("ое", Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT), "ый"),
            ("ее", Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT), "ий"),
            ("ые", Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL), "ый"),
            ("ие", Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL), "ий"),
            (
                "ым",
                Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT)
                    .union(Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL)),
                "ый",
            ),
            (
                "им",
                Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT)
                    .union(Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL)),
                "ий",
            ),
            ("ый", Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::MASC), "ый"),
            ("ий", Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::MASC), "ий"),
            ("ой", Agr::new(CaseMask::OBLIQUE, NumMask::SG, GenderMask::FEM), "ый"),
            ("ей", Agr::new(CaseMask::OBLIQUE, NumMask::SG, GenderMask::FEM), "ий"),
        ] {
            if let Some(stem) = w.strip_suffix(suf) {
                if stem.chars().count() >= 3 && !(suf == "ие" && stem.ends_with('н')) {
                    let pos = Self::classify_adj_or_ptcp(stem);
                    out.push(MorphReading {
                        lemma: format!("{stem}{rest}"),
                        pos,
                        agr,
                    });
                    return out;
                }
            }
        }

        // 4. `-ство` nouns are always neuter:
        for (suf, agr) in [
            ("ство", Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT)),
            (
                "ства",
                Agr::new(CaseMask::GEN, NumMask::SG, GenderMask::NEUT)
                    .union(Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::NEUT)),
            ),
            ("ству", Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::NEUT)),
            ("ством", Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::NEUT)),
            ("стве", Agr::new(CaseMask::PREP, NumMask::SG, GenderMask::NEUT)),
            ("ств", Agr::new(CaseMask::GEN, NumMask::PL, GenderMask::NEUT)),
            ("ствам", Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::NEUT)),
            ("ствами", Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::NEUT)),
            ("ствах", Agr::new(CaseMask::PREP, NumMask::PL, GenderMask::NEUT)),
        ] {
            if let Some(stem) = w.strip_suffix(suf) {
                if stem.chars().count() >= 2 {
                    out.push(MorphReading {
                        lemma: format!("{stem}ство"),
                        pos: Pos::Noun,
                        agr,
                    });
                    return out;
                }
            }
        }

        // Default unknown noun fallback:
        out.push(MorphReading {
            lemma: w.to_string(),
            pos: Pos::Noun,
            agr: Agr::ALL,
        });
        out
    }

    fn seed_core_vocabulary(&mut self) {
        // Prepositions (exact match with `preposition_cases`)
        for p in [
            "в", "во", "на", "из", "изо", "от", "ото", "до", "для", "без", "безо", "у", "к", "ко",
            "по", "через", "про", "над", "надо", "между", "перед", "передо", "с", "со", "за",
            "под", "подо", "при", "о", "об", "обо", "кроме", "вместо", "около", "внутри", "вне",
            "после", "среди", "относительно", "благодаря", "согласно", "вопреки",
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
        for c in [
            "и", "или", "а", "но", "что", "если", "то", "когда", "либо", "причем", "так", "как",
            "пусть",
        ] {
            if c != "пусть" {
                self.add_reading(
                    c,
                    MorphReading {
                        lemma: c.to_string(),
                        pos: Pos::Conjunction,
                        agr: Agr::EMPTY,
                    },
                );
            }
        }
        for pt in ["не", "ни", "же", "ли", "бы", "лишь", "только", "хотя"] {
            self.add_reading(
                pt,
                MorphReading {
                    lemma: pt.to_string(),
                    pos: Pos::Particle,
                    agr: Agr::EMPTY,
                },
            );
        }
        for adv in [
            "очевидно", "тогда", "следовательно", "обратно", "действительно", "символически",
            "зачастую", "сразу", "непосредственно", "аналогично", "ниже", "снова", "взаимно",
            "например", "заранее", "поэтому", "целесообразно", "удобно", "просто", "здесь",
            "отсюда", "значит", "также", "конечно", "почти", "точно", "аналитически", "больше",
            "меньше", "можно", "нельзя", "верно", "достаточно",
        ] {
            self.add_reading(
                adv,
                MorphReading {
                    lemma: adv.to_string(),
                    pos: Pos::Adverb,
                    agr: Agr::EMPTY,
                },
            );
        }

        // Closed-class personal pronouns (`Pos::Pronoun`) & indeclinable possessives (`Pos::Determiner`)
        self.seed_pronouns();

        // Core mathematical nouns (Kolmogorov-Fomin Ch. I & II, Arnold, Kourovka)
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
            ("ядро", GenderMask::NEUT),
            ("ребро", GenderMask::NEUT),
            ("дерево", GenderMask::NEUT),
            ("звено", GenderMask::NEUT),
            ("поле", GenderMask::NEUT),
            ("расстояние", GenderMask::NEUT),
            ("отображение", GenderMask::NEUT),
            ("пересечение", GenderMask::NEUT),
            ("объединение", GenderMask::NEUT),
            ("дополнение", GenderMask::NEUT),
            ("вычитание", GenderMask::NEUT),
            ("сложение", GenderMask::NEUT),
            ("умножение", GenderMask::NEUT),
            ("произведение", GenderMask::NEUT),
            ("обозначение", GenderMask::NEUT),
            ("определение", GenderMask::NEUT),
            ("утверждение", GenderMask::NEUT),
            ("предложение", GenderMask::NEUT),
            ("следствие", GenderMask::NEUT),
            ("упражнение", GenderMask::NEUT),
            ("доказательство", GenderMask::NEUT),
            ("условие", GenderMask::NEUT),
            ("уравнение", GenderMask::NEUT),
            ("решение", GenderMask::NEUT),
            ("значение", GenderMask::NEUT),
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
            ("действие", GenderMask::NEUT),
            ("вращение", GenderMask::NEUT),
            ("деление", GenderMask::NEUT),
            ("складывание", GenderMask::NEUT),
            ("основа", GenderMask::FEM),
            ("пара", GenderMask::FEM),
            ("точка", GenderMask::FEM),
            ("аксиома", GenderMask::FEM),
            ("буква", GenderMask::FEM),
            ("сумма", GenderMask::FEM),
            ("группа", GenderMask::FEM),
            ("подгруппа", GenderMask::FEM),
            ("формула", GenderMask::FEM),
            ("теорема", GenderMask::FEM),
            ("лемма", GenderMask::FEM),
            ("проблема", GenderMask::FEM),
            ("гипотеза", GenderMask::FEM),
            ("система", GenderMask::FEM),
            ("алгебра", GenderMask::FEM),
            ("подалгебра", GenderMask::FEM),
            ("метрика", GenderMask::FEM),
            ("мера", GenderMask::FEM),
            ("норма", GenderMask::FEM),
            ("оценка", GenderMask::FEM),
            ("перестановка", GenderMask::FEM),
            ("подстановка", GenderMask::FEM),
            ("решетка", GenderMask::FEM),
            ("цепочка", GenderMask::FEM),
            ("скобка", GenderMask::FEM),
            ("вершина", GenderMask::FEM),
            ("граница", GenderMask::FEM),
            ("матрица", GenderMask::FEM),
            ("единица", GenderMask::FEM),
            ("орбита", GenderMask::FEM),
            ("компонента", GenderMask::FEM),
            ("координата", GenderMask::FEM),
            ("величина", GenderMask::FEM),
            ("длина", GenderMask::FEM),
            ("доля", GenderMask::FEM),
            ("петля", GenderMask::FEM),
            ("статья", GenderMask::FEM),
            ("глава", GenderMask::FEM),
            ("природа", GenderMask::FEM),
            ("математика", GenderMask::FEM),
            ("задача", GenderMask::FEM),
            ("прямая", GenderMask::FEM),
            ("кривая", GenderMask::FEM),
            ("производная", GenderMask::FEM),
            ("переменная", GenderMask::FEM),
            ("образующая", GenderMask::FEM),
            ("функция", GenderMask::FEM),
            ("операция", GenderMask::FEM),
            ("симметрия", GenderMask::FEM),
            ("индукция", GenderMask::FEM),
            ("изометрия", GenderMask::FEM),
            ("инволюция", GenderMask::FEM),
            ("биекция", GenderMask::FEM),
            ("проекция", GenderMask::FEM),
            ("теория", GenderMask::FEM),
            ("топология", GenderMask::FEM),
            ("геометрия", GenderMask::FEM),
            ("дисциплина", GenderMask::FEM),
            ("разность", GenderMask::FEM),
            ("часть", GenderMask::FEM),
            ("мощность", GenderMask::FEM),
            ("степень", GenderMask::FEM),
            ("площадь", GenderMask::FEM),
            ("окружность", GenderMask::FEM),
            ("поверхность", GenderMask::FEM),
            ("плоскость", GenderMask::FEM),
            ("размерность", GenderMask::FEM),
            ("четность", GenderMask::FEM),
            ("делимость", GenderMask::FEM),
            ("разрешимость", GenderMask::FEM),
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
            ("ось", GenderMask::FEM),
            ("ступень", GenderMask::FEM),
            ("область", GenderMask::FEM),
            ("ориентация", GenderMask::FEM),
            ("элемент", GenderMask::MASC),
            ("тетраэдр", GenderMask::MASC),
            ("поворот", GenderMask::MASC),
            ("подъем", GenderMask::MASC),
            ("цилиндр", GenderMask::MASC),
            ("кортеж", GenderMask::MASC),
            ("куб", GenderMask::MASC),
            ("объем", GenderMask::MASC),
            ("периметр", GenderMask::MASC),
            ("прямоугольник", GenderMask::MASC),
            ("символ", GenderMask::MASC),
            ("запас", GenderMask::MASC),
            ("пример", GenderMask::MASC),
            ("случай", GenderMask::MASC),
            ("критерий", GenderMask::MASC),
            ("треугольник", GenderMask::MASC),
            ("многогранник", GenderMask::MASC),
            ("многоугольник", GenderMask::MASC),
            ("многочлен", GenderMask::MASC),
            ("сегмент", GenderMask::MASC),
            ("отрезок", GenderMask::MASC),
            ("интервал", GenderMask::MASC),
            ("шар", GenderMask::MASC),
            ("ряд", GenderMask::MASC),
            ("путь", GenderMask::MASC),
            ("узел", GenderMask::MASC),
            ("угол", GenderMask::MASC),
            ("граф", GenderMask::MASC),
            ("цикл", GenderMask::MASC),
            ("предел", GenderMask::MASC),
            ("интеграл", GenderMask::MASC),
            ("идеал", GenderMask::MASC),
            ("модуль", GenderMask::MASC),
            ("нуль", GenderMask::MASC),
            ("ноль", GenderMask::MASC),
            ("корень", GenderMask::MASC),
            ("конец", GenderMask::MASC),
            ("образец", GenderMask::MASC),
            ("вектор", GenderMask::MASC),
            ("индекс", GenderMask::MASC),
            ("период", GenderMask::MASC),
            ("ранг", GenderMask::MASC),
            ("род", GenderMask::MASC),
            ("центр", GenderMask::MASC),
            ("коммутатор", GenderMask::MASC),
            ("коммутант", GenderMask::MASC),
            ("нормализатор", GenderMask::MASC),
            ("централизатор", GenderMask::MASC),
            ("автоморфизм", GenderMask::MASC),
            ("гомоморфизм", GenderMask::MASC),
            ("изоморфизм", GenderMask::MASC),
            ("эндоморфизм", GenderMask::MASC),
            ("делитель", GenderMask::MASC),
            ("множитель", GenderMask::MASC),
            ("знаменатель", GenderMask::MASC),
            ("числитель", GenderMask::MASC),
            ("показатель", GenderMask::MASC),
            ("коэффициент", GenderMask::MASC),
            ("переход", GenderMask::MASC),
            ("анализ", GenderMask::MASC),
            ("факт", GenderMask::MASC),
            ("результат", GenderMask::MASC),
            ("вопрос", GenderMask::MASC),
            ("класс", GenderMask::MASC),
            ("порядок", GenderMask::MASC),
            ("принцип", GenderMask::MASC),
            ("вид", GenderMask::MASC),
            ("остаток", GenderMask::MASC),
            ("образ", GenderMask::MASC),
            ("прообраз", GenderMask::MASC),
        ] {
            self.register_noun(noun, g, false);
        }

        // Proper genitive mathematical attributions (`неравенство Коши-Буняковского`, `тождество Лагранжа`, ...)
        for (surf, lemma) in [
            ("коши", "коши"),
            ("буняковского", "буняковский"),
            ("коши-буняковского", "коши-буняковский"),
            ("минковского", "минковский"),
            ("лагранжа", "лагранж"),
            ("чебышева", "чебышев"),
            ("арнольда", "арнольд"),
            ("бернсайда", "бернсайд"),
            ("фробениуса", "фробениус"),
            ("силова", "силов"),
            ("эйлера", "эйлер"),
            ("гамильтона", "гамильтон"),
            ("кэли", "кэли"),
        ] {
            self.add_reading(
                surf,
                MorphReading {
                    lemma: lemma.to_string(),
                    pos: Pos::Noun,
                    agr: Agr::new(CaseMask::GEN, NumMask::SG, GenderMask::MASC),
                },
            );
        }

        // Core mathematical adjectives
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
            "предельный",
            "произвольный",
            "пустой",
            "собственный",
            "изолированный",
            "арифметический",
            "евклидов",
            "абелев",
            "неабелев",
            "гильбертов",
            "банахов",
            "декартов",
            "булев",
            "чебышевский",
            "симметрический",
            "знакопеременный",
            "циклический",
            "нециклический",
            "нильпотентный",
            "разрешимый",
            "простой",
            "нормальный",
            "периодический",
            "свободный",
            "тривиальный",
            "нетривиальный",
            "неединичный",
            "примарный",
            "инъективный",
            "точный",
            "естественный",
            "трехмерный",
            "противоположный",
            "конгруэнтный",
            "биголоморфный",
            "аналитический",
            "иррациональный",
            "максимальный",
            "минимальный",
            "центральный",
            "локальный",
            "сопряженный",
            "изоморфный",
            "коммутативный",
            "ассоциативный",
            "дистрибутивный",
            "тождественный",
            "открытый",
            "замкнутый",
            "связный",
            "выпуклый",
            "гладкий",
            "плотный",
            "полный",
            "компактный",
            "ограниченный",
            "счетный",
            "конечный",
            "бесконечный",
            "упорядоченный",
            "бинарный",
            "линейный",
            "квадратичный",
            "основной",
            "важный",
            "важнейший",
            "общий",
            "прописной",
            "малый",
            "отличный",
            "равный",
            "различный",
            "взаимно-простой",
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
            self.register_adj(adj, Pos::Adj);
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
            "многий",
        ] {
            self.register_adj(det, Pos::Determiner);
        }

        self.seed_irregular_determiners();

        // Participles used in Kolmogorov-Fomin, Arnold, and Kourovka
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
            "индуцированный",
            "фиксированный",
            "заданный",
            "имеющий",
            "сохраняющий",
        ] {
            self.register_adj(ptcp, Pos::Participle);
        }

        // Short-form adjectives and passive participles
        for (lemma, m, f, n, pl) in [
            ("очевидный", "очевиден", "очевидна", "очевидно", "очевидны"),
            ("выполненный", "выполнен", "выполнена", "выполнено", "выполнены"),
            ("определенный", "определен", "определена", "определено", "определены"),
            ("введенный", "введен", "введена", "введено", "введены"),
            ("доказанный", "доказан", "доказана", "доказано", "доказаны"),
            ("исключенный", "исключен", "исключена", "исключено", "исключены"),
            ("связанный", "связан", "связана", "связано", "связаны"),
            ("порожденный", "порожден", "порождена", "порождено", "порождены"),
            ("конечный", "конечен", "конечна", "конечно", "конечны"),
            ("абелев", "абелев", "абелева", "абелево", "абелевы"),
            ("тривиален", "тривиален", "тривиальна", "тривиально", "тривиальны"),
            ("изоморфный", "изоморфен", "изоморфна", "изоморфно", "изоморфны"),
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
            ("коммутировать", &["коммутирует", "коммутируют"]),
            ("порождать", &["порождает", "порождают"]),
            ("делить", &["делит", "делят"]),
            ("делиться", &["делится", "делятся"]),
            ("совпадать", &["совпадает", "совпадают"]),
            ("действовать", &["действует", "действуют", "действовать"]),
            ("обладать", &["обладает", "обладают"]),
            ("лежать", &["лежит", "лежат"]),
            ("найтись", &["найдется", "найдутся"]),
            ("мочь", &["может", "могут"]),
        ] {
            for &f in forms {
                self.add_reading(
                    f,
                    MorphReading {
                        lemma: lemma.to_string(),
                        pos: Pos::Verb,
                        agr: Agr::EMPTY,
                    },
                );
            }
        }
        for (lemma, surf) in [
            ("положить", "положив"),
            ("полагать", "полагая"),
            ("обобщать", "обобщая"),
            ("рассматривать", "рассматривая"),
            ("использовать", "используя"),
            ("вычесть", "вычтя"),
            ("сложить", "сложив"),
            ("разделить", "разделив"),
            ("умножить", "умножив"),
            ("получить", "получив"),
        ] {
            self.add_reading(
                surf,
                MorphReading {
                    lemma: lemma.to_string(),
                    pos: Pos::Gerund,
                    agr: Agr::EMPTY,
                },
            );
        }
    }

    fn seed_pronouns(&mut self) {
        // Personal pronouns (`Pos::Pronoun`), including preposition-governed `н-` forms:
        for (surf, lemma, agr) in [
            ("мы", "мы", Agr::new(CaseMask::NOM, NumMask::PL, GenderMask::ALL)),
            ("нас", "мы", Agr::new(CaseMask::GEN.union(CaseMask::ACC).union(CaseMask::PREP), NumMask::PL, GenderMask::ALL)),
            ("нам", "мы", Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL)),
            ("нами", "мы", Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL)),
            ("он", "он", Agr::new(CaseMask::NOM, NumMask::SG, GenderMask::MASC)),
            ("оно", "оно", Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT)),
            ("она", "она", Agr::new(CaseMask::NOM, NumMask::SG, GenderMask::FEM)),
            ("они", "они", Agr::new(CaseMask::NOM, NumMask::PL, GenderMask::ALL)),
            ("его", "он", Agr::new(CaseMask::GEN.union(CaseMask::ACC), NumMask::SG, GenderMask::MASC_NEUT)),
            ("него", "он", Agr::new(CaseMask::GEN.union(CaseMask::ACC), NumMask::SG, GenderMask::MASC_NEUT)),
            ("ему", "он", Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT)),
            ("нему", "он", Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT)),
            (
                "им",
                "он",
                Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT)
                    .union(Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL)),
            ),
            (
                "ним",
                "он",
                Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT)
                    .union(Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL)),
            ),
            ("нем", "он", Agr::new(CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT)),
            ("ее", "она", Agr::new(CaseMask::GEN.union(CaseMask::ACC), NumMask::SG, GenderMask::FEM)),
            ("нее", "она", Agr::new(CaseMask::GEN.union(CaseMask::ACC), NumMask::SG, GenderMask::FEM)),
            ("ей", "она", Agr::new(CaseMask::DAT.union(CaseMask::INSTR), NumMask::SG, GenderMask::FEM)),
            ("ею", "она", Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::FEM)),
            (
                "ней",
                "она",
                Agr::new(CaseMask::DAT.union(CaseMask::INSTR).union(CaseMask::PREP), NumMask::SG, GenderMask::FEM),
            ),
            ("нею", "она", Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::FEM)),
            ("их", "они", Agr::new(CaseMask::GEN.union(CaseMask::ACC), NumMask::PL, GenderMask::ALL)),
            (
                "них",
                "они",
                Agr::new(CaseMask::GEN.union(CaseMask::ACC).union(CaseMask::PREP), NumMask::PL, GenderMask::ALL),
            ),
            ("ими", "они", Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL)),
            ("ними", "они", Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL)),
            ("собой", "себя", Agr::new(CaseMask::INSTR, NumMask::BOTH, GenderMask::ALL)),
        ] {
            self.add_reading(
                surf,
                MorphReading {
                    lemma: lemma.to_string(),
                    pos: Pos::Pronoun,
                    agr,
                },
            );
        }

        // Indeclinable possessive determiners (`его функции`, `ее аксиомам`, `их обобщения`):
        for poss in ["его", "ее", "их"] {
            self.add_reading(
                poss,
                MorphReading {
                    lemma: poss.to_string(),
                    pos: Pos::Determiner,
                    agr: Agr::ALL,
                },
            );
        }
    }

    fn seed_irregular_determiners(&mut self) {
        // `один` (singular + plural `одни/одних/одним/одними`)
        for (surf, agr) in [
            ("один", Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::MASC)),
            ("одно", Agr::new(CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT)),
            ("одна", Agr::new(CaseMask::NOM, NumMask::SG, GenderMask::FEM)),
            ("одну", Agr::new(CaseMask::ACC, NumMask::SG, GenderMask::FEM)),
            ("одного", Agr::new(CaseMask::GEN.union(CaseMask::ACC), NumMask::SG, GenderMask::MASC_NEUT)),
            ("одной", Agr::new(CaseMask::OBLIQUE, NumMask::SG, GenderMask::FEM)),
            ("одному", Agr::new(CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT)),
            (
                "одним",
                Agr::new(CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT)
                    .union(Agr::new(CaseMask::DAT, NumMask::PL, GenderMask::ALL)),
            ),
            ("одном", Agr::new(CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT)),
            ("одни", Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL)),
            (
                "одних",
                Agr::new(CaseMask::GEN.union(CaseMask::PREP).union(CaseMask::ACC), NumMask::PL, GenderMask::ALL),
            ),
            ("одними", Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL)),
        ] {
            self.add_reading(
                surf,
                MorphReading {
                    lemma: "один".to_string(),
                    pos: Pos::Numeral,
                    agr,
                },
            );
        }

        // Paucal numerals `два` (`MASC_NEUT` in `NOM_ACC`!) / `две` (`FEM` in `NOM_ACC`!), `три`, `четыре`
        self.add_reading(
            "два",
            MorphReading {
                lemma: "два".to_string(),
                pos: Pos::Numeral,
                agr: Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::MASC_NEUT),
            },
        );
        self.add_reading(
            "две",
            MorphReading {
                lemma: "два".to_string(),
                pos: Pos::Numeral,
                agr: Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::FEM),
            },
        );
        for (lemma, nom, gen_prep, dat, instr) in [
            ("два", None, "двух", "двум", "двумя"),
            ("три", Some("три"), "трех", "трем", "тремя"),
            ("четыре", Some("четыре"), "четырех", "четырем", "четырьмя"),
        ] {
            if let Some(n_surf) = nom {
                self.add_reading(
                    n_surf,
                    MorphReading {
                        lemma: lemma.to_string(),
                        pos: Pos::Numeral,
                        agr: Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL),
                    },
                );
            }
            self.add_reading(
                gen_prep,
                MorphReading {
                    lemma: lemma.to_string(),
                    pos: Pos::Numeral,
                    agr: Agr::new(CaseMask::GEN.union(CaseMask::PREP).union(CaseMask::ACC), NumMask::PL, GenderMask::ALL),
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

        // `5+` numerals (`пять`..`десять`) governing `GEN PL` in `NOM_ACC`
        for num5 in ["пять", "шесть", "семь", "восемь", "девять", "десять"] {
            let stem = if num5 == "восемь" {
                "восьм"
            } else {
                num5.strip_suffix('ь').unwrap()
            };
            self.add_reading(
                num5,
                MorphReading {
                    lemma: num5.to_string(),
                    pos: Pos::Numeral,
                    agr: Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL),
                },
            );
            self.add_reading(
                &format!("{stem}и"),
                MorphReading {
                    lemma: num5.to_string(),
                    pos: Pos::Numeral,
                    agr: Agr::new(CaseMask::GEN.union(CaseMask::DAT).union(CaseMask::PREP), NumMask::PL, GenderMask::ALL),
                },
            );
            self.add_reading(
                &format!("{stem}ью"),
                MorphReading {
                    lemma: num5.to_string(),
                    pos: Pos::Numeral,
                    agr: Agr::new(CaseMask::INSTR, NumMask::PL, GenderMask::ALL),
                },
            );
        }

        // `весь`, `этот`, `тот`, `сам`, `свой`
        for (lemma, m, n, f, acc_f, gen_mn, dat_mn, instr_mn, prep_mn, obl_f, pl, gen_pl, dat_pl, instr_pl) in [
            ("весь", "весь", "все", "вся", "всю", "всего", "всему", "всем", "всем", "всей", "все", "всех", "всем", "всеми"),
            ("этот", "этот", "это", "эта", "эту", "этого", "этому", "этим", "этом", "этой", "эти", "этих", "этим", "этими"),
            ("тот", "тот", "то", "та", "ту", "того", "тому", "тем", "том", "той", "те", "тех", "тем", "теми"),
            ("сам", "сам", "само", "сама", "саму", "самого", "самому", "самим", "самом", "самой", "сами", "самих", "самим", "самими"),
            ("свой", "свой", "свое", "своя", "свою", "своего", "своему", "своим", "своем", "своей", "свои", "своих", "своим", "своими"),
        ] {
            for (s, cm, nm, gm) in [
                (m, CaseMask::NOM_ACC, NumMask::SG, GenderMask::MASC),
                (n, CaseMask::NOM_ACC, NumMask::SG, GenderMask::NEUT),
                (f, CaseMask::NOM, NumMask::SG, GenderMask::FEM),
                (acc_f, CaseMask::ACC, NumMask::SG, GenderMask::FEM),
                (gen_mn, CaseMask::GEN.union(CaseMask::ACC), NumMask::SG, GenderMask::MASC_NEUT),
                (dat_mn, CaseMask::DAT, NumMask::SG, GenderMask::MASC_NEUT),
                (instr_mn, CaseMask::INSTR, NumMask::SG, GenderMask::MASC_NEUT),
                (prep_mn, CaseMask::PREP, NumMask::SG, GenderMask::MASC_NEUT),
                (obl_f, CaseMask::OBLIQUE, NumMask::SG, GenderMask::FEM),
                (pl, CaseMask::NOM_ACC, NumMask::PL, GenderMask::ALL),
                (gen_pl, CaseMask::GEN.union(CaseMask::PREP).union(CaseMask::ACC), NumMask::PL, GenderMask::ALL),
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

        assert_eq!(Agr::unify_mod_and_noun(&opredelennoj, &mnozhestva), None);
        assert_eq!(Agr::unify_mod_and_noun(&opredelennoj, &elementov), None);
        assert_eq!(Agr::unify_mod_and_noun(&opredelennoj, &rasstoyaniya), None);

        let unified_op = Agr::unify_mod_and_noun(&opredelennoj, &funktsii).unwrap();
        let unified_pod = Agr::unify_mod_and_noun(&podchinennoj, &funktsii).unwrap();
        assert_eq!(unified_op.nums, NumMask::SG);
        assert_eq!(unified_op.genders, GenderMask::FEM);
        assert!(unified_op.cases.contains(CaseMask::GEN));
        assert_eq!(unified_op, unified_pod);
    }

    #[test]
    fn exact_36_cell_mask_eliminates_cross_cell_phantoms() {
        let m = MorphAnalyzer::new();
        // `следующим` is `INSTR·SG·M/N` | `DAT·PL·ALL`.
        // Unified with an unconstrained neuter head, exact `cells` MUST NOT license `DAT·SG` or `INSTR·PL`!
        let sled = m.analyze("следующим");
        let head = Agr::new(CaseMask::ALL, NumMask::BOTH, GenderMask::NEUT);
        let u = Agr::unify_readings_with_head(&sled, head).unwrap();
        // Restricting `u` to `DAT` must force `PL` (zero `SG` cells!), and restricting to `INSTR` must force `SG`!
        assert_eq!(u.restrict_cases(CaseMask::DAT).nums, NumMask::PL);
        assert_eq!(u.restrict_cases(CaseMask::INSTR).nums, NumMask::SG);
    }

    #[test]
    fn reflexive_participles_and_irregular_paradigms_have_exact_forms() {
        let m = MorphAnalyzer::new();
        // Reflexive participle `содержащийся`: NO wildcard on citation, and `-ся` after vowels!
        let sod_m = &m.analyze("содержащийся")[0];
        assert_eq!(sod_m.agr.cases, CaseMask::NOM_ACC);
        assert_eq!(sod_m.agr.nums, NumMask::SG);
        assert_eq!(sod_m.agr.genders, GenderMask::MASC);

        let sod_f = &m.analyze("содержащаяся")[0];
        assert_eq!(sod_f.pos, Pos::Participle);
        assert_eq!(sod_f.lemma, "содержащийся");
        assert_eq!(sod_f.agr.cases, CaseMask::NOM);
        assert_eq!(sod_f.agr.genders, GenderMask::FEM);

        // `третий` soft-`ь` cells:
        let tret = &m.analyze("третьего")[0];
        assert_eq!(tret.lemma, "третий");
        assert!(tret.agr.cases.contains(CaseMask::GEN));

        // Irregular/fleeting nouns:
        assert_eq!(m.analyze("концов")[0].lemma, "конец");
        assert_eq!(m.analyze("узла")[0].lemma, "узел");
        assert_eq!(m.analyze("деревьев")[0].lemma, "дерево");
        assert_eq!(m.analyze("пути")[0].lemma, "путь");
        assert_eq!(m.analyze("перестановок")[0].lemma, "перестановка");

        // `два` vs `две` gender distinction:
        let dva = m.analyze("два");
        let dve = m.analyze("две");
        let fem_pl_head = Agr::new(CaseMask::NOM_ACC, NumMask::PL, GenderMask::FEM);
        assert_eq!(Agr::unify_readings_with_head(&dva, fem_pl_head), None);
        assert!(Agr::unify_readings_with_head(&dve, fem_pl_head).is_some());
    }
}
