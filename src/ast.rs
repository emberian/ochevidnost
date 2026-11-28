//! Typed Abstract Syntax Tree for Controlled Mathematical Russian (`.och`).

use crate::lexer::{MathExpr, MathFormula, MathNode};
use crate::morph::{Agr, CaseMask};

#[derive(Clone, Debug, PartialEq)]
pub struct Document {
    pub items: Vec<TopItem>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropKind {
    Theorem,
    Lemma,
    Proposition,
    Corollary,
    Example,
    Exercise,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TopItem {
    /// Expository commentary (`Проза. ... Конец прозы.`), elaborated to Lean doc-comment.
    Prose {
        text: String,
        line: usize,
    },
    /// Variable pre-typing convention (`[KF-I.17.3]`, `[S8]`).
    PreTypeConvention {
        target_np: NounPhrase,
        vars: Vec<String>,
        tuple_eq: Option<MathFormula>,
        line: usize,
    },
    /// Abuse-of-notation / carrier coercion declaration (`[S9]` on p. 54).
    CoercionConvention {
        bundle_np: NounPhrase,
        carrier_np: NounPhrase,
        line: usize,
    },
    /// Symbolic notation / synonym declaration (`[KF-I.17.4, 9]`).
    SymAlias {
        description: String,
        symbol: MathNode,
        line: usize,
    },
    /// Bundled two-component structure definition (`[S7]` + `[A1]–[A3]` on p. 54).
    BundleDef {
        label: Option<String>,
        definiendum_instr: NounPhrase,
        pair_vars: (String, String),
        carrier: CarrierField,
        operation: OperationField,
        axioms: Vec<AxiomClause>,
        line: usize,
    },
    /// Notion / operation definition in either passive (`<Instr> называется <Nom>`, `<Nom> называется <Instr>`)
    /// or active (`[Если ..., то] называем/назовем ...`) Russian word order.
    NotionDef {
        label: Option<String>,
        condition: Option<Statement>,
        definiendum_instr: NounPhrase,
        target_var: Option<String>,
        definiens: Option<NounPhrase>,
        sym_formula: Option<MathFormula>,
        line: usize,
    },
    /// Adjectival property definition (`[KF-I.17.8, 11]`).
    AdjPropertyDef {
        label: Option<String>,
        subject_nom: NounPhrase,
        restrictions: Vec<ModifierPred>,
        adj_instr_lemma: String,
        when_cond: Option<Statement>,
        line: usize,
    },
    /// Theorem, lemma, proposition, example, or exercise with optional proof.
    Proposition {
        kind: PropKind,
        label: Option<String>,
        assumptions: Vec<ProofStep>,
        goal: GoalKind,
        proof: Option<Vec<ProofStep>>,
        line: usize,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct CarrierField {
    pub head_lemma: String,
    pub paren_alias: Option<String>,
    pub var_name: String,
    pub element_lemma: Option<String>,
    pub element_alias: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct OperationField {
    pub role_lemma: String,
    pub adjectives: Vec<String>,
    pub kind_lemma: String,
    pub fn_name: String,
    pub arg_vars: Vec<String>,
    pub domain_vars: Vec<String>,
    pub domain_carrier: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct AxiomClause {
    pub index: u32,
    pub formula: MathFormula,
    pub russian_name: Option<NounPhrase>,
}

/// Grammatical Noun Phrase with resolved 36-cell `Agr` agreement.
#[derive(Clone, Debug, PartialEq)]
pub struct NounPhrase {
    pub determiner: Option<String>,
    pub numeral: Option<String>,
    pub adjectives: Vec<String>,
    pub head_lemma: String,
    pub head_surface: String,
    pub agr: Agr,
    pub paren_alias: Option<String>,
    pub sym: Option<MathNode>,
    pub gen_complements: Vec<NounPhrase>,
    pub pp_complements: Vec<PrepPhrase>,
    pub participles: Vec<ParticipleClause>,
    pub line: usize,
}

impl NounPhrase {
    /// Canonical Russian phrase key (`adjectives + head_lemma [+ gen_complements]`),
    /// used to index multi-word mathematical concepts (`метрический пространство`,
    /// `пространство изолированный точка`, `симметрический разность`).
    pub fn concept_key(&self) -> String {
        let base = if self.adjectives.is_empty() {
            self.head_lemma.clone()
        } else {
            format!("{} {}", self.adjectives.join(" "), self.head_lemma)
        };
        if self.gen_complements.is_empty() {
            base
        } else {
            let gens: Vec<String> = self
                .gen_complements
                .iter()
                .filter(|g| g.head_lemma != "_math")
                .map(|g| g.concept_key())
                .collect();
            if gens.is_empty() {
                base
            } else {
                format!("{base} {}", gens.join(" "))
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct PrepPhrase {
    pub prep: String,
    pub required_cases: CaseMask,
    pub np: Box<NounPhrase>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ParticipleClause {
    pub negated: bool,
    pub ptcp_lemma: String,
    pub agr: Agr,
    pub complements: Vec<PrepOrCaseArg>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum PrepOrCaseArg {
    Prep {
        prep: String,
        np: NounPhrase,
    },
    BareCase {
        np: NounPhrase,
    },
    NegGenitive {
        np: NounPhrase,
    },
    /// `хотя бы одному из множеств $A$ и $B$` (or `множеств $A_\alpha$`)
    AtLeastOneOf {
        sets: Vec<MathExpr>,
    },
    /// `как $A$, так и $B$`
    BothOf {
        first: MathExpr,
        second: MathExpr,
    },
    /// `каждому из множеств $A_\alpha$`
    EachOf {
        family: MathExpr,
    },
    ForVarsIn {
        vars: Vec<String>,
        carrier: String,
    },
    Math(MathNode),
}

#[derive(Clone, Debug, PartialEq)]
pub enum ModifierPred {
    DistinctFrom(Vec<MathExpr>),
    NotContainingAny(String),
    Participle(ParticipleClause),
}

#[derive(Clone, Debug, PartialEq)]
pub enum GoalKind {
    Statement(Statement),
    ConstructBundle {
        domain_for: Option<NounPhrase>,
        eq: MathFormula,
        result_np: NounPhrase,
        obvious: bool,
        alias_instr: Option<NounPhrase>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Statement {
    Math(MathFormula),
    MathList(Vec<MathFormula>),
    /// `<NP:nom> [с <NP:instr>] образует <NP:acc>`
    FormsStructure {
        carrier_np: NounPhrase,
        with_op: Option<(NounPhrase, MathFormula)>,
        target_np: NounPhrase,
    },
    /// `Любое множество содержит ∅ в качестве подмножества` / `<NP:nom> принадлежит <NP:dat>`
    VerbPred {
        subject: NounPhrase,
        negated: bool,
        verb_lemma: String,
        direct_obj: Option<NounPhrase>,
        dative_obj: Option<NounPhrase>,
        prep_args: Vec<PrepPhrase>,
    },
    /// `В <Loc> выполнена <NP:nom>`
    HoldsIn {
        locus: MathExpr,
        property_np: NounPhrase,
    },
    /// `<NP:nom> коммутативны / ассоциативны / очевидна, т. е. <FormulaList>`
    ShortPred {
        subject: NounPhrase,
        predicates: Vec<String>,
        ie_formulas: Vec<MathFormula>,
    },
    And(Box<Statement>, Box<Statement>),
    Or(Box<Statement>, Box<Statement>),
    Iff(Box<Statement>, Box<Statement>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Justification {
    ByOchevidno,
    ByDefinition,
    ByRefs(Vec<String>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum ProofStep {
    Assume(Vec<AssumeClause>),
    ConverseAssume(Vec<AssumeClause>),
    LetBind {
        bindings: Vec<MathFormula>,
        consequence: Option<Statement>,
    },
    Subgoal {
        goal: Statement,
        subproof: Vec<ProofStep>,
    },
    ObviousnessStep {
        target_gen: NounPhrase,
        for_obj: Option<MathExpr>,
    },
    Affirm {
        statement: Statement,
        justification: Justification,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum AssumeClause {
    TypedVars {
        vars: Vec<String>,
        np: NounPhrase,
    },
    Formula(MathFormula),
    Statement(Statement),
}
