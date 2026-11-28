//! Dynamic Russian mathematical lexicon (`DynamicEnv`) extending itself as
//! `Определение.` and notation conventions are parsed.

use std::collections::HashMap;

use crate::morph::{GenderMask, MorphAnalyzer, Pos};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NotionKind {
    /// Base universe carrier (`множество X` -> `(X : Type)`).
    CarrierSort,
    /// Bundled algebraic/topological structure (`метрическое пространство` -> `KolmogorovMetricSpace`).
    StructureBundle {
        lean_structure: String,
        carrier_proj: String,
        op_proj: String,
    },
    /// Subset or parameterized sort (`подмножество множества B` -> `Set B` or `A ⊆ B`).
    ParameterizedNotion {
        lean_ident: String,
    },
    /// Functional operation (`объединение`, `пересечение`, `разность`, `симметрическая разность`).
    OperationNotion {
        lean_ident: String,
    },
}

#[derive(Clone, Debug)]
pub struct NotionEntry {
    pub concept_key: String,
    pub head_lemma: String,
    pub adjectives: Vec<String>,
    pub kind: NotionKind,
}

#[derive(Clone, Debug)]
pub struct PreTypedGroup {
    pub vars: Vec<String>,
    pub sort_key: String,
}

#[derive(Clone)]
pub struct DynamicEnv {
    pub morph: MorphAnalyzer,
    pub notions: HashMap<String, NotionEntry>,
    pub defined_adjectives: HashMap<String, String>,
    pub axiom_aliases: HashMap<String, String>,
    pub pretyped_vars: HashMap<String, String>,
    pub coercions: Vec<(String, String)>,
}

impl Default for DynamicEnv {
    fn default() -> Self {
        Self::new()
    }
}

impl DynamicEnv {
    pub fn new() -> Self {
        let morph = MorphAnalyzer::new();
        let mut env = Self {
            morph,
            notions: HashMap::new(),
            defined_adjectives: HashMap::new(),
            axiom_aliases: HashMap::new(),
            pretyped_vars: HashMap::new(),
            coercions: Vec::new(),
        };
        env.notions.insert(
            "множество".to_string(),
            NotionEntry {
                concept_key: "множество".to_string(),
                head_lemma: "множество".to_string(),
                adjectives: vec![],
                kind: NotionKind::CarrierSort,
            },
        );
        env
    }

    /// Register a newly defined Russian mathematical notion, synthesizing all
    /// 12 noun cells and 24 adjective cells for any previously unseen words!
    pub fn register_notion(
        &mut self,
        adjectives: &[String],
        head_lemma: &str,
        gender: GenderMask,
        kind: NotionKind,
    ) -> String {
        for adj in adjectives {
            if self.morph.analyze(adj).iter().all(|r| r.pos != Pos::Adj) {
                self.morph.register_adj(adj, Pos::Adj);
            }
        }
        if self.morph.analyze(head_lemma).iter().all(|r| r.pos != Pos::Noun) {
            self.morph.register_noun(head_lemma, gender, false);
        }
        let key = if adjectives.is_empty() {
            head_lemma.to_string()
        } else {
            format!("{} {}", adjectives.join(" "), head_lemma)
        };
        self.notions.insert(
            key.clone(),
            NotionEntry {
                concept_key: key.clone(),
                head_lemma: head_lemma.to_string(),
                adjectives: adjectives.to_vec(),
                kind,
            },
        );
        key
    }

    pub fn register_adjective_property(&mut self, adj_lemma: &str, lean_ident: &str) {
        self.morph.register_adj(adj_lemma, Pos::Adj);
        self.defined_adjectives
            .insert(adj_lemma.to_string(), lean_ident.to_string());
    }
}
