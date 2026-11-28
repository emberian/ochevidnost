//! Parser for Controlled Mathematical Russian (`.och`), performing exact 36-cell
//! agreement unification (`Agr`), paucal/cardinal numeral government, dynamic
//! lexicon updates on definitions, and explicit participial-attachment ambiguity checks.

use crate::ast::*;
use crate::lexer::{parse_math_span_with_subset, tokenize, MathExpr, MathFormula, MathNode, RelOp, Token};
use crate::lexicon::{DynamicEnv, NotionKind};
use crate::morph::{preposition_cases, Agr, CaseMask, GenderMask, NumMask, Pos};

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    pub env: DynamicEnv,
}

impl Parser {
    pub fn new(src: &str) -> Result<Self, String> {
        let tokens = tokenize(src)?;
        Ok(Self {
            tokens,
            pos: 0,
            env: DynamicEnv::new(),
        })
    }

    pub fn parse_document(&mut self) -> Result<Document, String> {
        let mut items = Vec::new();
        while self.pos < self.tokens.len() {
            items.push(self.parse_top_item()?);
        }
        Ok(Document { items })
    }

    fn cur_line(&self) -> usize {
        self.tokens
            .get(self.pos)
            .map(Token::line)
            .or_else(|| self.tokens.last().map(Token::line))
            .unwrap_or(1)
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn peek_norm(&self) -> Option<&str> {
        match self.peek() {
            Some(Token::Word { norm, .. }) => Some(norm.as_str()),
            _ => None,
        }
    }

    fn peek_norm_at(&self, offset: usize) -> Option<&str> {
        match self.tokens.get(self.pos + offset) {
            Some(Token::Word { norm, .. }) => Some(norm.as_str()),
            _ => None,
        }
    }

    fn eat_word(&mut self, w: &str) -> bool {
        if self.peek_norm() == Some(w) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_word(&mut self, w: &str) -> Result<(), String> {
        if self.eat_word(w) {
            Ok(())
        } else {
            Err(format!(
                "line {}: expected word `{}`, found {:?}",
                self.cur_line(),
                w,
                self.peek()
            ))
        }
    }

    fn eat_dot(&mut self) -> bool {
        if matches!(self.peek(), Some(Token::Dot(_))) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_dot(&mut self) -> Result<(), String> {
        if self.eat_dot() {
            Ok(())
        } else {
            Err(format!(
                "line {}: expected `.`, found {:?}",
                self.cur_line(),
                self.peek()
            ))
        }
    }

    fn eat_comma(&mut self) -> bool {
        if matches!(self.peek(), Some(Token::Comma(_))) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn eat_colon(&mut self) -> bool {
        if matches!(self.peek(), Some(Token::Colon(_))) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn eat_semi(&mut self) -> bool {
        if matches!(self.peek(), Some(Token::Semicolon(_))) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn require_known_word(&self, word: &str, line: usize) -> Result<(), String> {
        if self.env.morph.analyze(word).is_empty() {
            return Err(format!("line {line}: unknown Russian word `{word}`"));
        }
        Ok(())
    }

    fn parse_optional_label(&mut self) -> Option<String> {
        if matches!(self.peek(), Some(Token::Dot(_))) {
            return None;
        }
        if let Some(Token::Word { surface, .. }) = self.peek().cloned() {
            if matches!(self.tokens.get(self.pos + 1), Some(Token::Dot(_))) {
                self.pos += 1;
                return Some(surface);
            }
        }
        None
    }

    fn parse_top_item(&mut self) -> Result<TopItem, String> {
        let line = self.cur_line();
        if self.eat_word("проза") || self.eat_word("замечание") {
            self.expect_dot()?;
            let mut words = Vec::new();
            while self.pos < self.tokens.len() {
                if self.peek_norm() == Some("конец")
                    && matches!(self.peek_norm_at(1), Some("прозы" | "замечания"))
                {
                    self.pos += 2;
                    self.eat_dot();
                    break;
                }
                if matches!(self.peek(), Some(Token::Qed(_))) {
                    self.pos += 1;
                    break;
                }
                match self.tokens[self.pos].clone() {
                    Token::Word { surface, .. } => words.push(surface),
                    Token::Math { raw, .. } => words.push(format!("${raw}$")),
                    Token::Dot(_) => words.push(".".to_string()),
                    Token::Question(_) => words.push("?".to_string()),
                    Token::Comma(_) => words.push(",".to_string()),
                    Token::Colon(_) => words.push(":".to_string()),
                    Token::Semicolon(_) => words.push(";".to_string()),
                    Token::Dash(_) => words.push("—".to_string()),
                    Token::LParen(_) => words.push("(".to_string()),
                    Token::RParen(_) => words.push(")".to_string()),
                    Token::QuoteOpen(_) => words.push("«".to_string()),
                    Token::QuoteClose(_) => words.push("»".to_string()),
                    Token::ItemNum(n, _) => words.push(format!("{n})")),
                    Token::Qed(_) => break,
                }
                self.pos += 1;
            }
            return Ok(TopItem::Prose {
                text: words.join(" "),
                line,
            });
        }

        if self.eat_word("определение") {
            let label = self.parse_optional_label();
            self.expect_dot()?;
            return self.parse_definition_body(label, line);
        }

        let prop_kind = match self.peek_norm() {
            Some("теорема") => Some(PropKind::Theorem),
            Some("лемма") => Some(PropKind::Lemma),
            Some("предложение" | "утверждение")
                if matches!(
                    self.tokens.get(self.pos + 1),
                    Some(Token::Dot(_)) | Some(Token::Word { .. })
                ) && !matches!(self.tokens.get(self.pos + 1), Some(Token::QuoteOpen(_))) =>
            {
                Some(PropKind::Proposition)
            }
            Some("следствие") => Some(PropKind::Corollary),
            Some("пример") => Some(PropKind::Example),
            Some("упражнение" | "задача" | "вопрос" | "проблема" | "гипотеза") => {
                Some(PropKind::Exercise)
            }
            _ => None,
        };
        if let Some(kind) = prop_kind {
            self.pos += 1;
            let label = self.parse_optional_label();
            self.expect_dot()?;
            return self.parse_proposition(kind, label, line);
        }

        if self.peek_norm() == Some("утверждение")
            && matches!(self.tokens.get(self.pos + 1), Some(Token::QuoteOpen(_)))
        {
            self.pos += 2;
            let mut desc = Vec::new();
            while self.pos < self.tokens.len()
                && !matches!(self.peek(), Some(Token::QuoteClose(_)))
            {
                match &self.tokens[self.pos] {
                    Token::Word { surface, line, .. } => {
                        self.require_known_word(surface, *line)?;
                        desc.push(surface.clone());
                    }
                    Token::Math { raw, .. } => desc.push(format!("${raw}$")),
                    _ => {}
                }
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(Token::QuoteClose(_))) {
                return Err(format!("line {line}: expected closing `»`"));
            }
            self.pos += 1;
            self.eat_word("символически");
            self.expect_word("записывается")?;
            self.eat_word("так");
            self.eat_colon();
            let Some(Token::Math { parsed, .. }) = self.peek().cloned() else {
                return Err(format!("line {line}: expected `$...$` after `записывается так:`"));
            };
            self.pos += 1;
            self.expect_dot()?;
            return Ok(TopItem::SymAlias {
                description: desc.join(" "),
                symbol: parsed,
                line,
            });
        }

        if self.peek_norm() == Some("мы")
            && self.peek_norm_at(1) == Some("будем")
            && self.peek_norm_at(2) == Some("обозначать")
        {
            self.pos += 3;
            let mut desc = Vec::new();
            while self.pos < self.tokens.len() && self.peek_norm() != Some("символом") {
                match &self.tokens[self.pos] {
                    Token::Word { surface, line, .. } => {
                        self.require_known_word(surface, *line)?;
                        desc.push(surface.clone());
                    }
                    _ => return Err(format!("line {line}: expected the referent before символом")),
                }
                self.pos += 1;
            }
            self.expect_word("символом")?;
            let Some(Token::Math { parsed, .. }) = self.peek().cloned() else {
                return Err(format!("line {line}: expected math symbol after `символом`"));
            };
            self.pos += 1;
            self.expect_dot()?;
            return Ok(TopItem::SymAlias {
                description: desc.join(" "),
                symbol: parsed,
                line,
            });
        }

        if self.peek_norm() == Some("в") && self.peek_norm_at(1) == Some("случаях") {
            while self.pos < self.tokens.len() && self.peek_norm() != Some("обозначать") {
                self.pos += 1;
            }
            self.expect_word("обозначать")?;
            let bundle_np = self.parse_np(CaseMask::ACC)?;
            self.expect_word("тем")?;
            self.expect_word("же")?;
            self.expect_word("символом")?;
            self.eat_comma();
            self.expect_word("что")?;
            self.expect_word("и")?;
            self.eat_word("сам");
            let carrier_np = self.parse_np(CaseMask::NOM_ACC)?;
            self.expect_dot()?;
            self.env
                .coercions
                .push((bundle_np.concept_key(), carrier_np.concept_key()));
            return Ok(TopItem::CoercionConvention {
                bundle_np,
                carrier_np,
                line,
            });
        }

        if self.looks_like_pretype_convention() {
            return self.parse_pretype_convention(line);
        }

        self.parse_definition_body(None, line)
    }

    fn looks_like_pretype_convention(&self) -> bool {
        let limit = (self.pos + 18).min(self.tokens.len());
        for idx in self.pos..limit {
            if matches!(self.tokens.get(idx), Some(Token::Dot(_))) {
                break;
            }
            if let (Some(Token::Word { norm: a, .. }), Some(Token::Word { norm: b, .. })) =
                (self.tokens.get(idx), self.tokens.get(idx + 1))
            {
                if a == "будем" && b == "обозначать" {
                    return true;
                }
            }
        }
        false
    }

    fn parse_pretype_convention(&mut self, line: usize) -> Result<TopItem, String> {
        let target_np = self.parse_np(CaseMask::ACC)?;
        if self.eat_comma() && self.eat_word("т.е.") {
            let appos = self.parse_np(CaseMask::ACC)?;
            if !appos.agr.cases.contains(CaseMask::ACC) {
                return Err(format!(
                    "line {line}: appositive NP `{}` must agree in Accusative",
                    appos.head_surface
                ));
            }
            self.eat_comma();
        }
        self.eat_word("мы");
        self.expect_word("будем")?;
        self.expect_word("обозначать")?;
        if self.eat_comma() {
            self.eat_word("как");
            self.eat_word("правило");
            self.eat_comma();
        }
        self.eat_word("прописными");
        self.eat_word("малыми");
        if self.eat_word("буквами") {
            let vars = self.parse_math_ident_list()?;
            self.expect_dot()?;
            let sort_key = target_np.concept_key();
            for v in &vars {
                self.env.pretyped_vars.insert(v.clone(), sort_key.clone());
            }
            Ok(TopItem::PreTypeConvention {
                target_np,
                vars,
                tuple_eq: None,
                line,
            })
        } else if self.eat_word("одной") {
            self.expect_word("буквой")?;
            self.eat_colon();
            let Some(Token::Math {
                parsed: MathNode::Formula(eq @ MathFormula::Rel(RelOp::Eq, MathExpr::Ident(_), _)),
                ..
            }) = self.peek().cloned()
            else {
                return Err(format!("line {line}: expected `$R = (X, ρ)$` after `одной буквой:`"));
            };
            let var_name = if let MathFormula::Rel(_, MathExpr::Ident(v), _) = &eq {
                v.clone()
            } else {
                unreachable!()
            };
            self.pos += 1;
            self.expect_dot()?;
            self.env
                .pretyped_vars
                .insert(var_name.clone(), target_np.concept_key());
            Ok(TopItem::PreTypeConvention {
                target_np,
                vars: vec![var_name],
                tuple_eq: Some(eq),
                line,
            })
        } else {
            Err(format!(
                "line {line}: expected `буквами` or `одной буквой` after `будем обозначать`"
            ))
        }
    }

    fn parse_definition_body(
        &mut self,
        label: Option<String>,
        line: usize,
    ) -> Result<TopItem, String> {
        // Case A: `Если <Stmt>, то [мы] называем <Var> <NP:instr> [и пишем <Formula>].`
        if self.eat_word("если") {
            let cond = self.parse_statement()?;
            self.eat_comma();
            self.expect_word("то")?;
            self.eat_word("мы");
            self.expect_word("называем")?;
            let target_var = self.parse_single_math_ident()?;
            let definiendum_instr = self.parse_np(CaseMask::INSTR)?;
            let sym_formula = if self.eat_word("и") {
                self.expect_word("пишем")?;
                let Some(Token::Math { raw, .. }) = self.peek() else {
                    return Err(format!("line {line}: expected relation after пишем"));
                };
                let MathNode::Formula(formula) = parse_math_span_with_subset(raw, RelOp::DeclaredSubset)? else {
                    return Err(format!("line {line}: expected binary notation after пишем"));
                };
                self.pos += 1;
                Some(formula)
            } else {
                None
            };
            self.expect_dot()?;
            if matches!(sym_formula, Some(MathFormula::Rel(RelOp::DeclaredSubset, _, _))) {
                // Math spans were tokenized before the Russian definition was parsed.
                // Reinterpret just the ambiguous glyph, and only after its declaration.
                for token in &mut self.tokens[self.pos..] {
                    if let Token::Math { raw, parsed, .. } = token {
                        if raw.contains('⊂') || raw.contains("\\subset") {
                            *parsed = parse_math_span_with_subset(raw, RelOp::DeclaredSubset)?;
                        }
                    }
                }
            }
            self.env.register_notion(
                &definiendum_instr.adjectives,
                &definiendum_instr.head_lemma,
                definiendum_instr.agr.genders,
                NotionKind::ParameterizedNotion {
                    lean_ident: definiendum_instr.concept_key(),
                },
            );
            return Ok(TopItem::NotionDef {
                label,
                condition: Some(cond),
                definiendum_instr,
                target_var: Some(target_var),
                definiens: None,
                sym_formula,
                line,
            });
        }

        // Case B: `Назовем <NP:instr> <NP:acc>.`
        if self.eat_word("назовем") || self.eat_word("назовём") {
            let definiendum_instr = self.parse_np(CaseMask::INSTR)?;
            let definiens_acc = self.parse_np(CaseMask::ACC)?;
            self.expect_dot()?;
            self.env.register_notion(
                &definiendum_instr.adjectives,
                &definiendum_instr.head_lemma,
                definiendum_instr.agr.genders,
                NotionKind::OperationNotion {
                    lean_ident: definiendum_instr.concept_key(),
                },
            );
            return Ok(TopItem::NotionDef {
                label,
                condition: None,
                definiendum_instr,
                target_var: None,
                definiens: Some(definiens_acc),
                sym_formula: None,
                line,
            });
        }

        // Parse initial NP (either `INSTR` in OVS `<Instr> называется <Nom>` OR `NOM` in SVO `<Nom> [, ...,] называется <Adj:instr | NP:instr>`)!
        let mut first_np = self.parse_np(CaseMask::INSTR.union(CaseMask::NOM))?;
        let mut restrictions = Vec::new();

        // Extract any `не содержащее ни одного элемента` participle already parsed onto `first_np`:
        for ptcp in &first_np.participles {
            if ptcp.negated && ptcp.ptcp_lemma == "содержащий" {
                for comp in &ptcp.complements {
                    if let PrepOrCaseArg::NegGenitive { np } = comp {
                        restrictions.push(ModifierPred::NotContainingAny(np.head_lemma.clone()));
                    }
                }
            }
        }

        // Optional post-comma adjectival restriction `, отличные от него самого и от $∅$,`
        if self.eat_comma() {
            if self.eat_word("отличные") || self.eat_word("отличное") || self.eat_word("отличный")
            {
                let mut exprs = Vec::new();
                while self.eat_word("от") {
                    if self.eat_word("него") {
                        self.eat_word("самого");
                        exprs.push(MathExpr::Ident("_self".to_string()));
                    } else {
                        exprs.push(self.parse_math_expr_token()?);
                    }
                    if !self.eat_word("и") {
                        break;
                    }
                }
                restrictions.push(ModifierPred::DistinctFrom(exprs));
                self.eat_comma();
            }
        }

        // Check SVO Nominative subject order (`Множество, не содержащее ни одного элемента, называется пустым.` / `Подмножества ..., отличные от ..., называются собственными.` / `Группа $G$ называется абелевой, если ...`):
        let is_nom_subject = first_np.agr.cases.contains(CaseMask::NOM)
            && (!first_np.agr.cases.contains(CaseMask::INSTR)
                || !first_np.participles.is_empty()
                || !restrictions.is_empty());

        if is_nom_subject && (self.eat_word("называется") || self.eat_word("называются")) {
            first_np.agr = first_np.agr.restrict_cases(CaseMask::NOM);
            // Distinguish standalone Instrumental Adjective (`пустым`, `собственными`, `абелевой`) vs full Instrumental NP (`метрическим пространством`)!
            let next_has_instr_noun = self.follows_with_instr_noun();
            if !next_has_instr_noun {
                let Some(Token::Word { surface, .. }) = self.peek().cloned() else {
                    return Err(format!("line {line}: expected adjective in Instrumental"));
                };
                self.pos += 1;
                let readings = self.env.morph.analyze(&surface);
                let adj_r = readings
                    .iter()
                    .find(|r| {
                        matches!(r.pos, Pos::Adj | Pos::Participle)
                            && r.agr.cases.contains(CaseMask::INSTR)
                    })
                    .ok_or_else(|| {
                        format!(
                            "line {line}: expected Instrumental adjective after `называется/называются`, found `{surface}`"
                        )
                    })?;
                let adj_lemma = adj_r.lemma.clone();
                let when_cond = if self.eat_comma() && self.eat_word("если") {
                    Some(self.parse_statement()?)
                } else if self.eat_word("если") {
                    Some(self.parse_statement()?)
                } else {
                    None
                };
                self.expect_dot()?;
                self.env
                    .register_adjective_property(&adj_lemma, &adj_lemma);
                return Ok(TopItem::AdjPropertyDef {
                    label,
                    subject_nom: first_np,
                    restrictions,
                    adj_instr_lemma: adj_lemma,
                    when_cond,
                    line,
                });
            } else {
                // SVO NotionDef: `<NP:nom> называется <NP:instr> [, если <Stmt>].`
                let definiendum_instr = self.parse_np(CaseMask::INSTR)?;
                let cond = if (self.eat_comma() && self.eat_word("если")) || self.eat_word("если")
                {
                    Some(self.parse_statement()?)
                } else {
                    None
                };
                self.expect_dot()?;
                self.env.register_notion(
                    &definiendum_instr.adjectives,
                    &definiendum_instr.head_lemma,
                    definiendum_instr.agr.genders,
                    NotionKind::OperationNotion {
                        lean_ident: definiendum_instr.concept_key(),
                    },
                );
                return Ok(TopItem::NotionDef {
                    label,
                    condition: cond,
                    definiendum_instr,
                    target_var: None,
                    definiens: Some(first_np),
                    sym_formula: None,
                    line,
                });
            }
        }

        // Otherwise OVS order: `first_np` MUST be Instrumental (`<NP:instr> называется <NP:nom>`)!
        if !first_np.agr.cases.contains(CaseMask::INSTR) {
            return Err(format!(
                "line {line}: definiendum `{}` before `называется` must be in Instrumental case (got {:?})",
                first_np.head_surface, first_np.agr.cases
            ));
        }
        let mut definiendum_instr = first_np;
        definiendum_instr.agr = definiendum_instr.agr.restrict_cases(CaseMask::INSTR);

        if !(self.eat_word("называется") || self.eat_word("называются")) {
            return Err(format!(
                "line {line}: expected `называется` after Instrumental definiendum `{}`",
                definiendum_instr.concept_key()
            ));
        }

        if self.peek_norm() == Some("пара") {
            return self.parse_bundle_def(label, definiendum_instr, line);
        }

        let definiens = self.parse_np(CaseMask::NOM)?;
        let cond = if (self.eat_comma() && self.eat_word("если")) || self.eat_word("если") {
            Some(self.parse_statement()?)
        } else {
            None
        };
        self.expect_dot()?;
        self.env.register_notion(
            &definiendum_instr.adjectives,
            &definiendum_instr.head_lemma,
            definiendum_instr.agr.genders,
            NotionKind::OperationNotion {
                lean_ident: definiendum_instr.concept_key(),
            },
        );
        Ok(TopItem::NotionDef {
            label,
            condition: cond,
            definiendum_instr,
            target_var: None,
            definiens: Some(definiens),
            sym_formula: None,
            line,
        })
    }

    fn follows_with_instr_noun(&self) -> bool {
        let mut idx = self.pos;
        while let Some(Token::Word { surface, .. }) = self.tokens.get(idx) {
            let rs = self.env.morph.analyze(surface);
            if rs
                .iter()
                .any(|r| r.pos == Pos::Noun && r.agr.cases.contains(CaseMask::INSTR))
            {
                return true;
            }
            if rs.iter().any(|r| {
                matches!(r.pos, Pos::Adj | Pos::Determiner | Pos::Numeral | Pos::Participle)
                    && r.agr.cases.contains(CaseMask::INSTR)
            }) {
                idx += 1;
                continue;
            }
            break;
        }
        false
    }

    fn parse_bundle_def(
        &mut self,
        label: Option<String>,
        definiendum_instr: NounPhrase,
        line: usize,
    ) -> Result<TopItem, String> {
        self.expect_word("пара")?;
        let Some(Token::Math {
            parsed: MathNode::Expr(MathExpr::Tuple(pair_items)),
            ..
        }) = self.peek().cloned()
        else {
            return Err(format!("line {line}: expected tuple `$(X, ρ)$` after `пара`"));
        };
        if pair_items.len() != 2 {
            return Err(format!("line {line}: expected 2-tuple after `пара`"));
        }
        let (MathExpr::Ident(v_carrier), MathExpr::Ident(v_op)) = (&pair_items[0], &pair_items[1])
        else {
            return Err(format!("line {line}: tuple components in `пара` must be identifiers"));
        };
        let pair_vars = (v_carrier.clone(), v_op.clone());
        self.pos += 1;

        self.eat_comma();
        let Some(Token::Word {
            surface: sost_surf, ..
        }) = self.peek().cloned()
        else {
            return Err(format!("line {line}: expected `состоящая`"));
        };
        let sost_readings = self.env.morph.analyze(&sost_surf);
        let para_agr = Agr::new(CaseMask::NOM, NumMask::SG, GenderMask::FEM);
        if Agr::unify_readings_with_head(&sost_readings, para_agr).is_none() {
            return Err(format!(
                "line {line}: participle `{sost_surf}` does not agree in (Nom, Sg, Fem) with `пара`"
            ));
        }
        self.pos += 1;
        self.expect_word("из")?;

        self.eat_word("некоторого");
        let Some(Token::Word {
            surface: c_surf, ..
        }) = self.peek().cloned()
        else {
            return Err(format!("line {line}: expected carrier sort noun in Genitive"));
        };
        let c_readings = self.env.morph.analyze(&c_surf);
        let c_head = c_readings
            .iter()
            .find(|r| r.pos == Pos::Noun && r.agr.cases.contains(CaseMask::GEN))
            .ok_or_else(|| format!("line {line}: `{c_surf}` must be a Genitive noun after `из`"))?
            .clone();
        self.pos += 1;
        let paren_alias = self.parse_optional_paren_word()?;
        let carrier_var = self.parse_single_math_ident()?;
        let mut element_lemma = None;
        let mut element_alias = None;
        if let Some(w) = self.peek_norm() {
            if w != "и" {
                let er = self.env.morph.analyze(w);
                if let Some(en) = er.iter().find(|r| {
                    r.pos == Pos::Noun
                        && r.agr.cases.contains(CaseMask::GEN)
                        && r.agr.nums.contains(NumMask::PL)
                }) {
                    element_lemma = Some(en.lemma.clone());
                    self.pos += 1;
                    element_alias = self.parse_optional_paren_word()?;
                }
            }
        }

        self.expect_word("и")?;
        let Some(Token::Word {
            surface: op_role_surf,
            ..
        }) = self.peek().cloned()
        else {
            return Err(format!("line {line}: expected operation noun in Genitive"));
        };
        let op_role_r = self
            .env
            .morph
            .analyze(&op_role_surf)
            .into_iter()
            .find(|r| r.pos == Pos::Noun && r.agr.cases.contains(CaseMask::GEN))
            .ok_or_else(|| format!("line {line}: `{op_role_surf}` must be in Genitive"))?;
        self.pos += 1;

        self.eat_comma();
        self.expect_word("т.е.")?;
        let mut op_adjs = Vec::new();
        let (op_head_lemma, op_head_agr) = loop {
            let Some(Token::Word { surface, .. }) = self.peek().cloned() else {
                return Err(format!("line {line}: expected adjective or noun after `т. е.`"));
            };
            let rs = self.env.morph.analyze(&surface);
            if let Some(nr) = rs
                .iter()
                .find(|r| r.pos == Pos::Noun && r.agr.cases.contains(CaseMask::GEN))
            {
                let h_lemma = nr.lemma.clone();
                let h_agr = Agr::new(
                    CaseMask::GEN,
                    nr.agr.nums.inter(NumMask::SG),
                    nr.agr.genders,
                );
                self.pos += 1;
                break (h_lemma, h_agr);
            }
            let ar = rs
                .iter()
                .find(|r| r.pos == Pos::Adj && r.agr.cases.contains(CaseMask::GEN))
                .ok_or_else(|| {
                    format!("line {line}: expected Genitive adjective/noun, got `{surface}`")
                })?;
            op_adjs.push(ar.lemma.clone());
            self.pos += 1;
            self.eat_comma();
        };

        for adj_l in &op_adjs {
            let synth = crate::morph::synthesize_adj_paradigm(adj_l);
            let ok = synth
                .iter()
                .any(|(_, a)| Agr::unify_modifier_with_head(*a, op_head_agr).is_some());
            if !ok {
                return Err(format!(
                    "line {line}: adjective `{adj_l}` fails agreement with `{op_head_lemma}`"
                ));
            }
        }

        let Some(Token::Math {
            parsed: MathNode::Expr(MathExpr::App(fn_name, fn_args)),
            ..
        }) = self.peek().cloned()
        else {
            return Err(format!("line {line}: expected function application `$ρ(x, y)$`"));
        };
        let mut arg_vars = Vec::new();
        for a in fn_args {
            if let MathExpr::Ident(v) = a {
                arg_vars.push(v);
            } else {
                return Err(format!("line {line}: function arguments in head must be variables"));
            }
        }
        self.pos += 1;
        self.eat_comma();

        let candidates = [
            (
                &c_head.lemma,
                Agr::new(CaseMask::GEN, NumMask::SG, c_head.agr.genders),
            ),
            (
                &op_role_r.lemma,
                Agr::new(CaseMask::GEN, NumMask::SG, op_role_r.agr.genders),
            ),
            (&op_head_lemma, op_head_agr),
        ];

        let mut domain_vars = Vec::new();
        let mut domain_carrier = carrier_var.clone();
        if let Some(Token::Word { surface: ptcp1, .. }) = self.peek().cloned() {
            let p1_rs: Vec<_> = self
                .env
                .morph
                .analyze(&ptcp1)
                .into_iter()
                .filter(|r| r.pos == Pos::Participle)
                .collect();
            if !p1_rs.is_empty() {
                let matching: Vec<_> = candidates
                    .iter()
                    .filter(|(_, c_agr)| Agr::unify_readings_with_head(&p1_rs, *c_agr).is_some())
                    .collect();
                if matching.is_empty() {
                    return Err(format!(
                        "line {line}: participle `{ptcp1}` agrees with no preceding noun"
                    ));
                }
                if matching.len() > 1 {
                    let names: Vec<_> = matching.iter().map(|(n, _)| n.as_str()).collect();
                    return Err(format!(
                        "line {line}: ambiguous participial attachment of `{ptcp1}` between {:?}",
                        names
                    ));
                }
                self.pos += 1;
                self.expect_word("для")?;
                self.eat_word("любых");
                self.eat_word("всех");
                domain_vars.push(self.parse_single_math_ident()?);
                while self.eat_comma() || self.eat_word("и") {
                    domain_vars.push(self.parse_single_math_ident()?);
                }
                self.expect_word("из")?;
                domain_carrier = self.parse_single_math_ident()?;
            }
        }

        let mut axioms = Vec::new();
        if self.eat_word("и") {
            let Some(Token::Word { surface: ptcp2, .. }) = self.peek().cloned() else {
                return Err(format!("line {line}: expected participle after `и`"));
            };
            let p2_rs: Vec<_> = self
                .env
                .morph
                .analyze(&ptcp2)
                .into_iter()
                .filter(|r| r.pos == Pos::Participle)
                .collect();
            if Agr::unify_readings_with_head(&p2_rs, op_head_agr).is_none() {
                return Err(format!(
                    "line {line}: participle `{ptcp2}` does not agree with `{op_head_lemma}`"
                ));
            }
            self.pos += 1;
            let dat_np = self.parse_np(CaseMask::DAT)?;
            if !dat_np.agr.cases.contains(CaseMask::DAT) {
                return Err(format!(
                    "line {line}: `подчиненной` governs Dative, got {:?}",
                    dat_np.agr
                ));
            }
            self.eat_colon();
            while let Some(Token::ItemNum(idx, _)) = self.peek().cloned() {
                self.pos += 1;
                let lhs = self.parse_math_formula_token()?;
                let formula = if self.eat_word("тогда") {
                    self.expect_word("и")?;
                    self.expect_word("только")?;
                    self.expect_word("тогда")?;
                    self.eat_comma();
                    self.expect_word("когда")?;
                    let rhs = self.parse_math_formula_token()?;
                    MathFormula::Iff(Box::new(lhs), Box::new(rhs))
                } else if self.eat_word("если") {
                    self.expect_word("и")?;
                    self.expect_word("только")?;
                    self.expect_word("если")?;
                    let rhs = self.parse_math_formula_token()?;
                    MathFormula::Iff(Box::new(lhs), Box::new(rhs))
                } else {
                    lhs
                };
                let russian_name = if matches!(self.peek(), Some(Token::LParen(_))) {
                    self.pos += 1;
                    let np = self.parse_np(CaseMask::NOM)?;
                    if !matches!(self.peek(), Some(Token::RParen(_))) {
                        return Err(format!(
                            "line {}: expected `)` after axiom name",
                            self.cur_line()
                        ));
                    }
                    self.pos += 1;
                    Some(np)
                } else {
                    None
                };
                axioms.push(AxiomClause {
                    index: idx,
                    formula,
                    russian_name,
                });
                if self.eat_comma() || self.eat_semi() {
                    continue;
                }
                if self.eat_dot() {
                    break;
                }
            }
        } else {
            self.expect_dot()?;
        }

        let lean_structure = if definiendum_instr.concept_key() == "метрический пространство"
        {
            "KolmogorovMetricSpace".to_string()
        } else {
            "DefinedBundle".to_string()
        };
        self.env.register_notion(
            &definiendum_instr.adjectives,
            &definiendum_instr.head_lemma,
            definiendum_instr.agr.genders,
            NotionKind::StructureBundle {
                lean_structure,
                carrier_proj: pair_vars.0.clone(),
                op_proj: pair_vars.1.clone(),
            },
        );

        Ok(TopItem::BundleDef {
            label,
            definiendum_instr,
            pair_vars,
            carrier: CarrierField {
                head_lemma: c_head.lemma,
                paren_alias,
                var_name: carrier_var,
                element_lemma,
                element_alias,
            },
            operation: OperationField {
                role_lemma: op_role_r.lemma,
                adjectives: op_adjs,
                kind_lemma: op_head_lemma,
                fn_name,
                arg_vars,
                domain_vars,
                domain_carrier,
            },
            axioms,
            line,
        })
    }

    fn parse_proposition(
        &mut self,
        kind: PropKind,
        label: Option<String>,
        line: usize,
    ) -> Result<TopItem, String> {
        let mut assumptions = Vec::new();
        while self.peek_norm() == Some("пусть") {
            assumptions.push(self.parse_assume_step(false)?);
        }

        let goal = if self.eat_word("положив") {
            let domain_for = if self.eat_word("для") {
                Some(self.parse_np(CaseMask::GEN)?)
            } else {
                None
            };
            let eq = self.parse_math_formula_token()?;
            self.eat_comma();
            self.eat_word("мы");
            self.expect_word("получим")?;
            let obvious = if self.eat_comma() && self.eat_word("очевидно") {
                self.eat_comma();
                true
            } else {
                false
            };
            let result_np = self.parse_np(CaseMask::ACC)?;
            self.expect_dot()?;
            let alias_instr = if self.peek_norm() == Some("его")
                && self.peek_norm_at(1) == Some("можно")
                && self.peek_norm_at(2) == Some("назвать")
            {
                self.pos += 3;
                let al = self.parse_np(CaseMask::INSTR)?;
                self.expect_dot()?;
                self.env.register_notion(
                    &al.adjectives,
                    &al.head_lemma,
                    al.agr.genders,
                    NotionKind::OperationNotion {
                        lean_ident: al.concept_key(),
                    },
                );
                Some(al)
            } else {
                None
            };
            GoalKind::ConstructBundle {
                domain_for,
                eq,
                result_np,
                obvious,
                alias_instr,
            }
        } else {
            let st = self.parse_statement()?;
            self.expect_dot()?;
            GoalKind::Statement(st)
        };

        let proof = if self.eat_word("доказательство") {
            self.expect_dot()?;
            Some(self.parse_proof_steps()?)
        } else if self.eat_word("действительно") {
            self.eat_comma();
            Some(self.parse_proof_steps()?)
        } else {
            None
        };

        Ok(TopItem::Proposition {
            kind,
            label,
            assumptions,
            goal,
            proof,
            line,
        })
    }

    fn parse_proof_steps(&mut self) -> Result<Vec<ProofStep>, String> {
        let mut steps = Vec::new();
        while self.pos < self.tokens.len() {
            if matches!(self.peek(), Some(Token::Qed(_))) {
                self.pos += 1;
                break;
            }
            if self.peek_norm() == Some("конец") && self.peek_norm_at(1) == Some("доказательства")
            {
                self.pos += 2;
                self.eat_dot();
                break;
            }
            if matches!(self.peek_norm(), Some("доказано" | "доказаны")) {
                self.pos += 1;
                self.eat_dot();
                break;
            }
            if self.eat_word("пусть") {
                self.pos -= 1;
                steps.push(self.parse_assume_step(false)?);
                continue;
            }
            if self.eat_word("обратно") {
                self.eat_comma();
                steps.push(self.parse_assume_step(true)?);
                continue;
            }
            if self.eat_word("положим") || self.eat_word("полагая") {
                let bindings = self.parse_math_formula_list()?;
                self.eat_comma();
                let consequence = if self.eat_word("получаем") || self.eat_word("имеем") {
                    Some(self.parse_statement()?)
                } else {
                    None
                };
                self.expect_dot()?;
                steps.push(ProofStep::LetBind {
                    bindings,
                    consequence,
                });
                continue;
            }
            if self.eat_word("покажем") || self.eat_word("проверим") || self.eat_word("докажем")
            {
                self.eat_comma();
                self.expect_word("что")?;
                let subgoal = self.parse_statement()?;
                self.expect_dot()?;
                let subproof = self.parse_proof_steps()?;
                steps.push(ProofStep::Subgoal {
                    goal: subgoal,
                    subproof,
                });
                continue;
            }
            if self.peek_norm() == Some("справедливость") {
                self.pos += 1;
                let target_gen = self.parse_np(CaseMask::GEN)?;
                let for_obj = if self.eat_word("для") {
                    Some(self.parse_math_expr_token()?)
                } else {
                    None
                };
                self.expect_word("очевидна")?;
                self.expect_dot()?;
                steps.push(ProofStep::ObviousnessStep {
                    target_gen,
                    for_obj,
                });
                continue;
            }
            if self.eat_word("очевидно") && self.eat_dot() {
                steps.push(ProofStep::Affirm {
                    statement: Statement::Math(MathFormula::Rel(
                        RelOp::Eq,
                        MathExpr::Number(0),
                        MathExpr::Number(0),
                    )),
                    justification: Justification::ByOchevidno,
                });
                continue;
            }

            self.strip_discourse_connective();

            let st = self.parse_statement()?;
            let just = self.parse_optional_justification()?;
            self.expect_dot()?;
            steps.push(ProofStep::Affirm {
                statement: st,
                justification: just,
            });
        }
        Ok(steps)
    }

    fn strip_discourse_connective(&mut self) {
        if self.eat_word("тогда") || self.eat_word("отсюда") {
            return;
        }
        if self.eat_word("но") {
            self.eat_word("тогда");
            return;
        }
        if self.eat_word("следовательно") || self.eat_word("значит") {
            self.eat_comma();
            return;
        }
        if self.eat_word("таким") && self.eat_word("образом") {
            self.eat_comma();
            return;
        }
        if self.eat_word("тем") && self.eat_word("самым") {
            return;
        }
        if self.eat_word("кроме") && self.eat_word("того") {
            self.eat_comma();
        }
    }

    fn parse_assume_step(&mut self, is_converse: bool) -> Result<ProofStep, String> {
        self.expect_word("пусть")?;
        let mut clauses = Vec::new();
        loop {
            if let Some(Token::Math { parsed, .. }) = self.peek().cloned() {
                match parsed {
                    MathNode::Formula(f) => {
                        self.pos += 1;
                        clauses.push(AssumeClause::Formula(f));
                    }
                    MathNode::FormulaList(fs) => {
                        self.pos += 1;
                        for f in fs {
                            clauses.push(AssumeClause::Formula(f));
                        }
                    }
                    MathNode::Expr(MathExpr::Ident(v)) => {
                        self.pos += 1;
                        let mut vars = vec![v];
                        while self.eat_word("и") || self.eat_comma() {
                            if let Ok(vn) = self.parse_single_math_ident() {
                                vars.push(vn);
                            } else {
                                break;
                            }
                        }
                        if matches!(self.peek(), Some(Token::Dash(_))) {
                            self.pos += 1;
                        }
                        let np = self.parse_np(CaseMask::NOM)?;
                        clauses.push(AssumeClause::TypedVars { vars, np });
                    }
                    MathNode::ExprList(es) => {
                        self.pos += 1;
                        let mut vars = Vec::new();
                        for e in es {
                            if let MathExpr::Ident(v) = e {
                                vars.push(v);
                            }
                        }
                        if matches!(self.peek(), Some(Token::Dash(_))) {
                            self.pos += 1;
                        }
                        let np = self.parse_np(CaseMask::NOM)?;
                        clauses.push(AssumeClause::TypedVars { vars, np });
                    }
                    _ => {
                        return Err(format!(
                            "line {}: unsupported math node after `Пусть`",
                            self.cur_line()
                        ));
                    }
                }
            } else {
                let st = self.parse_statement()?;
                clauses.push(AssumeClause::Statement(st));
            }
            if self.eat_semi() || self.eat_comma() || self.eat_word("и") {
                if self.peek_norm() == Some("тогда") {
                    break;
                }
                continue;
            }
            break;
        }
        self.eat_dot();
        if is_converse {
            Ok(ProofStep::ConverseAssume(clauses))
        } else {
            Ok(ProofStep::Assume(clauses))
        }
    }

    pub fn parse_statement(&mut self) -> Result<Statement, String> {
        let lhs = self.parse_primary_statement()?;
        if self.eat_word("и") {
            let rhs = self.parse_statement()?;
            return Ok(Statement::And(Box::new(lhs), Box::new(rhs)));
        }
        if self.eat_word("или") {
            let rhs = self.parse_statement()?;
            return Ok(Statement::Or(Box::new(lhs), Box::new(rhs)));
        }
        if self.eat_word("тогда")
            && self.eat_word("и")
            && self.eat_word("только")
            && self.eat_word("тогда")
        {
            self.eat_comma();
            self.expect_word("когда")?;
            let rhs = self.parse_statement()?;
            return Ok(Statement::Iff(Box::new(lhs), Box::new(rhs)));
        }
        Ok(lhs)
    }

    fn parse_primary_statement(&mut self) -> Result<Statement, String> {
        let line = self.cur_line();
        if let Some(Token::Math { parsed, .. }) = self.peek().cloned() {
            match parsed {
                MathNode::Formula(f) => {
                    self.pos += 1;
                    return Ok(Statement::Math(f));
                }
                MathNode::FormulaList(fs) => {
                    self.pos += 1;
                    return Ok(Statement::MathList(fs));
                }
                _ => {}
            }
        }

        if self.peek_norm() == Some("в")
            && matches!(self.tokens.get(self.pos + 1), Some(Token::Math { .. }))
        {
            self.pos += 1;
            let locus = self.parse_math_expr_token()?;
            self.expect_word("выполнена")?;
            self.eat_word("и");
            let property_np = self.parse_np(CaseMask::NOM)?;
            return Ok(Statement::HoldsIn { locus, property_np });
        }

        let mut subject = self.parse_np(CaseMask::NOM)?;

        let mut extracted_with_op = None;
        if let Some(idx) = subject
            .pp_complements
            .iter()
            .position(|pp| pp.prep == "с" || pp.prep == "со")
        {
            if matches!(self.peek_norm(), Some("образует" | "образуют" | "также")) {
                let pp = subject.pp_complements.remove(idx);
                if let Some(MathNode::Formula(eq)) = pp.np.sym.clone() {
                    let mut clean_np = *pp.np;
                    clean_np.sym = None;
                    extracted_with_op = Some((clean_np, eq));
                }
            }
        }
        self.eat_word("также");
        if self.eat_word("образует") || self.eat_word("образуют") {
            let target_np = self.parse_np(CaseMask::ACC)?;
            return Ok(Statement::FormsStructure {
                carrier_np: subject,
                with_op: extracted_with_op,
                target_np,
            });
        }

        if let Some(Token::Word { surface, .. }) = self.peek().cloned() {
            let rs = self.env.morph.analyze(&surface);
            if let Some(sa) = rs.iter().find(|r| r.pos == Pos::ShortAdj) {
                let mut preds = vec![sa.lemma.clone()];
                self.pos += 1;
                while self.eat_word("и") {
                    if let Some(Token::Word { surface: s2, .. }) = self.peek().cloned() {
                        if let Some(sa2) = self
                            .env
                            .morph
                            .analyze(&s2)
                            .iter()
                            .find(|r| r.pos == Pos::ShortAdj)
                        {
                            preds.push(sa2.lemma.clone());
                            self.pos += 1;
                            continue;
                        }
                    }
                    break;
                }
                let mut ie_formulas = Vec::new();
                if self.eat_comma() && self.eat_word("т.е.") {
                    ie_formulas = self.parse_math_formula_list()?;
                }
                return Ok(Statement::ShortPred {
                    subject,
                    predicates: preds,
                    ie_formulas,
                });
            }
        }

        let negated = self.eat_word("не");
        let Some(Token::Word {
            surface: v_surf, ..
        }) = self.peek().cloned()
        else {
            return Err(format!(
                "line {line}: expected predicate verb after subject `{}`",
                subject.head_surface
            ));
        };
        let v_rs = self.env.morph.analyze(&v_surf);
        let vr = v_rs
            .iter()
            .find(|r| r.pos == Pos::Verb)
            .ok_or_else(|| format!("line {line}: expected verb, found `{v_surf}`"))?;
        let verb_lemma = vr.lemma.clone();
        self.pos += 1;
        self.eat_word("и");

        let mut direct_obj = None;
        let mut dative_obj = None;
        let mut prep_args = Vec::new();

        match verb_lemma.as_str() {
            "принадлежать" => {
                dative_obj = Some(self.parse_np(CaseMask::DAT)?);
            }
            "содержать" => {
                direct_obj = Some(self.parse_np(CaseMask::ACC)?);
                if self.peek_norm() == Some("в") && self.peek_norm_at(1) == Some("качестве")
                {
                    self.pos += 2;
                    let role_np = self.parse_np(CaseMask::GEN)?;
                    prep_args.push(PrepPhrase {
                        prep: "в качестве".to_string(),
                        required_cases: CaseMask::GEN,
                        np: Box::new(role_np),
                    });
                }
            }
            "являться" => {
                direct_obj = Some(self.parse_np(CaseMask::INSTR)?);
            }
            "входить" | "содержаться" => {
                if let Some(pp) = self.try_parse_pp()? {
                    prep_args.push(pp);
                }
            }
            _ => {
                if let Some(pp) = self.try_parse_pp()? {
                    prep_args.push(pp);
                } else if !matches!(self.peek(), Some(Token::Dot(_) | Token::Comma(_))) {
                    if let Ok(obj) = self.parse_np(CaseMask::ACC.union(CaseMask::DAT).union(CaseMask::INSTR)) {
                        if obj.agr.cases.contains(CaseMask::ACC) {
                            direct_obj = Some(obj);
                        } else if obj.agr.cases.contains(CaseMask::DAT) {
                            dative_obj = Some(obj);
                        } else {
                            direct_obj = Some(obj);
                        }
                    }
                }
            }
        }

        Ok(Statement::VerbPred {
            subject,
            negated,
            verb_lemma,
            direct_obj,
            dative_obj,
            prep_args,
        })
    }

    fn parse_optional_justification(&mut self) -> Result<Justification, String> {
        if matches!(self.peek(), Some(Token::LParen(_))) {
            let save = self.pos;
            self.pos += 1;
            if self.eat_word("очевидно") && matches!(self.peek(), Some(Token::RParen(_))) {
                self.pos += 1;
                return Ok(Justification::ByOchevidno);
            }
            if self.eat_word("по")
                && self.eat_word("определению")
                && matches!(self.peek(), Some(Token::RParen(_)))
            {
                self.pos += 1;
                return Ok(Justification::ByDefinition);
            }
            if self.eat_word("по") || self.eat_word("из") || (self.eat_word("в") && self.eat_word("силу"))
            {
                let mut refs = Vec::new();
                while let Some(Token::Word { surface, .. }) = self.peek().cloned() {
                    refs.push(surface);
                    self.pos += 1;
                    if !self.eat_comma() {
                        break;
                    }
                }
                if matches!(self.peek(), Some(Token::RParen(_))) {
                    self.pos += 1;
                    return Ok(Justification::ByRefs(refs));
                }
            }
            self.pos = save;
        }
        if self.peek_norm() == Some("в") && self.peek_norm_at(1) == Some("силу") {
            self.pos += 2;
            let ref_np = self.parse_np(CaseMask::GEN)?;
            return Ok(Justification::ByRefs(vec![ref_np.concept_key()]));
        }
        Ok(Justification::ByOchevidno)
    }

    /// Third-person possessives also have pronominal readings. A following
    /// nominal distinguishes the determiner here.
    fn take_possessive(&mut self, cases: CaseMask) -> Option<String> {
        let word = self.peek_norm()?;
        if self.env.morph.analyze(word).iter().any(|r| r.pos == Pos::Possessive)
            && self.next_token_continues_prenominal(cases)
        {
            let poss = word.to_string();
            self.pos += 1;
            Some(poss)
        } else {
            None
        }
    }

    /// Parse a Russian Noun Phrase constrained to `allowed_cases`, unifying
    /// determiner, numeral (including paucal 2/3/4 + `GEN SG` and `5+` + `GEN PL`),
    /// left adjectives, head noun, adnominal Genitive complements, governed
    /// prepositional complements, and trailing participial clauses (with `FM2` check).
    pub fn parse_np(&mut self, allowed_cases: CaseMask) -> Result<NounPhrase, String> {
        let line = self.cur_line();

        if let Some(Token::Math { parsed, .. }) = self.peek().cloned() {
            self.pos += 1;
            return Ok(NounPhrase {
                determiner: None,
                numeral: None,
                adjectives: vec![],
                head_lemma: "_math".to_string(),
                head_surface: "_math".to_string(),
                agr: Agr::new(allowed_cases, NumMask::SG, GenderMask::NEUT),
                paren_alias: None,
                sym: Some(parsed),
                gen_complements: vec![],
                pp_complements: vec![],
                participles: vec![],
                line,
            });
        }

        let mut det = self.take_possessive(allowed_cases);
        let mut numeral = None;
        let mut adjectives = Vec::new();
        let mut mod_readings_stack: Vec<(String, Vec<crate::morph::MorphReading>)> = Vec::new();

        loop {
            let Some(Token::Word { surface, norm, .. }) = self.peek().cloned() else {
                return Err(format!(
                    "line {line}: expected Russian noun phrase, found {:?}",
                    self.peek()
                ));
            };
            let rs = self.env.morph.analyze(&surface);
            let in_cardinal_nom_acc = numeral.is_some() && !allowed_cases.inter(CaseMask::NOM_ACC).is_empty();
            let eff_allowed = if in_cardinal_nom_acc {
                allowed_cases.union(CaseMask::GEN)
            } else {
                allowed_cases
            };
            let has_noun = rs
                .iter()
                .any(|r| matches!(r.pos, Pos::Noun | Pos::Pronoun) && !r.agr.cases.inter(eff_allowed).is_empty());
            let has_mod = rs.iter().any(|r| {
                matches!(r.pos, Pos::Adj | Pos::Determiner | Pos::Numeral | Pos::Participle)
                    && !r.agr.cases.inter(eff_allowed).is_empty()
            });

            if has_mod && (!has_noun || self.next_token_continues_prenominal(eff_allowed)) {
                self.pos += 1;
                if rs.iter().any(|r| r.pos == Pos::Determiner) && det.is_none() && adjectives.is_empty() {
                    let d_lemma = rs.iter().find(|r| r.pos == Pos::Determiner).unwrap().lemma.clone();
                    det = Some(d_lemma);
                } else if rs.iter().any(|r| r.pos == Pos::Numeral) && numeral.is_none() {
                    let n_lemma = rs.iter().find(|r| r.pos == Pos::Numeral).unwrap().lemma.clone();
                    numeral = Some(n_lemma);
                } else {
                    let a_lemma = rs
                        .iter()
                        .find(|r| matches!(r.pos, Pos::Adj | Pos::Participle | Pos::Determiner))
                        .map(|r| r.lemma.clone())
                        .unwrap_or(norm);
                    adjectives.push(a_lemma);
                }
                mod_readings_stack.push((surface, rs));
                self.eat_comma();
                continue;
            }
            break;
        }

        let Some(Token::Word {
            surface: head_surface,
            ..
        }) = self.peek().cloned()
        else {
            return Err(format!("line {line}: expected head noun in NP"));
        };
        let head_rs = self.env.morph.analyze(&head_surface);

        let paucal_nom_acc = matches!(numeral.as_deref(), Some("два" | "три" | "четыре"))
            && !allowed_cases.inter(CaseMask::NOM_ACC).is_empty()
            && mod_readings_stack.iter().any(|(_, rs)| {
                rs.iter()
                    .any(|r| r.pos == Pos::Numeral && !r.agr.cases.inter(CaseMask::NOM_ACC).is_empty())
            });

        let plural_card_nom_acc = matches!(
            numeral.as_deref(),
            Some("пять" | "шесть" | "семь" | "восемь" | "девять" | "десять")
        ) && !allowed_cases.inter(CaseMask::NOM_ACC).is_empty()
            && mod_readings_stack.iter().any(|(_, rs)| {
                rs.iter()
                    .any(|r| r.pos == Pos::Numeral && !r.agr.cases.inter(CaseMask::NOM_ACC).is_empty())
            });

        let mut head_lemma = String::new();
        let mut unified_agr: Option<Agr> = None;

        for hr in &head_rs {
            if !matches!(hr.pos, Pos::Noun | Pos::Pronoun) {
                continue;
            }
            let gen_sg_cell = hr.agr.restrict_cases(CaseMask::GEN).nums.contains(NumMask::SG);
            let gen_pl_cell = hr.agr.restrict_cases(CaseMask::GEN).nums.contains(NumMask::PL);

            let mut cur_agr = if paucal_nom_acc {
                if !gen_sg_cell {
                    continue;
                }
                Agr::new(allowed_cases.inter(CaseMask::NOM_ACC), NumMask::PL, hr.agr.genders)
            } else if plural_card_nom_acc {
                if !gen_pl_cell {
                    continue;
                }
                Agr::new(allowed_cases.inter(CaseMask::NOM_ACC), NumMask::PL, hr.agr.genders)
            } else {
                let restricted = hr.agr.restrict_cases(allowed_cases);
                if restricted.cells == 0 {
                    continue;
                }
                restricted
            };

            let mut ok = true;
            for (_, mrs) in &mod_readings_stack {
                // Under paucal/cardinal NOM_ACC, intervening adjectives (`два различных элемента`, `две различные точки`)
                // may take `GEN PL` OR `NOM_ACC PL`, while numerals/determiners unify directly with `cur_agr`!
                let is_adj_under_card = (paucal_nom_acc || plural_card_nom_acc)
                    && mrs.iter().all(|r| r.pos != Pos::Numeral);
                if is_adj_under_card {
                    let gen_pl_target = Agr::new(CaseMask::GEN, NumMask::PL, hr.agr.genders);
                    if Agr::unify_readings_with_head(mrs, cur_agr).is_none()
                        && Agr::unify_readings_with_head(mrs, gen_pl_target).is_none()
                    {
                        ok = false;
                        break;
                    }
                } else if let Some(u) = Agr::unify_readings_with_head(mrs, cur_agr) {
                    cur_agr = u;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                head_lemma = hr.lemma.clone();
                unified_agr = Some(match unified_agr {
                    None => cur_agr,
                    Some(prev) => prev.union(cur_agr),
                });
            }
        }

        let Some(agr) = unified_agr else {
            return Err(format!(
                "line {line}: morphological agreement failure on head noun `{head_surface}` (expected cases {:?})",
                allowed_cases
            ));
        };
        self.pos += 1;

        let paren_alias = self.parse_optional_paren_word()?;

        let sym = if let Some(Token::Math { parsed, .. }) = self.peek().cloned() {
            let take_math = match &parsed {
                MathNode::Expr(_) | MathNode::ExprList(_) => true,
                MathNode::Formula(MathFormula::Rel(RelOp::Eq, _, _)) => true,
                _ => false,
            };
            if take_math {
                self.pos += 1;
                Some(parsed)
            } else {
                None
            }
        } else {
            None
        };

        let mut gen_complements = Vec::new();
        while self.next_starts_adnominal_genitive() {
            let mut g_np = self.parse_np_no_participle(CaseMask::GEN)?;
            // Support coordinated math identifiers on Genitive plural head (`множеств $A$ и $B$`):
            if g_np.sym.is_some() && self.eat_word("и") {
                if let Ok(second_e) = self.parse_math_expr_token() {
                    if let Some(MathNode::Expr(first_e)) = g_np.sym.take() {
                        g_np.sym = Some(MathNode::ExprList(vec![first_e, second_e]));
                    }
                } else {
                    self.pos -= 1;
                }
            }
            gen_complements.push(g_np);
        }

        let mut pp_complements = Vec::new();
        while matches!(self.peek_norm(), Some("с" | "со" | "из" | "между" | "над")) {
            if let Some(pp) = self.try_parse_pp()? {
                pp_complements.push(pp);
            } else {
                break;
            }
        }

        let mut participles = Vec::new();
        if matches!(self.peek(), Some(Token::Comma(_))) && self.comma_starts_participle() {
            let save_comma = self.pos;
            self.pos += 1; // `,`
            let negated = self.eat_word("не");
            if let Some(Token::Word {
                surface: ptcp_surf, ..
            }) = self.peek().cloned()
            {
                let ptcp_rs: Vec<_> = self
                    .env
                    .morph
                    .analyze(&ptcp_surf)
                    .into_iter()
                    .filter(|r| r.pos == Pos::Participle)
                    .collect();

                let mut candidates: Vec<(String, Agr)> = vec![(head_lemma.clone(), agr)];
                for gc in &gen_complements {
                    candidates.push((gc.head_lemma.clone(), gc.agr));
                }
                let matches: Vec<_> = candidates
                    .iter()
                    .filter_map(|(name, c_agr)| {
                        Agr::unify_readings_with_head(&ptcp_rs, *c_agr).map(|u| (name.clone(), u))
                    })
                    .collect();

                if matches.len() > 1 {
                    let names: Vec<_> = matches.iter().map(|(n, _)| n.as_str()).collect();
                    return Err(format!(
                        "line {}: ambiguous participial attachment (FM2): `{ptcp_surf}` agrees in case, number, and gender with multiple NP heads {:?}",
                        self.cur_line(),
                        names
                    ));
                }
                if let Some((attached_name, p_agr)) = matches.into_iter().next() {
                    if attached_name == head_lemma {
                        let p_lemma = ptcp_rs[0].lemma.clone();
                        self.pos += 1;
                        let complements = self.parse_participle_complements(negated)?;
                        participles.push(ParticipleClause {
                            negated,
                            ptcp_lemma: p_lemma,
                            agr: p_agr,
                            complements,
                        });
                    } else {
                        // Attached uniquely to an inner Genitive complement (`множество элементов, принадлежащих ...`)!
                        if let Some(inner_gc) = gen_complements
                            .iter_mut()
                            .find(|g| g.head_lemma == attached_name)
                        {
                            let p_lemma = ptcp_rs[0].lemma.clone();
                            self.pos += 1;
                            let complements = self.parse_participle_complements(negated)?;
                            inner_gc.participles.push(ParticipleClause {
                                negated,
                                ptcp_lemma: p_lemma,
                                agr: p_agr,
                                complements,
                            });
                        } else {
                            self.pos = save_comma;
                        }
                    }
                } else {
                    self.pos = save_comma;
                }
            } else {
                self.pos = save_comma;
            }
        }

        // Also check if `iz` PP (`состоящее из всех элементов, принадлежащих ...`) inside a participle has a trailing inner participle:
        while matches!(self.peek(), Some(Token::Comma(_))) && self.comma_starts_participle() {
            if let Some(outer_p) = participles.last_mut() {
                if let Some(PrepOrCaseArg::Prep { np: inner_np, .. }) = outer_p.complements.last_mut() {
                    let save_c = self.pos;
                    self.pos += 1;
                    let neg2 = self.eat_word("не");
                    if let Some(Token::Word { surface: ps2, .. }) = self.peek().cloned() {
                        let prs2: Vec<_> = self
                            .env
                            .morph
                            .analyze(&ps2)
                            .into_iter()
                            .filter(|r| r.pos == Pos::Participle)
                            .collect();
                        if let Some(u2) = Agr::unify_readings_with_head(&prs2, inner_np.agr) {
                            let plem2 = prs2[0].lemma.clone();
                            self.pos += 1;
                            let comps2 = self.parse_participle_complements(neg2)?;
                            inner_np.participles.push(ParticipleClause {
                                negated: neg2,
                                ptcp_lemma: plem2,
                                agr: u2,
                                complements: comps2,
                            });
                            continue;
                        }
                    }
                    self.pos = save_c;
                }
            }
            break;
        }

        Ok(NounPhrase {
            determiner: det,
            numeral,
            adjectives,
            head_lemma,
            head_surface,
            agr,
            paren_alias,
            sym,
            gen_complements,
            pp_complements,
            participles,
            line,
        })
    }

    fn parse_participle_complements(&mut self, negated: bool) -> Result<Vec<PrepOrCaseArg>, String> {
        let mut complements = Vec::new();
        while self.pos < self.tokens.len()
            && !matches!(
                self.peek(),
                Some(Token::Dot(_) | Token::Comma(_) | Token::Semicolon(_))
            )
        {
            // 1. Negated genitive (`[ни] [одного/одной] элемента`):
            if negated && self.eat_word("ни") {
                self.eat_word("одного");
                self.eat_word("одной");
                let g_np = self.parse_np_no_participle(CaseMask::GEN)?;
                complements.push(PrepOrCaseArg::NegGenitive { np: g_np });
                continue;
            }
            // 2. Dative partitive existential (`хотя бы одному из множеств $A$ и $B$` / `$A_\alpha$`):
            if self.peek_norm() == Some("хотя")
                && self.peek_norm_at(1) == Some("бы")
                && self.peek_norm_at(2) == Some("одному")
                && self.peek_norm_at(3) == Some("из")
            {
                self.pos += 4;
                let _ = self.parse_np_no_participle(CaseMask::GEN)?; // eats `множеств [$A$]`
                // Extract math expressions from the genitive noun's sym + optional `и $B$`:
                let sets = self.collect_recent_and_following_math_exprs()?;
                complements.push(PrepOrCaseArg::AtLeastOneOf { sets });
                continue;
            }
            // 3. Universal family quantifier (`каждому из множеств $A_\alpha$`):
            if self.peek_norm() == Some("каждому") && self.peek_norm_at(1) == Some("из") {
                self.pos += 2;
                let fam_np = self.parse_np_no_participle(CaseMask::GEN)?;
                if let Some(MathNode::Expr(fam)) = fam_np.sym {
                    complements.push(PrepOrCaseArg::EachOf { family: fam });
                }
                continue;
            }
            // 4. Conjunctive `как [множеству] $A$, так и [множеству] $B$`:
            if self.eat_word("как") {
                let first = self.parse_dative_or_math_set()?;
                self.eat_comma();
                self.expect_word("так")?;
                self.expect_word("и")?;
                let second = self.parse_dative_or_math_set()?;
                complements.push(PrepOrCaseArg::BothOf { first, second });
                continue;
            }
            if let Some(pp) = self.try_parse_pp()? {
                complements.push(PrepOrCaseArg::Prep {
                    prep: pp.prep,
                    np: *pp.np,
                });
            } else if let Some(Token::Math { parsed, .. }) = self.peek().cloned() {
                self.pos += 1;
                complements.push(PrepOrCaseArg::Math(parsed));
            } else if let Ok(arg_np) = self.parse_np_no_participle(
                if negated {
                    CaseMask::GEN.union(CaseMask::DAT).union(CaseMask::INSTR).union(CaseMask::ACC)
                } else {
                    CaseMask::DAT.union(CaseMask::INSTR).union(CaseMask::ACC)
                },
            ) {
                complements.push(PrepOrCaseArg::BareCase { np: arg_np });
            } else {
                break;
            }
        }
        Ok(complements)
    }

    fn collect_recent_and_following_math_exprs(&mut self) -> Result<Vec<MathExpr>, String> {
        let mut sets = Vec::new();
        if let Some(Token::Math {
            parsed: MathNode::Expr(e1),
            ..
        }) = self.tokens.get(self.pos.saturating_sub(1)).cloned()
        {
            sets.push(e1);
        } else if let Some(Token::Math {
            parsed: MathNode::ExprList(es),
            ..
        }) = self.tokens.get(self.pos.saturating_sub(1)).cloned()
        {
            sets.extend(es);
        }
        while self.eat_word("и") || self.eat_word("или") {
            sets.push(self.parse_math_expr_token()?);
        }
        Ok(sets)
    }

    fn parse_dative_or_math_set(&mut self) -> Result<MathExpr, String> {
        if let Some(Token::Math {
            parsed: MathNode::Expr(e),
            ..
        }) = self.peek().cloned()
        {
            self.pos += 1;
            return Ok(e);
        }
        let np = self.parse_np_no_participle(CaseMask::DAT)?;
        if let Some(MathNode::Expr(e)) = np.sym {
            Ok(e)
        } else {
            Err(format!(
                "line {}: expected set symbol in `как ... так и ...`",
                self.cur_line()
            ))
        }
    }

    fn parse_np_no_participle(&mut self, allowed_cases: CaseMask) -> Result<NounPhrase, String> {
        let line = self.cur_line();
        if let Some(Token::Math { parsed, .. }) = self.peek().cloned() {
            self.pos += 1;
            return Ok(NounPhrase {
                determiner: None,
                numeral: None,
                adjectives: vec![],
                head_lemma: "_math".to_string(),
                head_surface: "_math".to_string(),
                agr: Agr::new(allowed_cases, NumMask::SG, GenderMask::NEUT),
                paren_alias: None,
                sym: Some(parsed),
                gen_complements: vec![],
                pp_complements: vec![],
                participles: vec![],
                line,
            });
        }
        let mut det = self.take_possessive(allowed_cases);
        let mut adjectives = Vec::new();
        let mut mod_rs = Vec::new();
        while let Some(Token::Word { surface, norm, .. }) = self.peek().cloned() {
            let rs = self.env.morph.analyze(&surface);
            let has_noun = rs
                .iter()
                .any(|r| matches!(r.pos, Pos::Noun | Pos::Pronoun) && !r.agr.cases.inter(allowed_cases).is_empty());
            let has_mod = rs.iter().any(|r| {
                matches!(r.pos, Pos::Adj | Pos::Determiner | Pos::Numeral)
                    && !r.agr.cases.inter(allowed_cases).is_empty()
            });
            if has_mod && !has_noun {
                self.pos += 1;
                if rs.iter().any(|r| r.pos == Pos::Determiner) && det.is_none() {
                    det = Some(norm);
                } else {
                    let l = rs
                        .iter()
                        .find(|r| matches!(r.pos, Pos::Adj | Pos::Determiner | Pos::Numeral))
                        .unwrap()
                        .lemma
                        .clone();
                    adjectives.push(l);
                }
                mod_rs.push(rs);
            } else {
                break;
            }
        }
        let Some(Token::Word {
            surface: head_surface,
            ..
        }) = self.peek().cloned()
        else {
            return Err(format!("line {line}: expected noun"));
        };
        let hrs = self.env.morph.analyze(&head_surface);
        let mut head_lemma = String::new();
        let mut unified: Option<Agr> = None;
        for hr in &hrs {
            if !matches!(hr.pos, Pos::Noun | Pos::Pronoun) {
                continue;
            }
            let mut cur = hr.agr.restrict_cases(allowed_cases);
            if cur.cells == 0 {
                continue;
            }
            let mut ok = true;
            for mrs in &mod_rs {
                if let Some(u) = Agr::unify_readings_with_head(mrs, cur) {
                    cur = u;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                head_lemma = hr.lemma.clone();
                unified = Some(match unified {
                    None => cur,
                    Some(prev) => prev.union(cur),
                });
            }
        }
        let Some(agr) = unified else {
            return Err(format!(
                "line {line}: noun `{head_surface}` fails case {:?}",
                allowed_cases
            ));
        };
        self.pos += 1;
        let sym = if let Some(Token::Math { parsed, .. }) = self.peek().cloned() {
            self.pos += 1;
            Some(parsed)
        } else {
            None
        };
        Ok(NounPhrase {
            determiner: det,
            numeral: None,
            adjectives,
            head_lemma,
            head_surface,
            agr,
            paren_alias: None,
            sym,
            gen_complements: vec![],
            pp_complements: vec![],
            participles: vec![],
            line,
        })
    }

    fn try_parse_pp(&mut self) -> Result<Option<PrepPhrase>, String> {
        let Some(prep_norm) = self.peek_norm().map(str::to_string) else {
            return Ok(None);
        };
        let Some(req_cases) = preposition_cases(&prep_norm) else {
            return Ok(None);
        };
        let save = self.pos;
        self.pos += 1;
        match self.parse_np_no_participle(req_cases) {
            Ok(np) => Ok(Some(PrepPhrase {
                prep: prep_norm,
                required_cases: req_cases,
                np: Box::new(np),
            })),
            Err(_) => {
                self.pos = save;
                Ok(None)
            }
        }
    }

    fn next_token_continues_prenominal(&self, allowed_cases: CaseMask) -> bool {
        let Some(Token::Word { surface, .. }) = self.tokens.get(self.pos + 1) else {
            return false;
        };
        let rs = self.env.morph.analyze(surface);
        rs.iter().any(|r| {
            matches!(r.pos, Pos::Noun | Pos::Adj | Pos::Participle)
                && !r.agr.cases.inter(allowed_cases).is_empty()
        })
    }

    fn next_starts_adnominal_genitive(&self) -> bool {
        let Some(Token::Word { surface, norm, .. }) = self.peek() else {
            return false;
        };
        if matches!(
            norm.as_str(),
            "называется"
                | "называются"
                | "образует"
                | "образуют"
                | "содержит"
                | "принадлежит"
                | "является"
                | "являются"
                | "очевидна"
                | "выполнена"
                | "и"
                | "или"
                | "будем"
                | "мы"
                | "тем"
                | "его"
                | "ее"
                | "её"
                | "их"
                | "множество"
                | "совокупность"
        ) {
            return false;
        }
        let rs = self.env.morph.analyze(surface);
        if rs
            .iter()
            .any(|r| matches!(r.pos, Pos::Verb | Pos::Preposition | Pos::ShortAdj))
        {
            return false;
        }
        let gen_sg_mask = Agr::new(CaseMask::GEN, NumMask::SG, GenderMask::ALL).cells;
        let nom_sg_mask = Agr::new(CaseMask::NOM, NumMask::SG, GenderMask::ALL).cells;
        rs.iter().any(|r| {
            matches!(r.pos, Pos::Noun | Pos::Adj | Pos::Determiner)
                && ((r.agr.cells & gen_sg_mask != 0 && r.agr.cells & nom_sg_mask == 0)
                    || (r.agr.cases.contains(CaseMask::GEN) && !r.agr.cases.contains(CaseMask::NOM)))
        })
    }

    fn comma_starts_participle(&self) -> bool {
        let idx = if self.peek_norm_at(1) == Some("не") {
            2
        } else {
            1
        };
        let Some(Token::Word { surface, .. }) = self.tokens.get(self.pos + idx) else {
            return false;
        };
        self.env
            .morph
            .analyze(surface)
            .iter()
            .any(|r| r.pos == Pos::Participle)
    }

    fn parse_optional_paren_word(&mut self) -> Result<Option<String>, String> {
        if matches!(self.peek(), Some(Token::LParen(_))) {
            if let Some(Token::Word { norm, line, .. }) = self.tokens.get(self.pos + 1).cloned() {
                if matches!(self.tokens.get(self.pos + 2), Some(Token::RParen(_))) {
                    self.require_known_word(&norm, line)?;
                    self.pos += 3;
                    return Ok(Some(norm));
                }
            }
        }
        Ok(None)
    }

    fn parse_single_math_ident(&mut self) -> Result<String, String> {
        match self.peek().cloned() {
            Some(Token::Math {
                parsed: MathNode::Expr(MathExpr::Ident(v)),
                ..
            }) => {
                self.pos += 1;
                Ok(v)
            }
            other => Err(format!(
                "line {}: expected math variable `$x$`, found {:?}",
                self.cur_line(),
                other
            )),
        }
    }

    fn parse_math_ident_list(&mut self) -> Result<Vec<String>, String> {
        match self.peek().cloned() {
            Some(Token::Math {
                parsed: MathNode::Expr(MathExpr::Ident(v)),
                ..
            }) => {
                self.pos += 1;
                Ok(vec![v])
            }
            Some(Token::Math {
                parsed: MathNode::ExprList(es),
                ..
            }) => {
                self.pos += 1;
                let mut out = Vec::new();
                for e in es {
                    if let MathExpr::Ident(v) = e {
                        out.push(v);
                    }
                }
                Ok(out)
            }
            other => Err(format!(
                "line {}: expected variable list `$A, B, ...$`, found {:?}",
                self.cur_line(),
                other
            )),
        }
    }

    fn parse_math_expr_token(&mut self) -> Result<MathExpr, String> {
        match self.peek().cloned() {
            Some(Token::Math {
                parsed: MathNode::Expr(e),
                ..
            }) => {
                self.pos += 1;
                Ok(e)
            }
            other => Err(format!(
                "line {}: expected math expression `$...$`, found {:?}",
                self.cur_line(),
                other
            )),
        }
    }

    fn parse_math_formula_token(&mut self) -> Result<MathFormula, String> {
        match self.peek().cloned() {
            Some(Token::Math {
                parsed: MathNode::Formula(f),
                ..
            }) => {
                self.pos += 1;
                Ok(f)
            }
            other => Err(format!(
                "line {}: expected math formula `$...$`, found {:?}",
                self.cur_line(),
                other
            )),
        }
    }

    fn parse_math_formula_list(&mut self) -> Result<Vec<MathFormula>, String> {
        match self.peek().cloned() {
            Some(Token::Math {
                parsed: MathNode::Formula(f),
                ..
            }) => {
                self.pos += 1;
                Ok(vec![f])
            }
            Some(Token::Math {
                parsed: MathNode::FormulaList(fs),
                ..
            }) => {
                self.pos += 1;
                Ok(fs)
            }
            other => Err(format!(
                "line {}: expected math formula(s) `$...$`, found {:?}",
                self.cur_line(),
                other
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subset_notation_has_document_and_declaration_order_scope() {
        let claim = r"Теорема. $A ⊂ B, A \subset B, A \subsetneq B, A ⊊ B, A \subseteq B$.";
        let def = r"Если $x \in A \implies x \in B$, то мы называем $A$ подмножеством множества $B$ и пишем $A \subset B$.";
        let operators = |source: &str| {
            let mut parser = Parser::new(source).unwrap();
            parser.parse_document().unwrap().items.into_iter().filter_map(|item| {
                let TopItem::Proposition { goal: GoalKind::Statement(Statement::MathList(fs)), .. } = item
                    else { return None };
                Some(fs.into_iter().map(|f| match f {
                    MathFormula::Rel(op, _, _) => op,
                    other => panic!("unexpected formula {other:?}"),
                }).collect::<Vec<_>>())
            }).collect::<Vec<_>>()
        };
        use RelOp::{DeclaredSubset, ProperSubset, Subset};
        let default = vec![ProperSubset, ProperSubset, ProperSubset, ProperSubset, Subset];
        let local = vec![DeclaredSubset, DeclaredSubset, ProperSubset, ProperSubset, Subset];
        assert_eq!(operators(&format!("{claim}\n{def}\n{claim}")), [default.clone(), local]);
        assert_eq!(operators(claim), [default]);
    }

    #[test]
    fn documents_reject_unknown_words_in_mathematical_clauses_and_aliases() {
        for (source, unknown) in [
            ("Теорема. Любое квазибурство содержит $A$.", "квазибурство"),
            ("Теорема. Пусть $A$ — квазибурные множества. $A = A$.", "квазибурные"),
            ("Множество, не содержащее ни одного квазибурства, называется пустым.", "квазибурства"),
            ("Мы будем обозначать квазибурство символом $B$.", "квазибурство"),
            ("Утверждение «квазибурство» записывается так: $A = B$.", "квазибурство"),
            ("Множества (квазибурство) мы будем обозначать буквами $A$.", "квазибурство"),
        ] {
            let mut parser = Parser::new(source).unwrap();
            let err = parser.parse_document().unwrap_err();
            assert!(err.contains(unknown), "{source}: {err}");
        }
    }

    #[test]
    fn parses_verbatim_kolmogorov_fomin_page54_and_learns_dynamic_lexicon() {
        let page54 = r#"
Проза.
Одной из важных операций анализа является предельный переход.
Конец прозы.

Определение. Метрическим пространством называется пара $(X, \rho)$, состоящая из некоторого множества (пространства) $X$ элементов (точек) и расстояния, т. е. однозначной, неотрицательной, действительной функции $\rho(x, y)$, определенной для любых $x$ и $y$ из $X$ и подчиненной следующим трем аксиомам:
1) $\rho(x, y) = 0$ тогда и только тогда, когда $x = y$,
2) $\rho(x, y) = \rho(y, x)$ (аксиома симметрии),
3) $\rho(x, z) \leqslant \rho(x, y) + \rho(y, z)$ (аксиома треугольника).

Само метрическое пространство, т. е. пару $(X, \rho)$, мы будем обозначать, как правило, одной буквой: $R = (X, \rho)$.

В случаях, когда недоразумения исключены, мы будем зачастую обозначать метрическое пространство тем же символом, что и сам запас точек $X$.
"#;

        let mut p = Parser::new(page54).unwrap();
        let doc = p.parse_document().unwrap();
        assert_eq!(doc.items.len(), 4);

        match &doc.items[1] {
            TopItem::BundleDef {
                definiendum_instr,
                pair_vars,
                carrier,
                operation,
                axioms,
                ..
            } => {
                assert_eq!(definiendum_instr.concept_key(), "метрический пространство");
                assert_eq!(pair_vars, &("X".to_string(), "ρ".to_string()));
                assert_eq!(carrier.var_name, "X");
                assert_eq!(carrier.paren_alias.as_deref(), Some("пространства"));
                assert_eq!(
                    operation.adjectives,
                    vec!["однозначный", "неотрицательный", "действительный"]
                );
                assert_eq!(operation.domain_vars, vec!["x", "y"]);
                assert_eq!(axioms.len(), 3);
            }
            other => panic!("expected BundleDef, got {other:?}"),
        }

        assert!(p.env.notions.contains_key("метрический пространство"));
        assert_eq!(
            p.env.pretyped_vars.get("R").map(String::as_str),
            Some("метрический пространство")
        );
        assert_eq!(p.env.coercions.len(), 1);
    }

    #[test]
    fn paucal_numeral_government_accepts_valid_and_rejects_gender_mismatch() {
        let mut p1 = Parser::new("два различных элемента").unwrap();
        let np1 = p1.parse_np(CaseMask::NOM).unwrap();
        assert_eq!(np1.head_lemma, "элемент");
        assert_eq!(np1.agr.nums, NumMask::PL);

        let mut p2 = Parser::new("две различные точки").unwrap();
        let np2 = p2.parse_np(CaseMask::NOM).unwrap();
        assert_eq!(np2.head_lemma, "точка");

        // `*два аксиомы` MUST fail (`два` is MASC_NEUT, `аксиома` is FEM)!
        let mut p3 = Parser::new("два аксиомы").unwrap();
        assert!(p3.parse_np(CaseMask::NOM).is_err());
    }

    #[test]
    fn rejects_genuine_fm2_participial_attachment_ambiguity() {
        let ambiguous = "свойства некоторого подмножества, содержащего $x$";
        let mut p = Parser::new(ambiguous).unwrap();
        let err = p.parse_np(CaseMask::GEN).unwrap_err();
        assert!(
            err.contains("ambiguous participial attachment (FM2)"),
            "got: {err}"
        );
    }
}
