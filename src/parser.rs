//! Parser for Controlled Mathematical Russian (`.och`), performing
//! `(CaseMask, NumMask, GenderMask)` agreement unification, dynamic lexicon
//! updates on definitions, and explicit participial-attachment ambiguity checks.

use crate::ast::*;
use crate::lexer::{tokenize, MathExpr, MathFormula, MathNode, RelOp, Token};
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
        // Prose block: `Проза. ... Конец прозы.` or `Замечание. ... Конец замечания.`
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

        // `Определение [Label].`
        if self.eat_word("определение") {
            let label = self.parse_optional_label();
            self.expect_dot()?;
            return self.parse_definition_body(label, line);
        }

        // Propositions: `Теорема`, `Лемма`, `Предложение`, `Следствие`, `Пример`, `Упражнение`
        let prop_kind = match self.peek_norm() {
            Some("теорема") => Some(PropKind::Theorem),
            Some("лемма") => Some(PropKind::Lemma),
            Some("предложение" | "утверждение") if matches!(self.tokens.get(self.pos + 1), Some(Token::Dot(_)) | Some(Token::Word { .. })) && !matches!(self.tokens.get(self.pos + 1), Some(Token::QuoteOpen(_))) => {
                Some(PropKind::Proposition)
            }
            Some("следствие") => Some(PropKind::Corollary),
            Some("пример") => Some(PropKind::Example),
            Some("упражнение") => Some(PropKind::Exercise),
            _ => None,
        };
        if let Some(kind) = prop_kind {
            self.pos += 1;
            let label = self.parse_optional_label();
            self.expect_dot()?;
            return self.parse_proposition(kind, label, line);
        }

        // `Утверждение «...» символически записывается так: $...$.`
        if self.peek_norm() == Some("утверждение")
            && matches!(self.tokens.get(self.pos + 1), Some(Token::QuoteOpen(_)))
        {
            self.pos += 2; // eat `Утверждение «`
            let mut desc = Vec::new();
            while self.pos < self.tokens.len()
                && !matches!(self.peek(), Some(Token::QuoteClose(_)))
            {
                match &self.tokens[self.pos] {
                    Token::Word { surface, .. } => desc.push(surface.clone()),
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

        // `[Мы будем] обозначать его символом $∅$.`
        if self.peek_norm() == Some("мы")
            && self.peek_norm_at(1) == Some("будем")
            && self.peek_norm_at(2) == Some("обозначать")
        {
            self.pos += 3;
            let mut desc = Vec::new();
            while self.pos < self.tokens.len() && self.peek_norm() != Some("символом") {
                if let Token::Word { surface, .. } = &self.tokens[self.pos] {
                    desc.push(surface.clone());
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

        // Coercion convention `[S9]`: `В случаях, когда недоразумения исключены, мы будем зачастую обозначать <NP1:acc> тем же символом, что и [сам] <NP2:acc>.`
        if self.peek_norm() == Some("в") && self.peek_norm_at(1) == Some("случаях") {
            // Consume pragmatic preamble up to `обозначать`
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

        // Pre-typing convention (`[KF-I.17.3]` or `[S8]`):
        // `Множества мы будем обозначать прописными буквами $A, B$.`
        // `Само метрическое пространство, т. е. пару $(X, ρ)$, мы будем обозначать, как правило, одной буквой: $R = (X, ρ)$.`
        if self.looks_like_pretype_convention() {
            return self.parse_pretype_convention(line);
        }

        // Unheaded definition (`Если ..., то мы называем ...` or `Назовем ...` or `Подмножества ..., отличные от ..., называются ...`)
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
        // Optional `, т. е. пару $(X, ρ)$,` apposition (checks Accusative agreement!)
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
        // Either `[прописными | малыми] буквами $A, B$` or `одной буквой: $R = (X, ρ)$`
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
            let sym_formula = if self.eat_word("и") && self.eat_word("пишем") {
                Some(self.parse_math_formula_token()?)
            } else {
                None
            };
            self.expect_dot()?;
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

        // Case B: `Назовем <NP:instr> <NP:acc>.` (e.g. p. 18 `Назовем пересечением $C = A ∩ B$ множеств $A$ и $B$ множество, состоящее из...`, p. 19 `Назовем разностью ...`)
        if self.eat_word("назовем") {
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

        // Parse initial NP (could be `INSTR` in `<Instr> называется ...` OR `NOM` in `<Nom>, ..., называются <Adj:instr>`!)
        let first_np = self.parse_np(CaseMask::INSTR.union(CaseMask::NOM))?;

        // Check if followed by `, отличные от ...` or `, не содержащее ...` -> `AdjPropertyDef`!
        if first_np.agr.cases.contains(CaseMask::NOM) && self.eat_comma() {
            let mut restrictions = Vec::new();
            if self.eat_word("отличные") || self.eat_word("отличное") || self.eat_word("отличный") {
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
            } else if self.eat_word("не")
                && (self.eat_word("содержащее") || self.eat_word("содержащего"))
            {
                self.eat_word("ни");
                self.eat_word("одного");
                let elem_np = self.parse_np(CaseMask::GEN)?;
                restrictions.push(ModifierPred::NotContainingAny(elem_np.head_lemma));
                self.eat_comma();
            }
            if self.eat_word("называется") || self.eat_word("называются") {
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
                            "line {line}: expected Instrumental adjective after `называются`, found `{surface}`"
                        )
                    })?;
                let adj_lemma = adj_r.lemma.clone();
                let when_cond = if self.eat_comma() && self.eat_word("если") {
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
            }
            return Err(format!("line {line}: expected `называется/называются`"));
        }

        // Otherwise `first_np` MUST be Instrumental (`<NP:instr> называется ...`)!
        if !first_np.agr.cases.contains(CaseMask::INSTR) {
            return Err(format!(
                "line {line}: definiendum `{}` before `называется` must be in Instrumental case (got {:?})",
                first_np.head_surface, first_np.agr.cases
            ));
        }
        let mut definiendum_instr = first_np;
        definiendum_instr.agr.cases = CaseMask::INSTR;

        if !(self.eat_word("называется") || self.eat_word("называются")) {
            return Err(format!(
                "line {line}: expected `называется` after Instrumental definiendum `{}`",
                definiendum_instr.concept_key()
            ));
        }

        // Check for bundled structure definition (`[S7]` p. 54): `пара $(X, ρ)$, состоящая из ...`
        if self.peek_norm() == Some("пара") {
            return self.parse_bundle_def(label, definiendum_instr, line);
        }

        // General passive notion definition: `<NP:instr> называется <NP:nom>.`
        let definiens = self.parse_np(CaseMask::NOM)?;
        let cond = if self.eat_comma() && self.eat_word("если") {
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

    /// Parse Kolmogorov–Fomin Chapter II p. 54 `[S7]` + `[A1]–[A3]` (and any
    /// homologous bundled structure definition `пара $(X, ρ)$, состоящая из ...`).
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
        // Verify feminine nominative singular agreement of `состоящая` with `пара`!
        let Some(Token::Word { surface: sost_surf, .. }) = self.peek().cloned() else {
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

        // Carrier field: `[некоторого] множества [(пространства)] $X$ [элементов [(точек)]]`
        self.eat_word("некоторого");
        let Some(Token::Word { surface: c_surf, .. }) = self.peek().cloned() else {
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
        // Operation role noun in Genitive: `расстояния` (`gen-sg.n`)
        let Some(Token::Word { surface: op_role_surf, .. }) = self.peek().cloned() else {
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
        // Parse left adjectives in Genitive (`однозначной, неотрицательной, действительной`) + head noun (`функции`)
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
                .ok_or_else(|| format!("line {line}: expected Genitive adjective/noun, got `{surface}`"))?;
            op_adjs.push(ar.lemma.clone());
            self.pos += 1;
            self.eat_comma();
        };

        // Verify all left adjectives agree in `(Gen, Sg, op_head_agr.genders)` with `функции`!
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

        // Parse `$ρ(x, y)$`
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

        // Check participial attachment across candidate heads (`множества`, `элементов`, `расстояния`, `функции`)!
        // Candidate list for FM2 ambiguity check:
        let candidates = [
            (&c_head.lemma, Agr::new(CaseMask::GEN, NumMask::SG, c_head.agr.genders)),
            (&op_role_r.lemma, Agr::new(CaseMask::GEN, NumMask::SG, op_role_r.agr.genders)),
            (&op_head_lemma, op_head_agr),
        ];

        // `определенной для любых $x$ и $y$ из $X$`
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
                self.pos += 1; // `определенной`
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

        // `и подчиненной следующим трем аксиомам:`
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
                        return Err(format!("line {}: expected `)` after axiom name", self.cur_line()));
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

        // Register the new bundled structure notion dynamically!
        let lean_structure = if definiendum_instr.concept_key() == "метрическое пространство" {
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

        // Check for gerundive construction (`[KF-II.55.1]`):
        // `Положив для элементов произвольного множества $X$ $\rho(x, y) = ...$, мы получим, очевидно, метрическое пространство.`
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
            // Optional follow-up alias: `Его можно назвать <NP:instr>.`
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
            if self.peek_norm() == Some("доказано") {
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

            // Strip optional discourse connectives (`Тогда`, `Но тогда`, `Следовательно,`, `Таким образом,`, `Значит,`, `Отсюда`)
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
                // Either `$A, B$ — произвольные множества` OR `$x ∈ A ∩ B$`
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

        // `В $ℝ^n$ выполнена [и] <NP:nom>`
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

        // Parse subject NP in Nominative
        let mut subject = self.parse_np(CaseMask::NOM)?;

        // Check for bundled `с <NP:instr> $eq$ образует <NP:acc>`:
        // Notice `parse_np` may have attached `с расстоянием $ρ(x,y) = |x-y|$` as a `pp_complement`!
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

        // Short-form predicate adjectives (`коммутативны и ассоциативны, т. е. $...$`)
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

        // Verbal predicate (`принадлежит множеству A`, `входят в B`, `содержит ∅ в качестве подмножества`)
        let negated = self.eat_word("не");
        let Some(Token::Word { surface: v_surf, .. }) = self.peek().cloned() else {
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
            "входить" | "содержаться" => {
                if let Some(pp) = self.try_parse_pp()? {
                    prep_args.push(pp);
                }
            }
            _ => {
                if let Some(pp) = self.try_parse_pp()? {
                    prep_args.push(pp);
                } else if !matches!(self.peek(), Some(Token::Dot(_) | Token::Comma(_))) {
                    if let Ok(obj) = self.parse_np(CaseMask::ACC.union(CaseMask::DAT)) {
                        if obj.agr.cases.contains(CaseMask::ACC) {
                            direct_obj = Some(obj);
                        } else {
                            dative_obj = Some(obj);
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

    /// Parse a Russian Noun Phrase constrained to `allowed_cases`, unifying
    /// determiner, numeral, left adjectives, head noun, adnominal Genitive
    /// complements, governed prepositional complements, and trailing participial
    /// clauses (with explicit `FM2` attachment-ambiguity checking!).
    pub fn parse_np(&mut self, allowed_cases: CaseMask) -> Result<NounPhrase, String> {
        let line = self.cur_line();

        // Bare math expression acting as a nominal (`$∅$`, `$A$`, `$ℝ^1$`):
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

        let mut det = None;
        let mut numeral = None;
        let mut adjectives = Vec::new();
        let mut mod_readings_stack: Vec<(String, Vec<crate::morph::MorphReading>)> = Vec::new();

        // Scan pre-nominal modifiers (determiner, numeral, adjectives) until head noun:
        loop {
            let Some(Token::Word { surface, norm, .. }) = self.peek().cloned() else {
                return Err(format!("line {line}: expected Russian noun phrase, found {:?}", self.peek()));
            };
            let rs = self.env.morph.analyze(&surface);
            let has_noun = rs
                .iter()
                .any(|r| r.pos == Pos::Noun && !r.agr.cases.inter(allowed_cases).is_empty());
            let has_mod = rs.iter().any(|r| {
                matches!(r.pos, Pos::Adj | Pos::Determiner | Pos::Numeral | Pos::Participle)
                    && !r.agr.cases.inter(allowed_cases).is_empty()
            });

            // If it can ONLY be a modifier (or is followed by another word that can agree as part of the NP while this word has a Determiner/Adj reading):
            if has_mod && (!has_noun || self.next_token_continues_prenominal(allowed_cases)) {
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

        // Now parse the Head Noun!
        let Some(Token::Word {
            surface: head_surface,
            ..
        }) = self.peek().cloned()
        else {
            return Err(format!("line {line}: expected head noun in NP"));
        };
        let head_rs = self.env.morph.analyze(&head_surface);

        // Handle Russian numeral 2/3/4 + Genitive Singular rule in NOM/ACC (`два элемента`, `три аксиомы`)!
        let paucal_nom_acc = matches!(numeral.as_deref(), Some("два" | "три" | "четыре"))
            && !allowed_cases.inter(CaseMask::NOM_ACC).is_empty()
            && mod_readings_stack.iter().any(|(_, rs)| {
                rs.iter()
                    .any(|r| r.pos == Pos::Numeral && !r.agr.cases.inter(CaseMask::NOM_ACC).is_empty())
            });

        let mut head_lemma = String::new();
        let mut unified_agr: Option<Agr> = None;

        for hr in &head_rs {
            if hr.pos != Pos::Noun {
                continue;
            }
            let effective_cases = if paucal_nom_acc
                && hr.agr.cases.contains(CaseMask::GEN)
                && hr.agr.nums.contains(NumMask::SG)
            {
                allowed_cases.inter(CaseMask::NOM_ACC)
            } else {
                hr.agr.cases.inter(allowed_cases)
            };
            if effective_cases.is_empty() {
                continue;
            }
            let mut cur_agr = Agr::new(
                effective_cases,
                if paucal_nom_acc { NumMask::PL } else { hr.agr.nums },
                hr.agr.genders,
            );
            let mut ok = true;
            for (_, mrs) in &mod_readings_stack {
                if let Some(u) = Agr::unify_readings_with_head(mrs, cur_agr) {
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
                    Some(prev) => Agr::new(
                        prev.cases.union(cur_agr.cases),
                        prev.nums.union(cur_agr.nums),
                        prev.genders.union(cur_agr.genders),
                    ),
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

        // Optional symbolic apposition (`пара $(X, ρ)$`, `пересечением $C = A ∩ B$`, `пространство $ℝ^1$`)
        let sym = if let Some(Token::Math { parsed, .. }) = self.peek().cloned() {
            // Do not swallow a standalone relation formula if this NP is the subject of a clause unless it's an appositive equation `C = A ∩ B` in Instrumental/Accusative
            let take_math = match &parsed {
                MathNode::Expr(_) | MathNode::ExprList(_) => true,
                MathNode::Formula(MathFormula::Rel(RelOp::Eq, _, _))
                    if agr.cases.contains(CaseMask::INSTR) || agr.cases.contains(CaseMask::ACC) =>
                {
                    true
                }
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

        // Adnominal Genitive complements (`множество всех элементов`, `подмножество множества $B$`, `аксиома треугольника`)
        let mut gen_complements = Vec::new();
        while self.next_starts_adnominal_genitive() {
            let g_np = self.parse_np_no_participle(CaseMask::GEN)?;
            gen_complements.push(g_np);
        }

        // Attached prepositional complements (`из $X$`, `с расстоянием $ρ(x, y) = |x - y|$`)
        let mut pp_complements = Vec::new();
        while matches!(self.peek_norm(), Some("с" | "со" | "из" | "между" | "над")) {
            if let Some(pp) = self.try_parse_pp()? {
                pp_complements.push(pp);
            } else {
                break;
            }
        }

        // Trailing comma + Participial modifier (`состоящее из ...`, `принадлежащих ...`, `определенных на ...`)
        // WITH EXPLICIT FM2 ATTACHMENT-AMBIGUITY CHECK!
        let mut participles = Vec::new();
        if matches!(self.peek(), Some(Token::Comma(_))) && self.comma_starts_participle() {
            let save_comma = self.pos;
            self.pos += 1; // `,`
            let negated = self.eat_word("не");
            if let Some(Token::Word { surface: ptcp_surf, .. }) = self.peek().cloned() {
                let ptcp_rs: Vec<_> = self
                    .env
                    .morph
                    .analyze(&ptcp_surf)
                    .into_iter()
                    .filter(|r| r.pos == Pos::Participle)
                    .collect();

                // Check agreement against `self` (head) AND every `gen_complement`!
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
                        let mut complements = Vec::new();
                        while self.pos < self.tokens.len()
                            && !matches!(
                                self.peek(),
                                Some(Token::Dot(_) | Token::Comma(_) | Token::Semicolon(_))
                            )
                        {
                            if let Some(pp) = self.try_parse_pp()? {
                                complements.push(PrepOrCaseArg::Prep {
                                    prep: pp.prep,
                                    np: *pp.np,
                                });
                            } else if let Some(Token::Math { parsed, .. }) = self.peek().cloned() {
                                self.pos += 1;
                                complements.push(PrepOrCaseArg::Math(parsed));
                            } else if let Ok(arg_np) =
                                self.parse_np_no_participle(CaseMask::DAT.union(CaseMask::INSTR).union(CaseMask::ACC))
                            {
                                complements.push(PrepOrCaseArg::BareCase { np: arg_np });
                            } else {
                                break;
                            }
                        }
                        participles.push(ParticipleClause {
                            negated,
                            ptcp_lemma: p_lemma,
                            agr: p_agr,
                            complements,
                        });
                    } else {
                        // Attaches to inner genitive complement rather than outer head; rewind if needed
                        self.pos = save_comma;
                    }
                } else {
                    self.pos = save_comma;
                }
            } else {
                self.pos = save_comma;
            }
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

    fn parse_np_no_participle(&mut self, allowed_cases: CaseMask) -> Result<NounPhrase, String> {
        // Parse a simple modifier+noun[+sym] in `allowed_cases` without consuming outer participial clauses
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
        let mut det = None;
        let mut adjectives = Vec::new();
        let mut mod_rs = Vec::new();
        while let Some(Token::Word { surface, norm, .. }) = self.peek().cloned() {
            let rs = self.env.morph.analyze(&surface);
            let has_noun = rs
                .iter()
                .any(|r| r.pos == Pos::Noun && !r.agr.cases.inter(allowed_cases).is_empty());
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
            if hr.pos != Pos::Noun {
                continue;
            }
            let c = hr.agr.cases.inter(allowed_cases);
            if c.is_empty() {
                continue;
            }
            let mut cur = Agr::new(c, hr.agr.nums, hr.agr.genders);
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
                unified = Some(cur);
                break;
            }
        }
        let Some(agr) = unified else {
            return Err(format!("line {line}: noun `{head_surface}` fails case {:?}", allowed_cases));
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
                | "очевидна"
                | "выполнена"
                | "и"
                | "или"
                | "будем"
                | "мы"
                | "тем"
        ) {
            return false;
        }
        let rs = self.env.morph.analyze(surface);
        // Must have a GEN reading on a Noun/Adj/Determiner and NOT be a Verb/Preposition/ShortAdj!
        if rs.iter().any(|r| matches!(r.pos, Pos::Verb | Pos::Preposition | Pos::ShortAdj)) {
            return false;
        }
        // To avoid swallowing a following Nominative/Accusative argument (e.g. `Назовем пересечением множеств A множество B`),
        // require unambiguous Genitive OR modifier+Genitive!
        rs.iter().any(|r| {
            matches!(r.pos, Pos::Noun | Pos::Adj | Pos::Determiner)
                && r.agr.cases.contains(CaseMask::GEN)
                && !r.agr.cases.contains(CaseMask::NOM)
        }) || (rs.iter().any(|r| {
            r.pos == Pos::Noun
                && r.agr.cases.contains(CaseMask::GEN)
                && r.agr.nums.contains(NumMask::SG)
        }) && matches!(self.tokens.get(self.pos + 1), Some(Token::Math { .. } | Token::Dot(_))))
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
            if let Some(Token::Word { norm, .. }) = self.tokens.get(self.pos + 1).cloned() {
                if matches!(self.tokens.get(self.pos + 2), Some(Token::RParen(_))) {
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

        // Verify `[S7]` parsed every adjective, domain binder, and all 3 axioms:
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

        // Verify dynamic lexicon registered `метрический пространство` and `[S9]` coercion!
        assert!(p.env.notions.contains_key("метрический пространство"));
        assert_eq!(p.env.pretyped_vars.get("R").map(String::as_str), Some("метрический пространство"));
        assert_eq!(p.env.coercions.len(), 1);
    }

    #[test]
    fn rejects_genuine_fm2_participial_attachment_ambiguity() {
        // Both `свойства` (`gen-sg.n`) and `подмножества` (`gen-sg.n`) share `(GEN, SG, NEUT)`!
        // Trailing participle `содержащего` (`gen-sg.m|n`) can attach to EITHER -> must fail with FM2!
        let ambiguous = "свойства некоторого подмножества, содержащего $x$";
        let mut p = Parser::new(ambiguous).unwrap();
        let err = p.parse_np(CaseMask::GEN).unwrap_err();
        assert!(err.contains("ambiguous participial attachment (FM2)"), "got: {err}");
    }
}
