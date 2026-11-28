//! Tokenizer and inline mathematical formula/expression parser (`$...$`) for
//! Controlled Mathematical Russian (`.och`).

#[derive(Clone, Debug, PartialEq)]
pub enum Token {
    Word {
        surface: String,
        norm: String,
        line: usize,
    },
    Math {
        raw: String,
        parsed: MathNode,
        line: usize,
    },
    ItemNum(u32, usize),
    QuoteOpen(usize),
    QuoteClose(usize),
    LParen(usize),
    RParen(usize),
    Comma(usize),
    Semicolon(usize),
    Colon(usize),
    Dot(usize),
    Dash(usize),
    Qed(usize),
}

impl Token {
    pub fn line(&self) -> usize {
        match self {
            Token::Word { line, .. }
            | Token::Math { line, .. }
            | Token::ItemNum(_, line)
            | Token::QuoteOpen(line)
            | Token::QuoteClose(line)
            | Token::LParen(line)
            | Token::RParen(line)
            | Token::Comma(line)
            | Token::Semicolon(line)
            | Token::Colon(line)
            | Token::Dot(line)
            | Token::Dash(line)
            | Token::Qed(line) => *line,
        }
    }
}

/// Top-level parsed content of an inline `$...$` span: a formula, an expression
/// list, or a single mathematical expression.
#[derive(Clone, Debug, PartialEq)]
pub enum MathNode {
    Expr(MathExpr),
    ExprList(Vec<MathExpr>),
    Formula(MathFormula),
    FormulaList(Vec<MathFormula>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Pow,
    Union,
    Inter,
    Diff,
    SymDiff,
    Arrow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Mem,
    NotMem,
    Ni,
    NotNi,
    Subset,
    ProperSubset,
    Supset,
}

#[derive(Clone, Debug, PartialEq)]
pub enum MathExpr {
    Ident(String),
    Number(i64),
    EmptySet,
    RealLine,
    RealSpace {
        dim: Box<MathExpr>,
        metric_tag: Option<String>,
    },
    Subscript(Box<MathExpr>, Box<MathExpr>),
    Tuple(Vec<MathExpr>),
    EllipsisTuple {
        first: Box<MathExpr>,
        last: Box<MathExpr>,
    },
    App(String, Vec<MathExpr>),
    Neg(Box<MathExpr>),
    Abs(Box<MathExpr>),
    Sqrt(Box<MathExpr>),
    Bin(BinOp, Box<MathExpr>, Box<MathExpr>),
    Sum {
        var: String,
        lower: Box<MathExpr>,
        upper: Box<MathExpr>,
        body: Box<MathExpr>,
    },
    Cases(Vec<(MathExpr, Option<MathFormula>)>),
    SetComp {
        var: String,
        domain: Option<Box<MathExpr>>,
        pred: Box<MathFormula>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum MathFormula {
    Rel(RelOp, MathExpr, MathExpr),
    Chain(Vec<(RelOp, MathExpr, MathExpr)>),
    Not(Box<MathFormula>),
    And(Box<MathFormula>, Box<MathFormula>),
    Or(Box<MathFormula>, Box<MathFormula>),
    Imp(Box<MathFormula>, Box<MathFormula>),
    Iff(Box<MathFormula>, Box<MathFormula>),
}

impl MathExpr {
    /// Collect free identifier names occurring in term position (excluding
    /// summation/comprehension bound indices and function names in `App` if excluded).
    pub fn collect_vars(&self, out: &mut Vec<String>) {
        match self {
            MathExpr::Ident(s) => {
                if !out.contains(s) {
                    out.push(s.clone());
                }
            }
            MathExpr::Number(_) | MathExpr::EmptySet | MathExpr::RealLine => {}
            MathExpr::RealSpace { dim, .. } => dim.collect_vars(out),
            MathExpr::Subscript(a, b) => {
                a.collect_vars(out);
                b.collect_vars(out);
            }
            MathExpr::Tuple(es) => {
                for e in es {
                    e.collect_vars(out);
                }
            }
            MathExpr::EllipsisTuple { first, last } => {
                first.collect_vars(out);
                last.collect_vars(out);
            }
            MathExpr::App(_, args) => {
                for a in args {
                    a.collect_vars(out);
                }
            }
            MathExpr::Neg(e) | MathExpr::Abs(e) | MathExpr::Sqrt(e) => e.collect_vars(out),
            MathExpr::Bin(_, a, b) => {
                a.collect_vars(out);
                b.collect_vars(out);
            }
            MathExpr::Sum {
                var,
                lower,
                upper,
                body,
            } => {
                lower.collect_vars(out);
                upper.collect_vars(out);
                let mut inner = Vec::new();
                body.collect_vars(&mut inner);
                for v in inner {
                    if &v != var && !out.contains(&v) {
                        out.push(v);
                    }
                }
            }
            MathExpr::Cases(branches) => {
                for (e, cond) in branches {
                    e.collect_vars(out);
                    if let Some(c) = cond {
                        c.collect_vars(out);
                    }
                }
            }
            MathExpr::SetComp { var, domain, pred } => {
                if let Some(d) = domain {
                    d.collect_vars(out);
                }
                let mut inner = Vec::new();
                pred.collect_vars(&mut inner);
                for v in inner {
                    if &v != var && !out.contains(&v) {
                        out.push(v);
                    }
                }
            }
        }
    }
}

impl MathFormula {
    pub fn collect_vars(&self, out: &mut Vec<String>) {
        match self {
            MathFormula::Rel(_, a, b) => {
                a.collect_vars(out);
                b.collect_vars(out);
            }
            MathFormula::Chain(links) => {
                for (_, a, b) in links {
                    a.collect_vars(out);
                    b.collect_vars(out);
                }
            }
            MathFormula::Not(f) => f.collect_vars(out),
            MathFormula::And(a, b)
            | MathFormula::Or(a, b)
            | MathFormula::Imp(a, b)
            | MathFormula::Iff(a, b) => {
                a.collect_vars(out);
                b.collect_vars(out);
            }
        }
    }
}

/// Tokenize a `.och` source text, preserving exact line numbers and parsing
/// `$...$` inline mathematical spans.
pub fn tokenize(src: &str) -> Result<Vec<Token>, String> {
    let mut tokens = Vec::new();
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0;
    let mut line = 1usize;

    while i < chars.len() {
        let c = chars[i];
        if c == '\n' {
            line += 1;
            i += 1;
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        // `#` line comment
        if c == '#' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        // Inline math `$...$`
        if c == '$' {
            let start_line = line;
            i += 1;
            let mut raw = String::new();
            while i < chars.len() && chars[i] != '$' {
                if chars[i] == '\n' {
                    line += 1;
                }
                raw.push(chars[i]);
                i += 1;
            }
            if i >= chars.len() {
                return Err(format!("line {start_line}: unclosed `$` math span"));
            }
            i += 1; // closing `$`
            let parsed = parse_math_span(&raw)
                .map_err(|e| format!("line {start_line}: in math `${raw}$`: {e}"))?;
            tokens.push(Token::Math {
                raw,
                parsed,
                line: start_line,
            });
            continue;
        }
        if c == '□' || c == '∎' {
            tokens.push(Token::Qed(line));
            i += 1;
            continue;
        }
        if c == '«' {
            tokens.push(Token::QuoteOpen(line));
            i += 1;
            continue;
        }
        if c == '»' {
            tokens.push(Token::QuoteClose(line));
            i += 1;
            continue;
        }
        if c == '—' || (c == '-' && i + 1 < chars.len() && chars[i + 1] == '-') {
            tokens.push(Token::Dash(line));
            if c == '-' {
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        // Abbreviations `т. е.` -> normalized words `т_е`
        if (c == 'т' || c == 'Т')
            && i + 4 < chars.len()
            && chars[i + 1] == '.'
            && chars[i + 2].is_whitespace()
            && chars[i + 3] == 'е'
            && chars[i + 4] == '.'
        {
            tokens.push(Token::Word {
                surface: "т. е.".to_string(),
                norm: "т.е.".to_string(),
                line,
            });
            i += 5;
            continue;
        }
        // Enumerated item marker `1)`, `2)`, `3)`
        if c.is_ascii_digit() {
            let mut j = i;
            let mut val: u32 = 0;
            while j < chars.len() && chars[j].is_ascii_digit() {
                val = val
                    .saturating_mul(10)
                    .saturating_add(chars[j].to_digit(10).unwrap());
                j += 1;
            }
            if j < chars.len() && chars[j] == ')' {
                tokens.push(Token::ItemNum(val, line));
                i = j + 1;
                continue;
            }
        }
        match c {
            '(' => {
                tokens.push(Token::LParen(line));
                i += 1;
                continue;
            }
            ')' => {
                tokens.push(Token::RParen(line));
                i += 1;
                continue;
            }
            ',' => {
                tokens.push(Token::Comma(line));
                i += 1;
                continue;
            }
            ';' => {
                tokens.push(Token::Semicolon(line));
                i += 1;
                continue;
            }
            ':' => {
                tokens.push(Token::Colon(line));
                i += 1;
                continue;
            }
            '.' => {
                tokens.push(Token::Dot(line));
                i += 1;
                continue;
            }
            '§' => {
                tokens.push(Token::Word {
                    surface: "§".to_string(),
                    norm: "§".to_string(),
                    line,
                });
                i += 1;
                continue;
            }
            _ => {}
        }
        // Word (Cyrillic / Latin / digits / acute accent / internal hyphen like `n-мерным` or `Коши-Буняковского`)
        if c.is_alphanumeric() {
            let mut surf = String::new();
            while i < chars.len() {
                let ch = chars[i];
                if ch.is_alphanumeric() || ch == '\u{0301}' || ch == '_' {
                    surf.push(ch);
                    i += 1;
                } else if (ch == '-' || ch == '–')
                    && i + 1 < chars.len()
                    && chars[i + 1].is_alphanumeric()
                {
                    surf.push('-');
                    i += 1;
                } else {
                    break;
                }
            }
            let norm = crate::morph::normalize_ru(&surf);
            tokens.push(Token::Word {
                surface: surf,
                norm,
                line,
            });
            continue;
        }
        return Err(format!("line {line}: unexpected character `{c}`"));
    }

    Ok(tokens)
}

// ============================================================================
// Inline Mathematical Expression & Formula Parser
// ============================================================================

#[derive(Clone, Debug, PartialEq)]
enum MTok {
    Ident(String),
    Num(i64),
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBrack,
    RBrack,
    Pipe,
    Comma,
    Semi,
    Ellipsis,
    Plus,
    Minus,
    Star,
    Slash,
    Caret,
    Underscore,
    Sqrt,
    Sum,
    Cases,
    EmptySet,
    RealSym,
    Union,
    Inter,
    Setminus,
    Triangle,
    Arrow,
    Rel(RelOp),
    Iff,
    Imp,
    And,
    Or,
    Not,
    IfWord,
}

fn lex_math(s: &str) -> Result<Vec<MTok>, String> {
    let mut out = Vec::new();
    let cs: Vec<char> = s.chars().collect();
    let mut i = 0;
    while i < cs.len() {
        let c = cs[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '\\' {
            i += 1;
            let mut cmd = String::new();
            if i < cs.len() && !cs[i].is_alphabetic() {
                cmd.push(cs[i]);
                i += 1;
            } else {
                while i < cs.len() && cs[i].is_alphabetic() {
                    cmd.push(cs[i]);
                    i += 1;
                }
            }
            match cmd.as_str() {
                "rho" => out.push(MTok::Ident("ρ".to_string())),
                "alpha" => out.push(MTok::Ident("α".to_string())),
                "beta" => out.push(MTok::Ident("β".to_string())),
                "varepsilon" | "epsilon" => out.push(MTok::Ident("ε".to_string())),
                "varnothing" | "emptyset" => out.push(MTok::EmptySet),
                "mathbb" => {
                    if i + 2 < cs.len() && cs[i] == '{' && cs[i + 1] == 'R' && cs[i + 2] == '}' {
                        i += 3;
                        out.push(MTok::RealSym);
                    } else {
                        return Err("unsupported \\mathbb{...}".to_string());
                    }
                }
                "sqrt" => out.push(MTok::Sqrt),
                "sum" => out.push(MTok::Sum),
                "cases" => out.push(MTok::Cases),
                "cup" => out.push(MTok::Union),
                "cap" => out.push(MTok::Inter),
                "setminus" | "\\" => out.push(MTok::Setminus),
                "triangle" | "Delta" => out.push(MTok::Triangle),
                "in" => out.push(MTok::Rel(RelOp::Mem)),
                "notin" => out.push(MTok::Rel(RelOp::NotMem)),
                "ni" => out.push(MTok::Rel(RelOp::Ni)),
                "notni" => out.push(MTok::Rel(RelOp::NotNi)),
                "subset" => out.push(MTok::Rel(RelOp::Subset)),
                "subseteq" => out.push(MTok::Rel(RelOp::Subset)),
                "supset" | "supseteq" => out.push(MTok::Rel(RelOp::Supset)),
                "le" | "leq" | "leqslant" => out.push(MTok::Rel(RelOp::Le)),
                "ge" | "geq" | "geqslant" => out.push(MTok::Rel(RelOp::Ge)),
                "ne" | "neq" => out.push(MTok::Rel(RelOp::Ne)),
                "cdot" => out.push(MTok::Star),
                "dots" | "ldots" => out.push(MTok::Ellipsis),
                "to" | "rightarrow" => out.push(MTok::Arrow),
                "iff" | "Leftrightarrow" => out.push(MTok::Iff),
                "implies" | "Rightarrow" => out.push(MTok::Imp),
                "land" => out.push(MTok::And),
                "lor" => out.push(MTok::Or),
                "lnot" | "neg" => out.push(MTok::Not),
                "{" => out.push(MTok::LBrace),
                "}" => out.push(MTok::RBrace),
                other => out.push(MTok::Ident(other.to_string())),
            }
            continue;
        }
        if c == '.' && i + 2 < cs.len() && cs[i + 1] == '.' && cs[i + 2] == '.' {
            out.push(MTok::Ellipsis);
            i += 3;
            continue;
        }
        if c == '<' && i + 2 < cs.len() && cs[i + 1] == '=' && cs[i + 2] == '>' {
            out.push(MTok::Iff);
            i += 3;
            continue;
        }
        if c == '=' && i + 1 < cs.len() && cs[i + 1] == '>' {
            out.push(MTok::Imp);
            i += 2;
            continue;
        }
        if c == '-' && i + 1 < cs.len() && cs[i + 1] == '>' {
            out.push(MTok::Arrow);
            i += 2;
            continue;
        }
        if c == '<' && i + 1 < cs.len() && cs[i + 1] == '=' {
            out.push(MTok::Rel(RelOp::Le));
            i += 2;
            continue;
        }
        if c == '>' && i + 1 < cs.len() && cs[i + 1] == '=' {
            out.push(MTok::Rel(RelOp::Ge));
            i += 2;
            continue;
        }
        if c == '!' && i + 1 < cs.len() && cs[i + 1] == '=' {
            out.push(MTok::Rel(RelOp::Ne));
            i += 2;
            continue;
        }
        match c {
            '(' => out.push(MTok::LParen),
            ')' => out.push(MTok::RParen),
            '{' => out.push(MTok::LBrace),
            '}' => out.push(MTok::RBrace),
            '[' => out.push(MTok::LBrack),
            ']' => out.push(MTok::RBrack),
            '|' => out.push(MTok::Pipe),
            ',' => out.push(MTok::Comma),
            ';' => out.push(MTok::Semi),
            '+' => out.push(MTok::Plus),
            '-' | '−' => out.push(MTok::Minus),
            '*' | '·' => out.push(MTok::Star),
            '/' => out.push(MTok::Slash),
            '^' => out.push(MTok::Caret),
            '_' => out.push(MTok::Underscore),
            '√' => out.push(MTok::Sqrt),
            '∑' => out.push(MTok::Sum),
            '∅' => out.push(MTok::EmptySet),
            'ℝ' => out.push(MTok::RealSym),
            '∪' => out.push(MTok::Union),
            '∩' => out.push(MTok::Inter),
            '△' | '∆' => out.push(MTok::Triangle),
            '→' => out.push(MTok::Arrow),
            '↔' | '⇔' => out.push(MTok::Iff),
            '⇒' => out.push(MTok::Imp),
            '∧' => out.push(MTok::And),
            '∨' => out.push(MTok::Or),
            '¬' => out.push(MTok::Not),
            '=' => out.push(MTok::Rel(RelOp::Eq)),
            '≠' => out.push(MTok::Rel(RelOp::Ne)),
            '<' => out.push(MTok::Rel(RelOp::Lt)),
            '≤' | '⩽' => out.push(MTok::Rel(RelOp::Le)),
            '>' => out.push(MTok::Rel(RelOp::Gt)),
            '≥' | '⩾' => out.push(MTok::Rel(RelOp::Ge)),
            '∈' => out.push(MTok::Rel(RelOp::Mem)),
            '∉' => out.push(MTok::Rel(RelOp::NotMem)),
            '∋' => out.push(MTok::Rel(RelOp::Ni)),
            '∌' => out.push(MTok::Rel(RelOp::NotNi)),
            '⊆' | '⊂' => out.push(MTok::Rel(RelOp::Subset)),
            '⊊' => out.push(MTok::Rel(RelOp::ProperSubset)),
            '⊇' | '⊃' => out.push(MTok::Rel(RelOp::Supset)),
            '…' => out.push(MTok::Ellipsis),
            _ if c.is_ascii_digit() => {
                let mut v: i64 = 0;
                while i < cs.len() && cs[i].is_ascii_digit() {
                    v = v * 10 + (cs[i] as i64 - '0' as i64);
                    i += 1;
                }
                out.push(MTok::Num(v));
                continue;
            }
            _ if c.is_alphabetic() => {
                let mut id = String::new();
                while i < cs.len() && (cs[i].is_alphabetic() || cs[i] == '\'') {
                    id.push(cs[i]);
                    i += 1;
                }
                if id == "если" || id == "при" {
                    out.push(MTok::IfWord);
                } else if id == "и" {
                    out.push(MTok::And);
                } else if id == "или" {
                    out.push(MTok::Or);
                } else {
                    out.push(MTok::Ident(id));
                }
                continue;
            }
            _ => return Err(format!("unexpected math character `{c}`")),
        }
        i += 1;
    }
    Ok(out)
}

struct MParser {
    toks: Vec<MTok>,
    pos: usize,
}

impl MParser {
    fn peek(&self) -> Option<&MTok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<MTok> {
        let t = self.toks.get(self.pos).cloned();
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn eat(&mut self, want: &MTok) -> bool {
        if self.peek() == Some(want) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, want: &MTok) -> Result<(), String> {
        if self.eat(want) {
            Ok(())
        } else {
            Err(format!("expected {want:?}, found {:?}", self.peek()))
        }
    }

    fn parse_span(&mut self) -> Result<MathNode, String> {
        // Check if this span is a comma/semicolon-separated list of formulas or expressions
        let save = self.pos;
        if let Ok(f1) = self.parse_formula() {
            if self.pos == self.toks.len() {
                return Ok(MathNode::Formula(f1));
            }
            if matches!(self.peek(), Some(MTok::Comma | MTok::Semi)) {
                let mut fs = vec![f1];
                let mut ok = true;
                while matches!(self.peek(), Some(MTok::Comma | MTok::Semi)) {
                    self.next();
                    match self.parse_formula() {
                        Ok(fnx) => fs.push(fnx),
                        Err(_) => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok && self.pos == self.toks.len() {
                    return Ok(MathNode::FormulaList(fs));
                }
            }
        }
        self.pos = save;
        let e1 = self.parse_expr()?;
        if self.pos == self.toks.len() {
            return Ok(MathNode::Expr(e1));
        }
        if self.eat(&MTok::Comma) {
            let mut es = vec![e1];
            loop {
                if self.eat(&MTok::Ellipsis) {
                    if !self.eat(&MTok::Comma) {
                        break;
                    }
                }
                es.push(self.parse_expr()?);
                if !self.eat(&MTok::Comma) {
                    break;
                }
            }
            if self.pos == self.toks.len() {
                return Ok(MathNode::ExprList(es));
            }
        }
        Err(format!("trailing tokens starting at {:?}", self.peek()))
    }

    fn parse_formula(&mut self) -> Result<MathFormula, String> {
        let lhs = self.parse_imp()?;
        if self.eat(&MTok::Iff) {
            let rhs = self.parse_formula()?;
            Ok(MathFormula::Iff(Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_imp(&mut self) -> Result<MathFormula, String> {
        let lhs = self.parse_or()?;
        if self.eat(&MTok::Imp) {
            let rhs = self.parse_imp()?;
            Ok(MathFormula::Imp(Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_or(&mut self) -> Result<MathFormula, String> {
        let mut cur = self.parse_and()?;
        while self.eat(&MTok::Or) {
            let r = self.parse_and()?;
            cur = MathFormula::Or(Box::new(cur), Box::new(r));
        }
        Ok(cur)
    }

    fn parse_and(&mut self) -> Result<MathFormula, String> {
        let mut cur = self.parse_atom_formula()?;
        while self.eat(&MTok::And) {
            let r = self.parse_atom_formula()?;
            cur = MathFormula::And(Box::new(cur), Box::new(r));
        }
        Ok(cur)
    }

    fn parse_atom_formula(&mut self) -> Result<MathFormula, String> {
        if self.eat(&MTok::Not) {
            return Ok(MathFormula::Not(Box::new(self.parse_atom_formula()?)));
        }
        let save = self.pos;
        if self.eat(&MTok::LParen) {
            if let Ok(f) = self.parse_formula() {
                if self.eat(&MTok::RParen) && !matches!(self.peek(), Some(MTok::Rel(_))) {
                    return Ok(f);
                }
            }
            self.pos = save;
        }
        let first = self.parse_expr()?;
        let Some(MTok::Rel(op1)) = self.peek().cloned() else {
            return Err("expected relational operator".to_string());
        };
        self.next();
        let second = self.parse_expr()?;
        if let Some(MTok::Rel(_)) = self.peek() {
            let mut links = vec![(op1, first, second.clone())];
            let mut prev = second;
            while let Some(MTok::Rel(opk)) = self.peek().cloned() {
                self.next();
                let nx = self.parse_expr()?;
                links.push((opk, prev, nx.clone()));
                prev = nx;
            }
            Ok(MathFormula::Chain(links))
        } else {
            Ok(MathFormula::Rel(op1, first, second))
        }
    }

    fn parse_expr(&mut self) -> Result<MathExpr, String> {
        let lhs = self.parse_set_op()?;
        if self.eat(&MTok::Arrow) {
            let rhs = self.parse_expr()?;
            Ok(MathExpr::Bin(BinOp::Arrow, Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_set_op(&mut self) -> Result<MathExpr, String> {
        let mut cur = self.parse_add()?;
        loop {
            let op = match self.peek() {
                Some(MTok::Union) => BinOp::Union,
                Some(MTok::Inter) => BinOp::Inter,
                Some(MTok::Setminus) => BinOp::Diff,
                Some(MTok::Triangle) => BinOp::SymDiff,
                _ => break,
            };
            self.next();
            let rhs = self.parse_add()?;
            cur = MathExpr::Bin(op, Box::new(cur), Box::new(rhs));
        }
        Ok(cur)
    }

    fn parse_add(&mut self) -> Result<MathExpr, String> {
        let mut cur = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                Some(MTok::Plus) => BinOp::Add,
                Some(MTok::Minus) => BinOp::Sub,
                _ => break,
            };
            self.next();
            let rhs = self.parse_mul()?;
            cur = MathExpr::Bin(op, Box::new(cur), Box::new(rhs));
        }
        Ok(cur)
    }

    fn parse_mul(&mut self) -> Result<MathExpr, String> {
        let mut cur = self.parse_unary()?;
        loop {
            let op = match self.peek() {
                Some(MTok::Star) => BinOp::Mul,
                Some(MTok::Slash) => BinOp::Div,
                _ => break,
            };
            self.next();
            let rhs = self.parse_unary()?;
            cur = MathExpr::Bin(op, Box::new(cur), Box::new(rhs));
        }
        Ok(cur)
    }

    fn parse_unary(&mut self) -> Result<MathExpr, String> {
        if self.eat(&MTok::Minus) {
            return Ok(MathExpr::Neg(Box::new(self.parse_unary()?)));
        }
        if self.eat(&MTok::Sqrt) {
            let arg = if self.eat(&MTok::LBrace) {
                let e = self.parse_expr()?;
                self.expect(&MTok::RBrace)?;
                e
            } else if self.eat(&MTok::LParen) {
                let e = self.parse_expr()?;
                self.expect(&MTok::RParen)?;
                e
            } else {
                self.parse_postfix()?
            };
            return Ok(MathExpr::Sqrt(Box::new(arg)));
        }
        if self.eat(&MTok::Sum) {
            self.expect(&MTok::Underscore)?;
            self.expect(&MTok::LBrace)?;
            let Some(MTok::Ident(var)) = self.next() else {
                return Err("expected summation index variable".to_string());
            };
            self.expect(&MTok::Rel(RelOp::Eq))?;
            let lower = self.parse_expr()?;
            self.expect(&MTok::RBrace)?;
            self.expect(&MTok::Caret)?;
            let upper = if self.eat(&MTok::LBrace) {
                let u = self.parse_expr()?;
                self.expect(&MTok::RBrace)?;
                u
            } else {
                self.parse_atom()?
            };
            let body = self.parse_unary()?;
            return Ok(MathExpr::Sum {
                var,
                lower: Box::new(lower),
                upper: Box::new(upper),
                body: Box::new(body),
            });
        }
        if self.eat(&MTok::Cases) {
            self.expect(&MTok::LBrace)?;
            let mut branches = Vec::new();
            loop {
                let val = self.parse_expr()?;
                self.eat(&MTok::Comma);
                let cond = if self.eat(&MTok::IfWord) {
                    Some(self.parse_formula()?)
                } else {
                    None
                };
                branches.push((val, cond));
                if !self.eat(&MTok::Semi) {
                    break;
                }
                if self.peek() == Some(&MTok::RBrace) {
                    break;
                }
            }
            self.expect(&MTok::RBrace)?;
            return Ok(MathExpr::Cases(branches));
        }
        self.parse_pow()
    }

    fn parse_pow(&mut self) -> Result<MathExpr, String> {
        let base = self.parse_postfix()?;
        if self.eat(&MTok::Caret) {
            let exp = if self.eat(&MTok::LBrace) {
                let e = self.parse_expr()?;
                self.expect(&MTok::RBrace)?;
                e
            } else {
                self.parse_atom()?
            };
            if let MathExpr::RealLine = base {
                return Ok(MathExpr::RealSpace {
                    dim: Box::new(exp),
                    metric_tag: None,
                });
            }
            Ok(MathExpr::Bin(BinOp::Pow, Box::new(base), Box::new(exp)))
        } else {
            Ok(base)
        }
    }

    fn parse_postfix(&mut self) -> Result<MathExpr, String> {
        let mut cur = self.parse_atom()?;
        loop {
            if self.eat(&MTok::Underscore) {
                let sub = if self.eat(&MTok::LBrace) {
                    let e = self.parse_expr()?;
                    self.expect(&MTok::RBrace)?;
                    e
                } else {
                    self.parse_atom()?
                };
                if cur == MathExpr::RealLine && self.eat(&MTok::Caret) {
                    let dim = if self.eat(&MTok::LBrace) {
                        let d = self.parse_expr()?;
                        self.expect(&MTok::RBrace)?;
                        d
                    } else {
                        self.parse_atom()?
                    };
                    let tag = match sub {
                        MathExpr::Number(k) => k.to_string(),
                        MathExpr::Ident(s) => s,
                        other => format!("{other:?}"),
                    };
                    cur = MathExpr::RealSpace {
                        dim: Box::new(dim),
                        metric_tag: Some(tag),
                    };
                    continue;
                }
                cur = MathExpr::Subscript(Box::new(cur), Box::new(sub));
            } else if self.eat(&MTok::LParen) {
                let fn_name = match &cur {
                    MathExpr::Ident(s) => s.clone(),
                    MathExpr::Subscript(base, sub) => match (&**base, &**sub) {
                        (MathExpr::Ident(b), MathExpr::Number(k)) => format!("{b}_{k}"),
                        (MathExpr::Ident(b), MathExpr::Ident(k)) => format!("{b}_{k}"),
                        _ => return Err("unsupported subscripted function head".to_string()),
                    },
                    _ => return Err("function call requires identifier head".to_string()),
                };
                let mut args = Vec::new();
                if !self.eat(&MTok::RParen) {
                    loop {
                        args.push(self.parse_expr()?);
                        if !self.eat(&MTok::Comma) {
                            break;
                        }
                    }
                    self.expect(&MTok::RParen)?;
                }
                cur = MathExpr::App(fn_name, args);
            } else {
                break;
            }
        }
        Ok(cur)
    }

    fn parse_atom(&mut self) -> Result<MathExpr, String> {
        match self.next() {
            Some(MTok::Ident(s)) => Ok(MathExpr::Ident(s)),
            Some(MTok::Num(n)) => Ok(MathExpr::Number(n)),
            Some(MTok::EmptySet) => Ok(MathExpr::EmptySet),
            Some(MTok::RealSym) => Ok(MathExpr::RealLine),
            Some(MTok::Pipe) => {
                let inner = self.parse_expr()?;
                self.expect(&MTok::Pipe)?;
                Ok(MathExpr::Abs(Box::new(inner)))
            }
            Some(MTok::LParen) => {
                let first = self.parse_expr()?;
                if self.eat(&MTok::Comma) {
                    if self.eat(&MTok::Ellipsis) {
                        self.expect(&MTok::Comma)?;
                        let last = self.parse_expr()?;
                        self.expect(&MTok::RParen)?;
                        return Ok(MathExpr::EllipsisTuple {
                            first: Box::new(first),
                            last: Box::new(last),
                        });
                    }
                    let mut items = vec![first];
                    loop {
                        if self.eat(&MTok::Ellipsis) {
                            self.expect(&MTok::Comma)?;
                            let last = self.parse_expr()?;
                            self.expect(&MTok::RParen)?;
                            return Ok(MathExpr::EllipsisTuple {
                                first: Box::new(items.remove(0)),
                                last: Box::new(last),
                            });
                        }
                        items.push(self.parse_expr()?);
                        if !self.eat(&MTok::Comma) {
                            break;
                        }
                    }
                    self.expect(&MTok::RParen)?;
                    Ok(MathExpr::Tuple(items))
                } else {
                    self.expect(&MTok::RParen)?;
                    Ok(first)
                }
            }
            Some(MTok::LBrace) => {
                // Set comprehension `{ x ∈ X | P }` or `{ x | P }`
                let Some(MTok::Ident(var)) = self.next() else {
                    return Err("expected bound variable in set comprehension".to_string());
                };
                let domain = if self.eat(&MTok::Rel(RelOp::Mem)) {
                    Some(Box::new(self.parse_expr()?))
                } else {
                    None
                };
                self.expect(&MTok::Pipe)?;
                let pred = self.parse_formula()?;
                self.expect(&MTok::RBrace)?;
                Ok(MathExpr::SetComp {
                    var,
                    domain,
                    pred: Box::new(pred),
                })
            }
            other => Err(format!("unexpected token in math atom: {other:?}")),
        }
    }
}

pub fn parse_math_span(raw: &str) -> Result<MathNode, String> {
    let toks = lex_math(raw)?;
    let mut p = MParser { toks, pos: 0 };
    p.parse_span()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_kf_page54_and_page55_formulas() {
        // Tuple `(X, ρ)`
        let n1 = parse_math_span("(X, \\rho)").unwrap();
        assert_eq!(
            n1,
            MathNode::Expr(MathExpr::Tuple(vec![
                MathExpr::Ident("X".into()),
                MathExpr::Ident("ρ".into())
            ]))
        );

        // Triangle inequality `ρ(x, z) ⩽ ρ(x, y) + ρ(y, z)`
        let n2 = parse_math_span("ρ(x, z) ⩽ ρ(x, y) + ρ(y, z)").unwrap();
        assert!(matches!(n2, MathNode::Formula(MathFormula::Rel(RelOp::Le, _, _))));

        // Euclidean distance on p. 55 eq. (1): `\rho(x, y) = \sqrt{\sum_{k=1}^{n} (y_k - x_k)^2}`
        let n3 = parse_math_span("\\rho(x, y) = \\sqrt{\\sum_{k=1}^{n} (y_k - x_k)^2}").unwrap();
        if let MathNode::Formula(MathFormula::Rel(RelOp::Eq, _, MathExpr::Sqrt(inner))) = n3 {
            assert!(matches!(*inner, MathExpr::Sum { .. }));
        } else {
            panic!("expected Euclidean sum under sqrt");
        }

        // Discrete metric piecewise cases on p. 55:
        let n4 = parse_math_span("\\rho(x, y) = \\cases{ 0, если x = y ; 1, если x \\neq y }").unwrap();
        assert!(matches!(
            n4,
            MathNode::Formula(MathFormula::Rel(RelOp::Eq, _, MathExpr::Cases(_)))
        ));

        // Set distributivity on p. 18 eq. (1): `(A \cup B) \cap C = (A \cap C) \cup (B \cap C)`
        let n5 = parse_math_span("(A \\cup B) \\cap C = (A \\cap C) \\cup (B \\cap C)").unwrap();
        assert!(matches!(n5, MathNode::Formula(MathFormula::Rel(RelOp::Eq, _, _))));
    }
}
