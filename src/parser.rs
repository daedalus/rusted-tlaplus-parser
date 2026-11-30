//! Recursive-descent / Pratt parser for TLA+.
//!
//! * Operator precedence follows Lamport's *ranges*: overlapping ranges are a
//!   syntax error unless a left-associative operator is chained with itself.
//! * Conjunction/disjunction lists are alignment sensitive: a bullet `/\` or
//!   `\/` in operand position opens a list at its column, and any token at or
//!   left of that column ends the current item.
use crate::ast::*;
use crate::lexer::{tokenize, Tok, Token};
use crate::ops;
use std::fmt;

#[derive(Debug, Clone, PartialEq)]
pub struct ParseError {
    pub message: String,
    pub line: usize,
    /// 1-based column.
    pub col: usize,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}:{}: {}", self.line, self.col, self.message)
    }
}
impl std::error::Error for ParseError {}

pub type PResult<T> = Result<T, ParseError>;

struct Ctx {
    name: String,
    lo: u8,
    hi: u8,
    left_assoc: Option<&'static str>,
}

enum Cmp {
    Consume,
    Stop,
}

pub struct Parser {
    toks: Vec<Token>,
    pos: usize,
    jstack: Vec<usize>,
}

fn describe(t: &Tok) -> String {
    match t {
        Tok::Ident(n) => format!("identifier `{n}`"),
        Tok::Number(n) => format!("number `{n}`"),
        Tok::Str(_) => "a string".into(),
        Tok::Kw(k) => format!("`{k}`"),
        Tok::Sym(s) => format!("`{s}`"),
        Tok::Sep => "`----`".into(),
        Tok::End => "`====`".into(),
        Tok::Error(m) => m.clone(),
        Tok::Eof => "end of input".into(),
    }
}

impl Parser {
    pub fn new(toks: Vec<Token>) -> Self {
        Parser { toks, pos: 0, jstack: Vec::new() }
    }

    // ---------- token helpers ----------
    fn cur(&self) -> &Token {
        &self.toks[self.pos.min(self.toks.len() - 1)]
    }
    fn tok(&self) -> &Tok {
        &self.cur().tok
    }
    fn tok_at(&self, n: usize) -> &Tok {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)].tok
    }
    fn advance(&mut self) {
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
    }
    fn is_sym(&self, s: &str) -> bool {
        matches!(self.tok(), Tok::Sym(x) if x == s)
    }
    fn is_sym_at(&self, n: usize, s: &str) -> bool {
        matches!(self.tok_at(n), Tok::Sym(x) if x == s)
    }
    fn is_kw(&self, k: &str) -> bool {
        matches!(self.tok(), Tok::Kw(x) if *x == k)
    }
    fn is_ident_at(&self, n: usize) -> bool {
        matches!(self.tok_at(n), Tok::Ident(_))
    }
    fn is_field_at(&self, n: usize) -> bool {
        matches!(self.tok_at(n), Tok::Ident(_))
    }
    /// Subscript after `]_` / `>>_`: any primary except a number or string literal.
    fn parse_subscript_primary(&mut self) -> PResult<Expr> {
        if matches!(self.tok(), Tok::Number(_) | Tok::Str(_)) {
            return self.expected("a subscript (identifier, tuple, set, record or parenthesised expression)");
        }
        self.parse_primary()
    }
    /// Name following `!` in an instance-qualified reference: `A!B`, `A!1`, `A!+`, `A!:`.
    fn is_qual_name_at(&self, n: usize) -> bool {
        match self.tok_at(n) {
            Tok::Ident(_) | Tok::Number(_) => true,
            Tok::Sym(s) => {
                s == ":" || ops::infix(s).is_some() || ops::prefix(s).is_some() || ops::postfix(s).is_some()
            }
            _ => false,
        }
    }
    fn take_name(&mut self) -> PResult<String> {
        match self.tok().clone() {
            Tok::Ident(n) | Tok::Number(n) | Tok::Sym(n) => {
                self.advance();
                Ok(n)
            }
            _ => self.expected("a name"),
        }
    }
    fn error_here(&self, message: String) -> ParseError {
        let t = self.cur();
        ParseError { message, line: t.line, col: t.col + 1 }
    }
    fn expected<T>(&self, what: &str) -> PResult<T> {
        Err(self.error_here(match self.tok() {
            Tok::Error(m) => m.clone(),
            t => format!("expected {what}, found {}", describe(t)),
        }))
    }
    fn expect_sym(&mut self, s: &str) -> PResult<()> {
        if self.is_sym(s) {
            self.advance();
            Ok(())
        } else {
            self.expected(&format!("`{s}`"))
        }
    }
    fn expect_kw(&mut self, k: &str) -> PResult<()> {
        if self.is_kw(k) {
            self.advance();
            Ok(())
        } else {
            self.expected(&format!("`{k}`"))
        }
    }
    fn expect_ident(&mut self) -> PResult<String> {
        if let Tok::Ident(n) = self.tok().clone() {
            self.advance();
            Ok(n)
        } else {
            self.expected("an identifier")
        }
    }
    /// True when the current token lies at or left of the innermost bullet column.
    fn at_boundary(&self) -> bool {
        matches!(self.jstack.last(), Some(&c) if self.cur().col <= c)
    }
    fn attempt<T>(&mut self, f: impl FnOnce(&mut Self) -> PResult<T>) -> Option<T> {
        let (pos, jl) = (self.pos, self.jstack.len());
        match f(self) {
            Ok(v) => Some(v),
            Err(_) => {
                self.pos = pos;
                self.jstack.truncate(jl);
                None
            }
        }
    }

    // ---------- expressions ----------
    pub fn parse_expr(&mut self) -> PResult<Expr> {
        self.parse_bp(None)
    }

    fn compare(&self, ctx: Option<&Ctx>, lex: &str, info: &ops::OpInfo) -> PResult<Cmp> {
        let Some(c) = ctx else { return Ok(Cmp::Consume) };
        if info.lo > c.hi {
            Ok(Cmp::Consume)
        } else if info.hi < c.lo {
            Ok(Cmp::Stop)
        } else if info.assoc && c.left_assoc == Some(info.canon) {
            Ok(Cmp::Stop)
        } else {
            Err(self.error_here(format!("precedence conflict between `{}` and `{lex}`; add parentheses", c.name)))
        }
    }

    fn parse_bp(&mut self, ctx: Option<&Ctx>) -> PResult<Expr> {
        let mut left = self.parse_operand(ctx)?;
        loop {
            if self.at_boundary() || self.at_step_header() {
                break;
            }
            let lex = match self.tok() {
                Tok::Sym(s) => s.clone(),
                _ => break,
            };
            if let Some(info) = ops::postfix(&lex) {
                match self.compare(ctx, &lex, &info)? {
                    Cmp::Consume => {
                        self.advance();
                        left = Expr::Postfix { op: lex, arg: Box::new(left) };
                        continue;
                    }
                    Cmp::Stop => break,
                }
            }
            if let Some(info) = ops::infix(&lex) {
                match self.compare(ctx, &lex, &info)? {
                    Cmp::Consume => {
                        self.advance();
                        let c = Ctx {
                            name: lex.clone(),
                            lo: info.lo,
                            hi: info.hi,
                            left_assoc: if info.assoc { Some(info.canon) } else { None },
                        };
                        let right = self.parse_bp(Some(&c))?;
                        left = Expr::Infix { op: lex, lhs: Box::new(left), rhs: Box::new(right) };
                        continue;
                    }
                    Cmp::Stop => break,
                }
            }
            break;
        }
        Ok(left)
    }

    fn parse_operand(&mut self, ctx: Option<&Ctx>) -> PResult<Expr> {
        // Inside a junction-list item every token must lie right of the bullet column.
        if self.at_boundary() && !matches!(self.tok(), Tok::Eof) {
            return Err(self.error_here("expected an expression to the right of the junction bullet".into()));
        }
        let lex = match self.tok() {
            Tok::Sym(s) => Some(s.clone()),
            Tok::Kw(k) => Some((*k).to_string()),
            _ => None,
        };
        if let Some(lex) = lex {
            if let Some(info) = ops::prefix(&lex) {
                // SANY: a high-precedence prefix operator (unary minus) cannot be the right
                // operand of a tighter infix operator, e.g. `x * -y`.
                if let Some(c) = ctx {
                    if info.lo >= 12 && c.lo > info.hi {
                        return Err(self.error_here(format!(
                            "precedence conflict between `{}` and `{lex}`; add parentheses",
                            c.name
                        )));
                    }
                }
                self.advance();
                let c = Ctx { name: lex.clone(), lo: info.lo, hi: info.hi, left_assoc: None };
                let arg = self.parse_bp(Some(&c))?;
                return Ok(Expr::Prefix { op: lex, arg: Box::new(arg) });
            }
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> PResult<Expr> {
        let mut e = self.parse_atom()?;
        loop {
            if self.at_boundary() {
                break;
            }
            if self.is_sym("[") {
                self.advance();
                let mut args = vec![self.parse_expr()?];
                while self.is_sym(",") {
                    self.advance();
                    args.push(self.parse_expr()?);
                }
                self.expect_sym("]")?;
                e = Expr::FnApply { f: Box::new(e), args };
            } else if self.is_sym(".") && self.is_field_at(1) {
                self.advance();
                let name = self.take_name()?;
                e = Expr::Field { base: Box::new(e), name };
            } else {
                break;
            }
        }
        Ok(e)
    }

    fn parse_atom(&mut self) -> PResult<Expr> {
        let t = self.tok().clone();
        match t {
            Tok::Number(n) => {
                self.advance();
                // SANY reads `1 . 2` (with optional blanks) as the decimal 1.2.
                let digits = |t: &str| !t.is_empty() && t.chars().all(|c| c.is_ascii_digit());
                if digits(&n) && self.is_sym(".") {
                    if let Tok::Number(m) = self.tok_at(1).clone() {
                        if digits(&m) {
                            self.advance();
                            self.advance();
                            return Ok(Expr::Number(format!("{n}.{m}")));
                        }
                    }
                }
                Ok(Expr::Number(n))
            }
            Tok::Str(s) => {
                self.advance();
                Ok(Expr::Str(s))
            }
            Tok::Ident(_) => self.parse_name_ref(true),
            Tok::Kw(k) => match k {
                "IF" => self.parse_if(),
                "CASE" => self.parse_case(),
                "LET" => self.parse_let(),
                "CHOOSE" => self.parse_choose(),
                "WF_" | "SF_" => self.parse_fair(),
                _ => self.expected("an expression"),
            },
            Tok::Sym(s) => match s.as_str() {
                "(" => {
                    self.advance();
                    let e = self.parse_expr()?;
                    self.expect_sym(")")?;
                    Ok(Expr::Paren(Box::new(e)))
                }
                "<<" => self.parse_tuple_or_angle(),
                "{" => self.parse_set(),
                "[" => self.parse_bracket(),
                "@" => {
                    self.advance();
                    Ok(Expr::At)
                }
                "\\A" | "\\E" | "\\AA" | "\\EE" => self.parse_quant(&s),
                _ if ops::infix(&s).map_or(false, |i| i.canon == "/\\" || i.canon == "\\/") => {
                    self.parse_junction()
                }
                _ => self.expected("an expression"),
            },
            _ => self.expected("an expression"),
        }
    }

    /// Operator argument: an expression or `LAMBDA a, b : body` (only allowed here).
    fn parse_arg(&mut self) -> PResult<Expr> {
        if !self.is_kw("LAMBDA") {
            return self.parse_expr();
        }
        self.advance();
        let mut params = vec![self.expect_ident()?];
        while self.is_sym(",") {
            self.advance();
            params.push(self.expect_ident()?);
        }
        self.expect_sym(":")?;
        let body = self.parse_expr()?;
        Ok(Expr::Lambda { params, body: Box::new(body) })
    }

    fn parse_args(&mut self) -> PResult<Vec<Expr>> {
        self.expect_sym("(")?;
        let mut v = vec![self.parse_arg()?];
        while self.is_sym(",") {
            self.advance();
            v.push(self.parse_arg()?);
        }
        self.expect_sym(")")?;
        Ok(v)
    }

    fn parse_name_ref(&mut self, allow_args: bool) -> PResult<Expr> {
        let mut segs: Vec<Segment> = Vec::new();
        loop {
            let name = if segs.is_empty() { self.expect_ident()? } else { self.take_name()? };
            let args = if allow_args && self.is_sym("(") && !self.at_boundary() {
                Some(self.parse_args()?)
            } else {
                None
            };
            segs.push(Segment { name, args });
            if self.is_sym("!") && self.is_qual_name_at(1) && !self.at_boundary() {
                self.advance();
            } else {
                break;
            }
        }
        if segs.len() == 1 {
            let s = segs.pop().unwrap();
            Ok(match s.args {
                None => Expr::Ident(s.name),
                Some(args) => Expr::Apply { name: s.name, args },
            })
        } else {
            Ok(Expr::Qualified(segs))
        }
    }

    fn parse_junction(&mut self) -> PResult<Expr> {
        let first = self.cur().clone();
        let canon = match &first.tok {
            Tok::Sym(s) => ops::infix(s).unwrap().canon,
            _ => unreachable!(),
        };
        let kind = if canon == "/\\" { Junction::And } else { Junction::Or };
        let col = first.col;
        let mut items = Vec::new();
        loop {
            self.advance(); // the bullet
            self.jstack.push(col);
            let item = self.parse_expr();
            self.jstack.pop();
            items.push(item?);
            let t = self.cur();
            let same = t.col == col
                && matches!(&t.tok, Tok::Sym(s) if ops::infix(s).map(|i| i.canon) == Some(canon));
            if !same {
                break;
            }
        }
        Ok(Expr::Junction { kind, items })
    }

    fn parse_tuple_or_angle(&mut self) -> PResult<Expr> {
        self.expect_sym("<<")?;
        if self.is_sym(">>") {
            self.advance();
            return Ok(Expr::Tuple(vec![]));
        }
        let mut items = vec![self.parse_expr()?];
        while self.is_sym(",") {
            self.advance();
            items.push(self.parse_expr()?);
        }
        if self.is_sym(">>") {
            self.advance();
            Ok(Expr::Tuple(items))
        } else if self.is_sym(">>_") {
            self.advance();
            let sub = self.parse_subscript_primary()?;
            Ok(Expr::AngleAction { actions: items, sub: Box::new(sub) })
        } else {
            self.expected("`,` or `>>`")
        }
    }

    fn parse_bound_name(&mut self) -> PResult<BoundName> {
        if self.is_sym("<<") {
            self.advance();
            let mut v = vec![self.expect_ident()?];
            while self.is_sym(",") {
                self.advance();
                v.push(self.expect_ident()?);
            }
            self.expect_sym(">>")?;
            Ok(BoundName::Tuple(v))
        } else {
            Ok(BoundName::Id(self.expect_ident()?))
        }
    }

    fn parse_qbounds(&mut self, require_domain: bool) -> PResult<Vec<QBound>> {
        let mut out = Vec::new();
        loop {
            let mut names = vec![self.parse_bound_name()?];
            while self.is_sym(",") && (self.is_ident_at(1) || self.is_sym_at(1, "<<")) {
                self.advance();
                names.push(self.parse_bound_name()?);
            }
            let domain = if self.is_sym("\\in") {
                self.advance();
                Some(self.parse_expr()?)
            } else if require_domain {
                return self.expected("`\\in`");
            } else {
                None
            };
            out.push(QBound { names, domain });
            if self.is_sym(",") {
                self.advance();
            } else {
                break;
            }
        }
        Ok(out)
    }

    fn parse_set(&mut self) -> PResult<Expr> {
        self.expect_sym("{")?;
        if self.is_sym("}") {
            self.advance();
            return Ok(Expr::SetEnum(vec![]));
        }
        let head = self.attempt(|p| {
            let name = p.parse_bound_name()?;
            p.expect_sym("\\in")?;
            let dom = p.parse_expr()?;
            p.expect_sym(":")?;
            Ok((name, dom))
        });
        if let Some((name, domain)) = head {
            let pred = self.parse_expr()?;
            self.expect_sym("}")?;
            return Ok(Expr::SetFilter { name, domain: Box::new(domain), pred: Box::new(pred) });
        }
        let first = self.parse_expr()?;
        if self.is_sym(":") {
            self.advance();
            let bounds = self.parse_qbounds(true)?;
            self.expect_sym("}")?;
            return Ok(Expr::SetMap { expr: Box::new(first), bounds });
        }
        let mut items = vec![first];
        while self.is_sym(",") {
            self.advance();
            items.push(self.parse_expr()?);
        }
        self.expect_sym("}")?;
        Ok(Expr::SetEnum(items))
    }

    fn parse_fields(&mut self, sep: &str) -> PResult<Vec<(String, Expr)>> {
        let mut v = Vec::new();
        loop {
            let n = self.expect_ident()?;
            self.expect_sym(sep)?;
            v.push((n, self.parse_expr()?));
            if self.is_sym(",") {
                self.advance();
            } else {
                break;
            }
        }
        self.expect_sym("]")?;
        Ok(v)
    }

    fn parse_bracket(&mut self) -> PResult<Expr> {
        self.expect_sym("[")?;
        if self.is_ident_at(0) && self.is_sym_at(1, "|->") {
            return Ok(Expr::Record(self.parse_fields("|->")?));
        }
        if self.is_ident_at(0) && self.is_sym_at(1, ":") {
            return Ok(Expr::RecordSet(self.parse_fields(":")?));
        }
        let head = self.attempt(|p| {
            let b = p.parse_qbounds(true)?;
            p.expect_sym("|->")?;
            Ok(b)
        });
        if let Some(bounds) = head {
            let body = self.parse_expr()?;
            self.expect_sym("]")?;
            return Ok(Expr::FnCons { bounds, body: Box::new(body) });
        }
        let e = self.parse_expr()?;
        if self.is_sym("->") {
            self.advance();
            let range = self.parse_expr()?;
            self.expect_sym("]")?;
            Ok(Expr::FnSet { dom: Box::new(e), range: Box::new(range) })
        } else if self.is_kw("EXCEPT") {
            self.advance();
            self.parse_except(e)
        } else if self.is_sym("]_") {
            self.advance();
            let sub = self.parse_subscript_primary()?;
            Ok(Expr::BoxAction { action: Box::new(e), sub: Box::new(sub) })
        } else if self.is_sym("]") {
            self.advance();
            Ok(Expr::Bracket(Box::new(e)))
        } else {
            self.expected("`->`, `EXCEPT`, `]` or `]_`")
        }
    }

    fn parse_except(&mut self, base: Expr) -> PResult<Expr> {
        let mut updates = Vec::new();
        loop {
            self.expect_sym("!")?;
            let mut path = Vec::new();
            loop {
                if self.is_sym(".") {
                    self.advance();
                    path.push(PathElem::Field(self.expect_ident()?));
                } else if self.is_sym("[") {
                    self.advance();
                    let mut a = vec![self.parse_expr()?];
                    while self.is_sym(",") {
                        self.advance();
                        a.push(self.parse_expr()?);
                    }
                    self.expect_sym("]")?;
                    path.push(PathElem::Index(a));
                } else {
                    break;
                }
            }
            if path.is_empty() {
                return self.expected("`.field` or `[index]` after `!`");
            }
            self.expect_sym("=")?;
            updates.push((path, self.parse_expr()?));
            if self.is_sym(",") {
                self.advance();
            } else {
                break;
            }
        }
        self.expect_sym("]")?;
        Ok(Expr::Except { base: Box::new(base), updates })
    }

    fn parse_quant(&mut self, sym: &str) -> PResult<Expr> {
        self.advance();
        let q = match sym {
            "\\A" => Quant::Forall,
            "\\E" => Quant::Exists,
            "\\AA" => Quant::TForall,
            _ => Quant::TExists,
        };
        let bounds = self.parse_qbounds(false)?;
        let bounded = bounds.iter().filter(|b| b.domain.is_some()).count();
        if bounded != 0 && bounded != bounds.len() {
            return Err(self.error_here("cannot mix bounded and unbounded variables in one quantifier".into()));
        }
        if matches!(q, Quant::TForall | Quant::TExists) && bounded != 0 {
            return Err(self.error_here("temporal quantifiers cannot be bounded".into()));
        }
        self.expect_sym(":")?;
        let body = self.parse_expr()?;
        Ok(Expr::Quant { q, bounds, body: Box::new(body) })
    }

    fn parse_choose(&mut self) -> PResult<Expr> {
        self.expect_kw("CHOOSE")?;
        let name = self.parse_bound_name()?;
        let domain = if self.is_sym("\\in") {
            self.advance();
            Some(Box::new(self.parse_expr()?))
        } else {
            None
        };
        self.expect_sym(":")?;
        let body = self.parse_expr()?;
        Ok(Expr::Choose { name, domain, body: Box::new(body) })
    }

    fn parse_fair(&mut self) -> PResult<Expr> {
        let kind = if self.is_kw("WF_") { Fair::Weak } else { Fair::Strong };
        self.advance();
        let (sub, action) = if matches!(self.tok(), Tok::Ident(_)) {
            let base = self.parse_name_ref(false)?;
            let args = self.parse_args()?;
            if self.is_sym("(") && !self.at_boundary() {
                // WF_f(x)(A): the subscript is an application
                let sub = match base {
                    Expr::Ident(name) => Expr::Apply { name, args },
                    Expr::Qualified(mut segs) => {
                        segs.last_mut().unwrap().args = Some(args);
                        Expr::Qualified(segs)
                    }
                    other => other,
                };
                self.advance();
                let a = self.parse_expr()?;
                self.expect_sym(")")?;
                (sub, a)
            } else if args.len() == 1 {
                (base, args.into_iter().next().unwrap())
            } else {
                return Err(self.error_here("expected a single action in parentheses".into()));
            }
        } else {
            let sub = if self.is_sym("<<") {
                self.parse_tuple_or_angle()?
            } else if self.is_sym("(") {
                self.advance();
                let e = self.parse_expr()?;
                self.expect_sym(")")?;
                Expr::Paren(Box::new(e))
            } else {
                return self.expected("a subscript (identifier, tuple, or parenthesised expression)");
            };
            self.expect_sym("(")?;
            let a = self.parse_expr()?;
            self.expect_sym(")")?;
            (sub, a)
        };
        Ok(Expr::FairCond { kind, sub: Box::new(sub), action: Box::new(action) })
    }

    fn parse_if(&mut self) -> PResult<Expr> {
        self.expect_kw("IF")?;
        let cond = self.parse_expr()?;
        self.expect_kw("THEN")?;
        let t = self.parse_expr()?;
        self.expect_kw("ELSE")?;
        let e = self.parse_expr()?;
        Ok(Expr::If { cond: Box::new(cond), then_branch: Box::new(t), else_branch: Box::new(e) })
    }

    fn parse_case(&mut self) -> PResult<Expr> {
        self.expect_kw("CASE")?;
        let mut arms = Vec::new();
        loop {
            if self.is_kw("OTHER") {
                if arms.is_empty() {
                    return Err(self.error_here("`OTHER` cannot be the first CASE arm".into()));
                }
                self.advance();
                self.expect_sym("->")?;
                arms.push(CaseArm { guard: None, body: self.parse_expr()? });
                break;
            }
            let g = self.parse_expr()?;
            self.expect_sym("->")?;
            arms.push(CaseArm { guard: Some(g), body: self.parse_expr()? });
            if self.is_sym("[]") {
                self.advance();
            } else {
                break;
            }
        }
        Ok(Expr::Case { arms })
    }

    fn parse_let(&mut self) -> PResult<Expr> {
        self.expect_kw("LET")?;
        let mut defs = Vec::new();
        while !self.is_kw("IN") {
            if self.is_kw("RECURSIVE") {
                self.advance();
                defs.push(Unit::Recursive(self.parse_decl_list()?));
            } else if self.is_kw("LOCAL") {
                self.advance();
                defs.push(self.parse_definition(true)?);
            } else {
                defs.push(self.parse_definition(false)?);
            }
        }
        if defs.is_empty() {
            return self.expected("a definition");
        }
        self.expect_kw("IN")?;
        let body = self.parse_expr()?;
        Ok(Expr::Let { defs, body: Box::new(body) })
    }

    // ---------- declarations & definitions ----------
    fn parse_arity(&mut self) -> PResult<usize> {
        self.expect_sym("(")?;
        let mut n = 0;
        loop {
            self.expect_sym("_")?;
            n += 1;
            if self.is_sym(",") {
                self.advance();
            } else {
                break;
            }
        }
        self.expect_sym(")")?;
        Ok(n)
    }

    fn plain(name: String) -> OpDecl {
        OpDecl { name, arity: 0, fixity: Fixity::Plain }
    }

    fn expect_op_symbol(&mut self) -> PResult<String> {
        if let Tok::Sym(s) = self.tok().clone() {
            self.advance();
            Ok(s)
        } else {
            self.expected("an operator symbol")
        }
    }

    /// A prefix-operator symbol usable in a declaration/definition (`-` must be written `-.`).
    fn prefix_decl_lex(&self) -> Option<String> {
        match self.tok() {
            Tok::Sym(s) if (ops::prefix(s).is_some() && s != "-") || s == "-." => Some(s.clone()),
            Tok::Kw(k) if ops::prefix(k).is_some() => Some((*k).to_string()),
            _ => None,
        }
    }

    fn parse_one_decl(&mut self) -> PResult<OpDecl> {
        if self.is_sym("_") {
            self.advance();
            let op = self.expect_op_symbol()?;
            if self.is_sym("_") {
                self.advance();
                return Ok(OpDecl { name: op, arity: 2, fixity: Fixity::Infix });
            }
            return Ok(OpDecl { name: op, arity: 1, fixity: Fixity::Postfix });
        }
        if let Some(op) = self.prefix_decl_lex() {
            if self.is_sym_at(1, "_") {
                self.advance();
                self.advance();
                return Ok(OpDecl { name: op, arity: 1, fixity: Fixity::Prefix });
            }
        }
        let name = self.expect_ident()?;
        let arity = if self.is_sym("(") { self.parse_arity()? } else { 0 };
        Ok(OpDecl { name, arity, fixity: Fixity::Plain })
    }

    fn parse_decl_list(&mut self) -> PResult<Vec<OpDecl>> {
        let mut v = vec![self.parse_one_decl()?];
        while self.is_sym(",") {
            self.advance();
            v.push(self.parse_one_decl()?);
        }
        Ok(v)
    }

    fn parse_params(&mut self) -> PResult<Vec<OpDecl>> {
        self.expect_sym("(")?;
        let mut v = vec![self.parse_one_decl()?];
        while self.is_sym(",") {
            self.advance();
            v.push(self.parse_one_decl()?);
        }
        self.expect_sym(")")?;
        Ok(v)
    }

    fn starts_unit(&self) -> bool {
        matches!(self.tok(), Tok::End | Tok::Eof | Tok::Sep)
            || matches!(self.tok(), Tok::Kw(k) if matches!(*k,
                "CONSTANT" | "CONSTANTS" | "VARIABLE" | "VARIABLES" | "ASSUME" | "ASSUMPTION" | "AXIOM"
                | "THEOREM" | "LEMMA" | "PROPOSITION" | "COROLLARY" | "LOCAL" | "INSTANCE" | "RECURSIVE"
                | "USE" | "HIDE"))
            || (self.is_ident_at(0) && self.is_sym_at(1, "=="))
    }

    fn parse_subst_rhs(&mut self) -> PResult<Expr> {
        if let Tok::Sym(s) = self.tok().clone() {
            let infix_only = ops::infix(&s).is_some() && ops::prefix(&s).is_none();
            let ambiguous = ops::prefix(&s).is_some() && ops::infix(&s).is_some();
            let next_ends = self.is_sym_at(1, ",")
                || matches!(self.tok_at(1), Tok::End | Tok::Eof | Tok::Sep | Tok::Kw(_))
                || (self.is_ident_at(1) && self.is_sym_at(2, "=="));
            if infix_only || (ambiguous && next_ends) {
                self.advance();
                return Ok(Expr::Ident(s));
            }
        }
        self.parse_expr()
    }

    // ---------- proofs ----------
    fn at_step_header(&self) -> bool {
        self.is_sym("<")
            && match self.tok_at(1) {
                Tok::Number(_) => true,
                Tok::Sym(s) => s == "*" || s == "+",
                _ => false,
            }
            && self.is_sym_at(2, ">")
    }

    fn tok_end(&self, n: usize) -> (usize, usize) {
        let t = &self.toks[(self.pos + n).min(self.toks.len() - 1)];
        let len = match &t.tok {
            Tok::Ident(s) | Tok::Number(s) | Tok::Sym(s) => s.chars().count(),
            Tok::Kw(k) => k.len(),
            _ => 1,
        };
        (t.line, t.col + len)
    }

    fn adjacent(&self, n: usize) -> bool {
        // is token n+1 immediately after token n?
        let (l, e) = self.tok_end(n);
        let t = &self.toks[(self.pos + n + 1).min(self.toks.len() - 1)];
        t.line == l && t.col == e
    }

    /// Shape of the step header at the cursor: (level, label token count, has dot).
    fn header_shape(&self) -> (String, bool, bool) {
        let level = match self.tok_at(1) {
            Tok::Number(n) | Tok::Sym(n) => n.clone(),
            _ => String::new(),
        };
        let mut k = 2; // index of `>`
        let mut has_label = false;
        if self.adjacent(k) && matches!(self.tok_at(k + 1), Tok::Number(_) | Tok::Ident(_) | Tok::Sym(_)) {
            let lab_is_dot = self.is_sym_at(k + 1, ".");
            let lab_is_sym = matches!(self.tok_at(k + 1), Tok::Sym(_));
            if !lab_is_dot && (!lab_is_sym || self.is_sym_at(k + 1, "*")) {
                has_label = true;
                k += 1;
            }
        }
        let has_dot = self.adjacent(k) && self.is_sym_at(k + 1, ".");
        (level, has_label, has_dot)
    }

    fn parse_header(&mut self) -> PResult<(String, Option<String>)> {
        let (level, has_label, has_dot) = self.header_shape();
        self.advance(); // <
        self.advance(); // level
        self.advance(); // >
        let mut label = None;
        if has_label {
            label = Some(self.take_name()?);
        }
        if has_dot {
            self.advance();
        }
        Ok((level, label))
    }

    fn level_cmp_deeper(parent: &str, child: &str) -> bool {
        match (parent.parse::<u64>(), child.parse::<u64>()) {
            (Ok(p), Ok(c)) => c > p,
            _ => child == "+",
        }
    }

    fn parse_assertion(&mut self) -> PResult<Expr> {
        if !self.is_kw("ASSUME") {
            return self.parse_expr();
        }
        self.advance();
        let mut assumes = vec![self.parse_assume_item()?];
        while self.is_sym(",") {
            self.advance();
            assumes.push(self.parse_assume_item()?);
        }
        self.expect_kw("PROVE")?;
        let goal = self.parse_expr()?;
        Ok(Expr::AssumeProve { assumes, goal: Box::new(goal) })
    }

    fn parse_assume_item(&mut self) -> PResult<Assume> {
        if !self.is_kw("NEW") {
            return Ok(Assume::Fact(self.parse_expr()?));
        }
        self.advance();
        let kind = match self.tok() {
            Tok::Kw(k) if matches!(*k, "CONSTANT" | "VARIABLE" | "STATE" | "ACTION" | "TEMPORAL") => {
                let k = (*k).to_string();
                self.advance();
                Some(k)
            }
            _ => None,
        };
        let name = self.expect_ident()?;
        let arity = if self.is_sym("(") { self.parse_arity()? } else { 0 };
        let domain = if self.is_sym("\\in") {
            self.advance();
            Some(self.parse_expr()?)
        } else {
            None
        };
        Ok(Assume::New { kind, decl: OpDecl { name, arity, fixity: Fixity::Plain }, domain })
    }

    fn parse_def_name(&mut self) -> PResult<String> {
        let mut name = match self.tok().clone() {
            Tok::Ident(n) => {
                self.advance();
                n
            }
            Tok::Sym(s) if ops::infix(&s).is_some() || ops::prefix(&s).is_some() || ops::postfix(&s).is_some() => {
                self.advance();
                s
            }
            _ => return self.expected("a definition name"),
        };
        while self.is_sym("!") && self.is_qual_name_at(1) {
            self.advance();
            name.push('!');
            name.push_str(&self.take_name()?);
        }
        Ok(name)
    }

    fn parse_fact(&mut self, depth: usize) -> PResult<Expr> {
        if self.at_step_header() {
            let (level, has_label, has_dot) = self.header_shape();
            if has_dot || depth == 0 {
                return self.expected("a fact (step references are only allowed inside a proof)");
            }
            self.advance();
            self.advance();
            self.advance();
            let mut text = format!("<{level}>");
            if has_label {
                text.push_str(&self.take_name()?);
            }
            return Ok(Expr::Ident(text));
        }
        self.parse_expr()
    }

    fn fact_starts(&self) -> bool {
        if self.is_kw("DEF") || self.is_kw("DEFS") || self.starts_unit() {
            return false;
        }
        if matches!(self.tok(), Tok::Kw(k) if matches!(*k, "PROOF" | "BY" | "OBVIOUS" | "OMITTED" | "QED")) {
            return false;
        }
        if self.at_step_header() {
            let (_, _, has_dot) = self.header_shape();
            return !has_dot;
        }
        true
    }

    fn parse_by_clause(&mut self, depth: usize, allow_only: bool) -> PResult<ByClause> {
        let mut only = false;
        if self.is_kw("ONLY") {
            if !allow_only {
                return Err(self.error_here("`ONLY` is not allowed here".into()));
            }
            self.advance();
            only = true;
        }
        let mut facts = Vec::new();
        if self.fact_starts() {
            facts.push(self.parse_fact(depth)?);
            while self.is_sym(",") {
                self.advance();
                facts.push(self.parse_fact(depth)?);
            }
        }
        let mut defs = Vec::new();
        if self.is_kw("DEF") || self.is_kw("DEFS") {
            self.advance();
            defs.push(self.parse_def_name()?);
            while self.is_sym(",") {
                self.advance();
                defs.push(self.parse_def_name()?);
            }
        }
        Ok(ByClause { only, facts, defs })
    }

    /// Optional proof after a theorem (`parent == None`) or a step (`parent == Some(level)`).
    fn parse_proof_opt(&mut self, depth: usize, parent: Option<&str>) -> PResult<Option<Proof>> {
        let had = if self.is_kw("PROOF") {
            self.advance();
            true
        } else {
            false
        };
        if self.is_kw("OBVIOUS") {
            self.advance();
            return Ok(Some(Proof::Obvious));
        }
        if self.is_kw("OMITTED") {
            self.advance();
            return Ok(Some(Proof::Omitted));
        }
        if self.is_kw("BY") {
            self.advance();
            return Ok(Some(Proof::By(self.parse_by_clause(depth, true)?)));
        }
        if self.at_step_header() {
            let (lvl, _, _) = self.header_shape();
            let nested = match parent {
                None => true,
                Some(p) => Self::level_cmp_deeper(p, &lvl),
            };
            if nested || had {
                return Ok(Some(Proof::Steps(self.parse_steps(depth + 1)?)));
            }
        }
        if had {
            return self.expected("a proof (OBVIOUS, OMITTED, BY or steps)");
        }
        Ok(None)
    }

    fn parse_steps(&mut self, depth: usize) -> PResult<Vec<Step>> {
        let proof_level = self.header_shape().0;
        let mut steps = Vec::new();
        loop {
            if !self.at_step_header() {
                return self.expected("a proof step `<n>...`");
            }
            let (level, label) = self.parse_header()?;
            let kind = self.parse_step_kind(depth)?;
            let is_qed = matches!(kind, StepKind::Qed);
            let may_have_proof = matches!(
                kind,
                StepKind::Qed | StepKind::Assert(_) | StepKind::Suffices(_) | StepKind::Case(_) | StepKind::Pick { .. }
            );
            let proof = if may_have_proof { self.parse_proof_opt(depth, Some(&level))? } else { None };
            steps.push(Step { level, label, kind, proof });
            let sibling = self.at_step_header() && {
                let l = self.header_shape().0;
                l == proof_level || l == "*" || proof_level == "*"
            };
            if is_qed {
                // after QED a `<*>` header belongs to the enclosing proof; only an equal number is an error
                let same_number = self.at_step_header() && self.header_shape().0 == proof_level && proof_level != "*";
                if same_number {
                    return Err(self.error_here("no step may follow QED at the same level".into()));
                }
                break;
            }
            if !sibling {
                return self.expected("a step at this level (a proof must end with a QED step)");
            }
        }
        Ok(steps)
    }

    fn starts_definition(&self) -> bool {
        !self.at_step_header()
            && (self.is_ident_at(0) || self.prefix_decl_lex().is_some() || self.is_kw("RECURSIVE") || self.is_kw("LOCAL"))
    }

    fn parse_step_kind(&mut self, depth: usize) -> PResult<StepKind> {
        let kw = match self.tok() {
            Tok::Kw(k) => Some(*k),
            _ => None,
        };
        Ok(match kw {
            Some("QED") => {
                self.advance();
                StepKind::Qed
            }
            Some("SUFFICES") => {
                self.advance();
                StepKind::Suffices(self.parse_assertion()?)
            }
            Some("CASE") => {
                self.advance();
                StepKind::Case(self.parse_expr()?)
            }
            Some("HAVE") => {
                self.advance();
                StepKind::Have(self.parse_expr()?)
            }
            Some("PICK") => {
                self.advance();
                let bounds = self.parse_qbounds(false)?;
                self.expect_sym(":")?;
                StepKind::Pick { bounds, body: self.parse_expr()? }
            }
            Some("TAKE") => {
                self.advance();
                StepKind::Take(self.parse_qbounds(false)?)
            }
            Some("WITNESS") => {
                self.advance();
                let mut v = vec![self.parse_expr()?];
                while self.is_sym(",") {
                    self.advance();
                    v.push(self.parse_expr()?);
                }
                StepKind::Witness(v)
            }
            Some("USE") => {
                self.advance();
                StepKind::Use(self.parse_by_clause(depth, true)?)
            }
            Some("HIDE") => {
                self.advance();
                StepKind::Hide(self.parse_by_clause(depth, true)?)
            }
            Some("DEFINE") => {
                self.advance();
                let mut defs = Vec::new();
                while self.starts_definition() {
                    if self.is_kw("RECURSIVE") {
                        self.advance();
                        defs.push(Unit::Recursive(self.parse_decl_list()?));
                    } else if self.is_kw("LOCAL") {
                        self.advance();
                        defs.push(self.parse_definition(true)?);
                    } else {
                        defs.push(self.parse_definition(false)?);
                    }
                }
                if defs.is_empty() {
                    return self.expected("a definition");
                }
                StepKind::Define(defs)
            }
            _ => StepKind::Assert(self.parse_assertion()?),
        })
    }

    fn parse_instance_body(&mut self) -> PResult<Instance> {
        self.expect_kw("INSTANCE")?;
        let module = self.expect_ident()?;
        let mut subs = Vec::new();
        if self.is_kw("WITH") {
            self.advance();
            loop {
                let n = match self.tok().clone() {
                    Tok::Sym(op) if op != "_" && ops::infix(&op).is_some() => {
                        self.advance();
                        op
                    }
                    _ => self.expect_ident()?,
                };
                self.expect_sym("<-")?;
                subs.push((n, self.parse_subst_rhs()?));
                if self.is_sym(",") {
                    self.advance();
                } else {
                    break;
                }
            }
        }
        Ok(Instance { module, subs })
    }

    fn parse_definition(&mut self, local: bool) -> PResult<Unit> {
        // prefix-operator definition: `- a == ...`
        if let Some(s) = self.prefix_decl_lex() {
            if self.is_ident_at(1) && self.is_sym_at(2, "==") {
                self.advance();
                let p = self.expect_ident()?;
                self.advance(); // ==
                let body = self.parse_expr()?;
                return Ok(Unit::OpDef {
                    local,
                    def: OpDef { name: s, fixity: Fixity::Prefix, params: vec![Self::plain(p)], body },
                });
            }
        }
        if !self.is_ident_at(0) {
            return self.expected("a definition");
        }
        let name = self.expect_ident()?;
        if self.is_sym("[") {
            self.advance();
            let bounds = self.parse_qbounds(true)?;
            self.expect_sym("]")?;
            self.expect_sym("==")?;
            let body = self.parse_expr()?;
            return Ok(Unit::FnDef { local, name, bounds, body });
        }
        if let Tok::Sym(s) = self.tok().clone() {
            if ops::infix(&s).is_some() && self.is_ident_at(1) && self.is_sym_at(2, "==") {
                self.advance();
                let rhs = self.expect_ident()?;
                self.advance(); // ==
                let body = self.parse_expr()?;
                return Ok(Unit::OpDef {
                    local,
                    def: OpDef {
                        name: s,
                        fixity: Fixity::Infix,
                        params: vec![Self::plain(name), Self::plain(rhs)],
                        body,
                    },
                });
            }
            if ops::postfix(&s).is_some() && self.is_sym_at(1, "==") {
                self.advance();
                self.advance();
                let body = self.parse_expr()?;
                return Ok(Unit::OpDef {
                    local,
                    def: OpDef { name: s, fixity: Fixity::Postfix, params: vec![Self::plain(name)], body },
                });
            }
        }
        let params = if self.is_sym("(") { self.parse_params()? } else { vec![] };
        self.expect_sym("==")?;
        if self.is_kw("INSTANCE") {
            let inst = self.parse_instance_body()?;
            return Ok(Unit::NamedInstance { local, name, params, inst });
        }
        let body = self.parse_expr()?;
        Ok(Unit::OpDef { local, def: OpDef { name, fixity: Fixity::Plain, params, body } })
    }

    // ---------- modules ----------
    fn parse_unit(&mut self) -> PResult<Unit> {
        let kw = match self.tok() {
            Tok::Kw(k) => Some(*k),
            _ => None,
        };
        match kw {
            Some("CONSTANT") | Some("CONSTANTS") => {
                self.advance();
                Ok(Unit::Constants(self.parse_decl_list()?))
            }
            Some("VARIABLE") | Some("VARIABLES") => {
                self.advance();
                let mut v = vec![self.expect_ident()?];
                while self.is_sym(",") {
                    self.advance();
                    v.push(self.expect_ident()?);
                }
                Ok(Unit::Variables(v))
            }
            Some("RECURSIVE") => {
                self.advance();
                Ok(Unit::Recursive(self.parse_decl_list()?))
            }
            Some(k @ ("ASSUME" | "ASSUMPTION" | "AXIOM")) => {
                let _ = k;
                self.advance();
                let name = self.optional_name();
                Ok(Unit::Assume { name, expr: self.parse_expr()? })
            }
            Some(k @ ("THEOREM" | "LEMMA" | "PROPOSITION" | "COROLLARY")) => {
                self.advance();
                let name = self.optional_name();
                let expr = self.parse_assertion()?;
                let proof = self.parse_proof_opt(0, None)?;
                Ok(Unit::Theorem { kind: k.to_string(), name, expr, proof })
            }
            Some(k @ ("USE" | "HIDE")) => {
                self.advance();
                let clause = self.parse_by_clause(0, false)?;
                Ok(Unit::Use { hide: k == "HIDE", clause })
            }
            Some("LOCAL") => {
                self.advance();
                if self.is_kw("INSTANCE") {
                    Ok(Unit::Instance { local: true, inst: self.parse_instance_body()? })
                } else {
                    self.parse_definition(true)
                }
            }
            Some("INSTANCE") => Ok(Unit::Instance { local: false, inst: self.parse_instance_body()? }),
            Some("EXTENDS") => Err(self.error_here("`EXTENDS` must come right after the module header".into())),
            _ => self.parse_definition(false),
        }
    }

    fn optional_name(&mut self) -> Option<String> {
        if self.is_ident_at(0) && self.is_sym_at(1, "==") {
            let n = self.expect_ident().ok();
            self.advance();
            n
        } else {
            None
        }
    }

    pub fn parse_module(&mut self) -> PResult<Module> {
        if !matches!(self.tok(), Tok::Sep) {
            return self.expected("`---- MODULE`");
        }
        self.advance();
        self.expect_kw("MODULE")?;
        let name = self.expect_ident()?;
        if !matches!(self.tok(), Tok::Sep) {
            return self.expected("`----` after the module name");
        }
        self.advance();
        let mut extends = Vec::new();
        if self.is_kw("EXTENDS") {
            self.advance();
            extends.push(self.expect_ident()?);
            while self.is_sym(",") {
                self.advance();
                extends.push(self.expect_ident()?);
            }
        }
        let mut units = Vec::new();
        loop {
            match self.tok() {
                Tok::End => {
                    self.advance();
                    break;
                }
                Tok::Eof => return self.expected("`====` to end the module"),
                Tok::Sep => {
                    if matches!(self.tok_at(1), Tok::Kw("MODULE")) {
                        units.push(Unit::Module(self.parse_module()?));
                    } else {
                        self.advance();
                    }
                }
                _ => units.push(self.parse_unit()?),
            }
        }
        Ok(Module { name, extends, units })
    }
}

/// Parse a complete TLA+ source file (text outside the module is ignored).
pub fn parse_module(src: &str) -> PResult<Module> {
    Parser::new(tokenize(src, true)).parse_module()
}

/// Parse a single expression (no module wrapper).
pub fn parse_expression(src: &str) -> PResult<Expr> {
    let mut p = Parser::new(tokenize(src, false));
    let e = p.parse_expr()?;
    if !matches!(p.tok(), Tok::Eof) {
        return p.expected("end of expression");
    }
    Ok(e)
}
