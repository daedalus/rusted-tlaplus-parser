//! Recursive-descent / Pratt parser for TLA+.
//!
//! * Operator precedence follows Lamport's *ranges*: overlapping ranges are a
//!   syntax error unless a left-associative operator is chained with itself.
//! * Conjunction/disjunction lists are alignment sensitive: a bullet `/\` or
//!   `\/` in operand position opens a list at its column, and any token at or
//!   left of that column ends the current item.
use crate::ast::*;
use crate::deep::{deeper, MAX_NESTING};
use crate::lexer::{tokenize_with, Tok, Token};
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
    dialect: ops::Dialect,
    /// Level of each enclosing proof (-1 until its first step fixes it), like SANY's proofLevelStack.
    proof_stack: Vec<i64>,
    /// Last operator token consumed (SANY's `lastOp`), used by the label rule.
    last_op: Option<ops::OpInfo>,
    /// Number of enclosing calls to `nested`.
    nesting: usize,
    /// At least the height of the tallest tree parsed since the innermost of these calls began.
    height: usize,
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
        Parser {
            toks,
            pos: 0,
            jstack: Vec::new(),
            dialect: ops::Dialect::default(),
            proof_stack: Vec::new(),
            last_op: None,
            nesting: 0,
            height: 0,
        }
    }

    pub fn with_dialect(mut self, dialect: ops::Dialect) -> Self {
        self.dialect = dialect;
        self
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
    /// Position of the first character of the current token.
    fn start(&self) -> Pos {
        self.cur().span.start
    }
    /// From `start` to the end of the last consumed token.
    fn span_from(&self, start: Pos) -> Span {
        Span { start, end: self.toks[self.pos.saturating_sub(1)].span.end }
    }
    /// Runs `f` and attaches the source range of the tokens it consumed.
    fn spanned(&mut self, f: impl FnOnce(&mut Self) -> PResult<ExprKind>) -> PResult<Expr> {
        let start = self.start();
        let kind = f(self)?;
        Ok(Expr { kind, span: self.span_from(start) })
    }
    /// Consumes the current token, whose spelling is `text`, as a name.
    fn name_here(&mut self, text: String) -> Name {
        let span = self.cur().span;
        self.advance();
        Name { text, span }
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
        matches!(self.tok_at(n), Tok::Ident(_) | Tok::Kw(_)) || self.is_sym_at(n, "_")
    }
    /// A field or module name, which may be a keyword: `r.THEN`, `[r EXCEPT !.NEW = 0]`.
    fn field_name(&mut self) -> PResult<Name> {
        match self.tok().clone() {
            Tok::Kw(k) => Ok(self.name_here(k.to_string())),
            Tok::Sym(s) if s == "_" => Ok(self.name_here(s)),
            _ => self.expect_ident(),
        }
    }
    /// Subscript after `]_` / `>>_`: any primary except a number or string literal.
    fn parse_subscript_primary(&mut self) -> PResult<Expr> {
        if matches!(self.tok(), Tok::Number(_) | Tok::Str(_)) {
            return self.expected("a subscript (identifier, tuple, set, record or parenthesised expression)");
        }
        self.nested(Self::parse_primary)
    }
    /// Name following `!` in an instance-qualified reference: `A!B`, `A!1`, `A!+`, `A!:`.
    fn is_qual_name_at(&self, n: usize) -> bool {
        match self.tok_at(n) {
            Tok::Ident(_) => true,
            Tok::Number(n) => !n.contains('.'),
            Tok::Kw(k) => ops::prefix(k).is_some(),
            Tok::Sym(s) => {
                matches!(s.as_str(), ":" | "<<" | ">>" | "@" | "(")
                    || s == "-."
                    || ops::infix(s).is_some()
                    || ops::prefix(s).is_some()
                    || ops::postfix(s).is_some()
            }
            _ => false,
        }
    }
    fn take_name(&mut self) -> PResult<Name> {
        match self.tok().clone() {
            Tok::Ident(n) | Tok::Number(n) | Tok::Sym(n) => Ok(self.name_here(n)),
            Tok::Kw(k) => Ok(self.name_here(k.to_string())),
            _ => self.expected("a name"),
        }
    }
    fn error_here(&self, message: String) -> ParseError {
        let t = self.cur();
        ParseError { message, line: t.span.start.line, col: t.span.start.col }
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
    fn expect_ident(&mut self) -> PResult<Name> {
        if let Tok::Ident(n) = self.tok().clone() {
            Ok(self.name_here(n))
        } else {
            self.expected("an identifier")
        }
    }
    /// True when the current token lies at or left of the innermost bullet column.
    fn at_boundary(&self) -> bool {
        matches!(self.jstack.last(), Some(&c) if self.cur().layout_col <= c)
    }
    /// Parses something that can contain itself, with enough stack.
    fn nested<T: Send>(&mut self, f: impl FnOnce(&mut Self) -> PResult<T> + Send) -> PResult<T> {
        if self.nesting >= MAX_NESTING {
            return Err(self.too_deep());
        }
        let before = std::mem::take(&mut self.height);
        self.nesting += 1;
        let result = deeper(|| f(self));
        self.nesting -= 1;
        self.raise()?;
        self.height = self.height.max(before);
        result
    }

    /// Notes that what was parsed last is now inside another node. This matters for `1 + 1 + ...`,
    /// which makes a deep tree without recursion.
    fn raise(&mut self) -> PResult<()> {
        self.height += 1;
        if self.height > MAX_NESTING {
            return Err(self.too_deep());
        }
        Ok(())
    }

    fn too_deep(&self) -> ParseError {
        self.error_here(format!("nested more than {MAX_NESTING} levels deep"))
    }

    fn attempt<T>(&mut self, f: impl FnOnce(&mut Self) -> PResult<T>) -> Option<T> {
        let (pos, jl, height) = (self.pos, self.jstack.len(), self.height);
        match f(self) {
            Ok(v) => Some(v),
            Err(_) => {
                self.pos = pos;
                self.jstack.truncate(jl);
                self.height = height;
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
        self.nested(|p| p.parse_operators(ctx))
    }

    fn parse_operators(&mut self, ctx: Option<&Ctx>) -> PResult<Expr> {
        let start = self.start();
        let mut left = self.parse_operand(ctx)?;
        loop {
            if self.at_boundary() || self.at_step_header() {
                break;
            }
            let (lex, postfix, infix) = match self.tok() {
                Tok::Sym(s) => {
                    let (postfix, infix) = (ops::postfix(s), ops::infix(s));
                    if postfix.is_none() && infix.is_none() && s != "::" {
                        break;
                    }
                    (s.clone(), postfix, infix)
                }
                _ => break,
            };
            if lex == "::" {
                // Label: `Name :: expr` (SANY ExtendableExpr, COLONCOLON case).
                if !Self::is_label(&left) {
                    return Err(self.error_here("`::` does not follow a label".into()));
                }
                self.advance();
                let body = self.parse_bp(None)?;
                let changes = match (&body.kind, ctx, self.last_op) {
                    (ExprKind::Infix { op, .. }, Some(c), Some(l)) if ops::infix(op).map_or(true, |i| i.canon != "\\X") => {
                        !(c.hi < l.lo)
                    }
                    (ExprKind::Postfix { .. }, Some(c), Some(l)) => !(c.hi < l.lo),
                    _ => false,
                };
                if changes {
                    return Err(self.error_here("removing the label would change how the expression parses".into()));
                }
                let kind = ExprKind::Label { label: Box::new(left), body: Box::new(body) };
                left = Expr { kind, span: self.span_from(start) };
                self.raise()?;
                continue;
            }
            if let Some(info) = postfix {
                match self.compare(ctx, &lex, &info)? {
                    Cmp::Consume => {
                        self.last_op = Some(info);
                        self.advance();
                        let kind = ExprKind::Postfix { op: lex, arg: Box::new(left) };
                        left = Expr { kind, span: self.span_from(start) };
                        self.raise()?;
                        // `x'[i]` and `x'.f`: application / selection bind tighter than `'`
                        left = self.parse_postfix_tail(left)?;
                        continue;
                    }
                    Cmp::Stop => break,
                }
            }
            if let Some(info) = infix {
                match self.compare(ctx, &lex, &info)? {
                    Cmp::Consume => {
                        self.last_op = Some(info);
                        self.advance();
                        let c = Ctx {
                            name: lex.clone(),
                            lo: info.lo,
                            hi: info.hi,
                            left_assoc: if info.assoc { Some(info.canon) } else { None },
                        };
                        let right = self.parse_bp(Some(&c))?;
                        let kind = ExprKind::Infix { op: lex, lhs: Box::new(left), rhs: Box::new(right) };
                        left = Expr { kind, span: self.span_from(start) };
                        self.raise()?;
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
        let start = self.start();
        // Inside a junction-list item every token must lie right of the bullet column.
        if self.at_boundary() && !matches!(self.tok(), Tok::Eof) {
            return Err(self.error_here("expected an expression to the right of the junction bullet".into()));
        }
        let lex = match self.tok() {
            Tok::Sym(s) => s.as_str(),
            Tok::Kw(k) => k,
            _ => "",
        };
        if !lex.is_empty() {
            if let Some(info) = ops::prefix_for(self.dialect, lex) {
                let lex = lex.to_string();
                // SANY (OperatorStack.reduceStack, mixfix case): unary minus is looked up as `-.`
                // (12-12) and conflicts with a preceding operator that binds tighter, e.g. `x * -y`.
                if let Some(c) = ctx {
                    if lex == "-" && c.lo > info.hi {
                        return Err(self.error_here(format!(
                            "precedence conflict between `{}` and `{lex}`; add parentheses",
                            c.name
                        )));
                    }
                }
                self.last_op = Some(info);
                self.advance();
                let c = Ctx { name: lex.clone(), lo: info.lo, hi: info.hi, left_assoc: None };
                let arg = self.parse_bp(Some(&c))?;
                let kind = ExprKind::Prefix { op: lex, arg: Box::new(arg) };
                return Ok(Expr { kind, span: self.span_from(start) });
            }
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> PResult<Expr> {
        let e = self.spanned(Self::parse_atom)?;
        self.parse_postfix_tail(e)
    }

    /// `e[args]` (function application) and `e.field`, repeatedly.
    fn parse_postfix_tail(&mut self, mut e: Expr) -> PResult<Expr> {
        let start = e.span.start;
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
                self.last_op = Some(ops::OpInfo { canon: "[", lo: 16, hi: 16, assoc: true });
                let kind = ExprKind::FnApply { f: Box::new(e), args };
                e = Expr { kind, span: self.span_from(start) };
            } else if self.is_sym(".") && self.is_field_at(1) {
                self.advance();
                let name = self.field_name()?.text;
                let kind = ExprKind::Field { base: Box::new(e), name };
                e = Expr { kind, span: self.span_from(start) };
            } else {
                break;
            }
            self.raise()?;
        }
        Ok(e)
    }

    fn parse_atom(&mut self) -> PResult<ExprKind> {
        if matches!(self.tok(), Tok::Ident(_)) {
            return self.parse_name_ref(true);
        }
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
                            return Ok(ExprKind::Number(format!("{n}.{m}")));
                        }
                    }
                }
                Ok(ExprKind::Number(n))
            }
            Tok::Str(s) => {
                self.advance();
                Ok(ExprKind::Str(s))
            }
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
                    Ok(ExprKind::Paren(Box::new(e)))
                }
                "<<" => self.parse_tuple_or_angle(),
                "{" => self.parse_set(),
                "[" => self.parse_bracket(),
                "@" => {
                    self.advance();
                    Ok(ExprKind::At)
                }
                "<" if self.at_step_header() => self.parse_name_ref(true),
                "\\A" | "\\E" | "\\AA" | "\\EE" => self.parse_quant(&s),
                _ if ops::infix(&s).map_or(false, |i| i.canon == "/\\" || i.canon == "\\/") => {
                    self.parse_junction()
                }
                // SANY treats an infix/postfix operator symbol (or `-.`) in operand position as a
                // name: `Op == +`, `+(1, 2)`. Prefix operators need an argument.
                _ if (ops::infix(&s).is_some() || ops::postfix(&s).is_some()) && ops::prefix(&s).is_none()
                    || s == "-." =>
                {
                    self.parse_name_ref(true)
                }
                _ => self.expected("an expression"),
            },
            _ => self.expected("an expression"),
        }
    }

    /// Operator argument: an expression or `LAMBDA a, b : body` (only allowed here).
    fn parse_lambda(&mut self) -> PResult<ExprKind> {
        self.expect_kw("LAMBDA")?;
        let mut params = vec![self.expect_ident()?];
        while self.is_sym(",") {
            self.advance();
            params.push(self.expect_ident()?);
        }
        self.expect_sym(":")?;
        let body = self.parse_expr()?;
        Ok(ExprKind::Lambda { params, body: Box::new(body) })
    }

    fn parse_arg(&mut self) -> PResult<Expr> {
        // a bare operator symbol passed as an argument: `IsGroup(R, Zero, +)`
        let sym = match self.tok() {
            Tok::Sym(s) => Some(s.clone()),
            Tok::Kw(k) if ops::prefix(k).is_some() => Some((*k).to_string()),
            _ => None,
        };
        if let Some(s) = sym {
            let is_op = ops::infix(&s).is_some() || ops::prefix(&s).is_some() || ops::postfix(&s).is_some();
            if is_op && (self.is_sym_at(1, ",") || self.is_sym_at(1, ")")) {
                self.reject_product(&s)?;
                return self.spanned(|p| {
                    p.advance();
                    Ok(ExprKind::Ident(s))
                });
            }
        }
        if !self.is_kw("LAMBDA") {
            return self.parse_expr();
        }
        self.spanned(Self::parse_lambda)
    }

    /// `A \X B \X C` is not made of binary operators, so `\X` cannot be passed as one.
    fn reject_product(&self, op: &str) -> PResult<()> {
        if ops::infix(op).is_some_and(|i| i.canon == "\\X") {
            return Err(self.error_here(format!("`{op}` cannot be used as an operator argument")));
        }
        Ok(())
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

    fn parse_name_ref(&mut self, allow_args: bool) -> PResult<ExprKind> {
        let mut segs: Vec<Segment> = Vec::new();
        loop {
            // `A!(x, y)`: an argument list on its own is a segment with an empty name
            let args_only = !segs.is_empty() && self.is_sym("(");
            // `F!1`, `F!<<`: a position takes no arguments
            let position = matches!(self.tok(), Tok::Number(_)) || [":", "<<", ">>", "@"].iter().any(|t| self.is_sym(t));
            let name = if args_only {
                Name { text: String::new(), span: Span { start: self.start(), end: self.start() } }
            } else if !segs.is_empty() {
                self.take_name()?
            } else if self.at_step_header() {
                self.parse_step_ref()?
            } else if matches!(self.tok(), Tok::Sym(_)) {
                self.take_name()?
            } else {
                self.expect_ident()?
            };
            let args = if (args_only || allow_args && !position) && self.is_sym("(") && !self.at_boundary() {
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
                None => ExprKind::Ident(s.name.text),
                Some(args) => ExprKind::Apply { name: s.name.text, args },
            })
        } else {
            Ok(ExprKind::Qualified(segs))
        }
    }

    fn is_label(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Ident(_) => true,
            ExprKind::Apply { args, .. } => args.iter().all(|a| {
                matches!(&a.kind, ExprKind::Ident(s) if ops::infix(s).or(ops::prefix(s)).or(ops::postfix(s)).is_none())
            }),
            _ => false,
        }
    }

    fn parse_junction(&mut self) -> PResult<ExprKind> {
        let first = self.cur().clone();
        let canon = match &first.tok {
            Tok::Sym(s) => ops::infix(s).unwrap().canon,
            _ => unreachable!(),
        };
        let kind = if canon == "/\\" { Junction::And } else { Junction::Or };
        let col = first.layout_col;
        let mut items = Vec::new();
        loop {
            self.advance(); // the bullet
            self.jstack.push(col);
            let item = self.parse_expr();
            self.jstack.pop();
            items.push(item?);
            let t = self.cur();
            let same = t.layout_col == col
                && matches!(&t.tok, Tok::Sym(s) if ops::infix(s).map(|i| i.canon) == Some(canon));
            if !same {
                break;
            }
        }
        Ok(ExprKind::Junction { kind, items })
    }

    fn parse_tuple_or_angle(&mut self) -> PResult<ExprKind> {
        self.expect_sym("<<")?;
        if self.is_sym(">>") {
            self.advance();
            return Ok(ExprKind::Tuple(vec![]));
        }
        let mut items = vec![self.parse_expr()?];
        while self.is_sym(",") {
            self.advance();
            items.push(self.parse_expr()?);
        }
        if self.is_sym(">>") {
            self.advance();
            Ok(ExprKind::Tuple(items))
        } else if self.is_sym(">>_") {
            self.advance();
            let sub = self.parse_subscript_primary()?;
            Ok(ExprKind::AngleAction { actions: items, sub: Box::new(sub) })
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

    fn parse_set(&mut self) -> PResult<ExprKind> {
        self.expect_sym("{")?;
        if self.is_sym("}") {
            self.advance();
            return Ok(ExprKind::SetEnum(vec![]));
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
            return Ok(ExprKind::SetFilter { name, domain: Box::new(domain), pred: Box::new(pred) });
        }
        let first = self.parse_expr()?;
        if self.is_sym(":") {
            self.advance();
            let bounds = self.parse_qbounds(true)?;
            self.expect_sym("}")?;
            return Ok(ExprKind::SetMap { expr: Box::new(first), bounds });
        }
        let mut items = vec![first];
        while self.is_sym(",") {
            self.advance();
            items.push(self.parse_expr()?);
        }
        self.expect_sym("}")?;
        Ok(ExprKind::SetEnum(items))
    }

    fn parse_fields(&mut self, sep: &str) -> PResult<Vec<(String, Expr)>> {
        let mut v = Vec::new();
        loop {
            // Like SANY: only the first field of a record constructor may be a keyword.
            let n = if v.is_empty() { self.field_name()? } else { self.expect_ident()? };
            self.expect_sym(sep)?;
            v.push((n.text, self.parse_expr()?));
            if self.is_sym(",") {
                self.advance();
            } else {
                break;
            }
        }
        self.expect_sym("]")?;
        Ok(v)
    }

    fn parse_bracket(&mut self) -> PResult<ExprKind> {
        self.expect_sym("[")?;
        if self.is_field_at(0) && self.is_sym_at(1, "|->") {
            return Ok(ExprKind::Record(self.parse_fields("|->")?));
        }
        if self.is_ident_at(0) && self.is_sym_at(1, ":") {
            return Ok(ExprKind::RecordSet(self.parse_fields(":")?));
        }
        let head = self.attempt(|p| {
            let b = p.parse_qbounds(true)?;
            p.expect_sym("|->")?;
            Ok(b)
        });
        if let Some(bounds) = head {
            let body = self.parse_expr()?;
            self.expect_sym("]")?;
            return Ok(ExprKind::FnCons { bounds, body: Box::new(body) });
        }
        let e = self.parse_expr()?;
        if self.is_sym("->") {
            self.advance();
            let range = self.parse_expr()?;
            self.expect_sym("]")?;
            Ok(ExprKind::FnSet { dom: Box::new(e), range: Box::new(range) })
        } else if self.is_kw("EXCEPT") {
            self.advance();
            self.parse_except(e)
        } else if self.is_sym("]_") {
            self.advance();
            let sub = self.parse_subscript_primary()?;
            Ok(ExprKind::BoxAction { action: Box::new(e), sub: Box::new(sub) })
        } else if self.is_sym("]") {
            self.advance();
            Ok(ExprKind::Bracket(Box::new(e)))
        } else {
            self.expected("`->`, `EXCEPT`, `]` or `]_`")
        }
    }

    fn parse_except(&mut self, base: Expr) -> PResult<ExprKind> {
        let mut updates = Vec::new();
        loop {
            self.expect_sym("!")?;
            let mut path = Vec::new();
            loop {
                if self.is_sym(".") {
                    self.advance();
                    path.push(PathElem::Field(self.field_name()?.text));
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
        Ok(ExprKind::Except { base: Box::new(base), updates })
    }

    fn parse_quant(&mut self, sym: &str) -> PResult<ExprKind> {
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
        Ok(ExprKind::Quant { q, bounds, body: Box::new(body) })
    }

    fn parse_choose(&mut self) -> PResult<ExprKind> {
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
        Ok(ExprKind::Choose { name, domain, body: Box::new(body) })
    }

    fn parse_fair(&mut self) -> PResult<ExprKind> {
        let kind = if self.is_kw("WF_") { Fair::Weak } else { Fair::Strong };
        self.advance();
        let (sub, action) = if matches!(self.tok(), Tok::Ident(_)) {
            let base = self.spanned(|p| p.parse_name_ref(false))?;
            let args = self.parse_args()?;
            if self.is_sym("(") && !self.at_boundary() {
                // WF_f(x)(A): the subscript is an application
                let kind = match base.kind {
                    ExprKind::Ident(name) => ExprKind::Apply { name, args },
                    ExprKind::Qualified(mut segs) => {
                        segs.last_mut().unwrap().args = Some(args);
                        ExprKind::Qualified(segs)
                    }
                    other => other,
                };
                let sub = Expr { kind, span: self.span_from(base.span.start) };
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
                self.spanned(Self::parse_tuple_or_angle)?
            } else if self.is_sym("(") {
                self.spanned(|p| {
                    p.advance();
                    let e = p.parse_expr()?;
                    p.expect_sym(")")?;
                    Ok(ExprKind::Paren(Box::new(e)))
                })?
            } else {
                return self.expected("a subscript (identifier, tuple, or parenthesised expression)");
            };
            self.expect_sym("(")?;
            let a = self.parse_expr()?;
            self.expect_sym(")")?;
            (sub, a)
        };
        Ok(ExprKind::FairCond { kind, sub: Box::new(sub), action: Box::new(action) })
    }

    fn parse_if(&mut self) -> PResult<ExprKind> {
        self.expect_kw("IF")?;
        let cond = self.parse_expr()?;
        self.expect_kw("THEN")?;
        let t = self.parse_expr()?;
        self.expect_kw("ELSE")?;
        let e = self.parse_expr()?;
        Ok(ExprKind::If { cond: Box::new(cond), then_branch: Box::new(t), else_branch: Box::new(e) })
    }

    fn parse_case(&mut self) -> PResult<ExprKind> {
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
        Ok(ExprKind::Case { arms })
    }

    fn parse_let(&mut self) -> PResult<ExprKind> {
        self.expect_kw("LET")?;
        let mut defs = Vec::new();
        while !self.is_kw("IN") {
            defs.push(self.parse_nested_def()?);
        }
        if defs.is_empty() {
            return self.expected("a definition");
        }
        self.expect_kw("IN")?;
        let body = self.parse_expr()?;
        Ok(ExprKind::Let { defs, body: Box::new(body) })
    }

    // ---------- declarations & definitions ----------
    fn unit(&mut self, f: impl FnOnce(&mut Self) -> PResult<UnitKind>) -> PResult<Unit> {
        let start = self.start();
        let kind = f(self)?;
        Ok(Unit { kind, span: self.span_from(start) })
    }

    /// One item of a `LET` or `DEFINE` list.
    fn parse_nested_def(&mut self) -> PResult<Unit> {
        self.unit(|p| {
            if p.is_kw("RECURSIVE") {
                p.advance();
                Ok(UnitKind::Recursive(p.parse_decl_list()?))
            } else if p.is_kw("LOCAL") {
                p.advance();
                p.parse_definition(true)
            } else {
                p.parse_definition(false)
            }
        })
    }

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

    fn plain(name: Name) -> OpDecl {
        OpDecl { name, arity: 0, fixity: Fixity::Plain }
    }

    fn expect_op_symbol(&mut self) -> PResult<Name> {
        if let Tok::Sym(s) = self.tok().clone() {
            Ok(self.name_here(s))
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
                let name = self.name_here(op);
                self.advance();
                return Ok(OpDecl { name, arity: 1, fixity: Fixity::Prefix });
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
        if self.is_kw("LAMBDA") {
            return self.spanned(Self::parse_lambda);
        }
        if self.at_step_header() {
            return self.parse_expr(); // `c <- <1>2`, not the operator `<`
        }
        let op = match self.tok() {
            Tok::Sym(s) => s.clone(),
            Tok::Kw(k) => (*k).to_string(),
            _ => return self.parse_expr(),
        };
        if ops::prefix(&op).is_some() {
            let next_ends = self.is_sym_at(1, ",")
                || matches!(self.tok_at(1), Tok::End | Tok::Eof | Tok::Sep)
                || (self.is_ident_at(1) && self.is_sym_at(2, "=="));
            if !next_ends {
                // `F <- -1`, but not `F <- - LOCAL x == 1` or `F <- [] x(a) == 1`
                let operand = self.attempt(|p| match p.parse_expr()? {
                    _ if p.is_sym("==") => p.expected("an expression"),
                    e => Ok(e),
                });
                if let Some(e) = operand {
                    return Ok(e);
                }
            }
        } else if ops::infix(&op).is_none() {
            return self.parse_expr();
        }
        self.reject_product(&op)?;
        self.spanned(|p| {
            p.advance();
            Ok(ExprKind::Ident(op))
        })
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

    fn adjacent(&self, n: usize) -> bool {
        // is token n+1 immediately after token n?
        let span = |k: usize| self.toks[(self.pos + k).min(self.toks.len() - 1)].span;
        span(n).end == span(n + 1).start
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
            label = Some(self.take_name()?.text);
        }
        if has_dot {
            self.advance();
        }
        Ok((level, label))
    }

    // Port of SANY's proof-level machinery (TLAplusParser.java: beginsProof, correctLevel).
    fn proof_depth(&self) -> i64 {
        self.proof_stack.len() as i64 - 1
    }

    /// -1 for `<*>`, -2 for `<+>`, otherwise the number of the step header at the cursor.
    fn header_code(&self) -> i64 {
        match self.tok_at(1) {
            Tok::Number(n) => n.parse().unwrap_or(i64::MAX / 2),
            Tok::Sym(s) if s == "*" => -1,
            Tok::Sym(s) if s == "+" => -2,
            _ => -3,
        }
    }

    fn begins_proof(&self) -> bool {
        if matches!(self.tok(), Tok::Kw(k) if matches!(*k, "BY" | "PROOF" | "OBVIOUS" | "OMITTED")) {
            return true;
        }
        if !self.at_step_header() {
            return false;
        }
        let d = self.proof_depth();
        match self.header_code() {
            -1 => d < 0,
            -2 => true,
            n => d < 0 || (self.proof_stack[d as usize] >= 0 && n > self.proof_stack[d as usize]),
        }
    }

    fn correct_level(&mut self, code: i64) -> bool {
        let d = self.proof_depth() as usize;
        let last = if d > 0 { self.proof_stack[d - 1] } else { -1 };
        match code {
            -1 => {
                if self.proof_stack[d] < 0 {
                    self.proof_stack[d] = last + 1;
                }
                true
            }
            -2 => {
                if self.proof_stack[d] < 0 {
                    self.proof_stack[d] = last + 1;
                    true
                } else {
                    false
                }
            }
            n => {
                if self.proof_stack[d] < 0 {
                    self.proof_stack[d] = n;
                    n > last
                } else {
                    self.proof_stack[d] == n
                }
            }
        }
    }

    /// Number of tokens in the step header at the cursor (`<`, level, `>`, label?, dot?).
    fn header_len(&self) -> usize {
        let (_, has_label, has_dot) = self.header_shape();
        3 + has_label as usize + has_dot as usize
    }

    fn parse_assertion(&mut self) -> PResult<Expr> {
        if !self.is_kw("ASSUME") {
            return self.parse_expr();
        }
        self.nested(Self::parse_assume_prove)
    }

    fn parse_assume_prove(&mut self) -> PResult<Expr> {
        let start = self.start();
        self.advance();
        let mut assumes = vec![self.parse_assume_item()?];
        while self.is_sym(",") {
            self.advance();
            assumes.push(self.parse_assume_item()?);
        }
        self.expect_kw("PROVE")?;
        let goal = self.parse_expr()?;
        Ok(Expr { kind: ExprKind::AssumeProve { assumes, goal: Box::new(goal) }, span: self.span_from(start) })
    }

    fn parse_assume_item(&mut self) -> PResult<Assume> {
        // An assumption may itself be an ASSUME/PROVE, optionally with a label.
        if matches!(self.tok_at(2), Tok::Kw(k) if *k == "ASSUME") && self.is_sym_at(1, "::") {
            let start = self.start();
            let label = self.expect_ident()?;
            self.advance();
            let label = Box::new(Expr { span: label.span, kind: ExprKind::Ident(label.text) });
            let body = Box::new(self.parse_assertion()?);
            return Ok(Assume::Fact(Expr { kind: ExprKind::Label { label, body }, span: self.span_from(start) }));
        }
        let is_kind = |t: &Tok| matches!(t, Tok::Kw("CONSTANT" | "VARIABLE" | "STATE" | "ACTION" | "TEMPORAL"));
        if self.is_kw("NEW") {
            self.advance();
        } else if !is_kind(self.tok()) {
            return Ok(Assume::Fact(self.parse_assertion()?));
        }
        let kind = match self.tok() {
            t @ Tok::Kw(k) if is_kind(t) => {
                let k = (*k).to_string();
                self.advance();
                Some(k)
            }
            _ => None,
        };
        let decl = if kind.as_deref() == Some("VARIABLE") {
            Self::plain(self.expect_ident()?)
        } else {
            self.parse_one_decl()?
        };
        let constant = matches!(kind.as_deref(), None | Some("CONSTANT"));
        let domain = if constant && decl.arity == 0 && self.is_sym("\\in") {
            self.advance();
            Some(self.parse_expr()?)
        } else {
            None
        };
        Ok(Assume::New { kind, decl, domain })
    }

    fn parse_def_name(&mut self) -> PResult<Name> {
        // A step that makes definitions: `DEF <1>2`.
        if self.at_step_header() {
            return self.parse_step_ref();
        }
        let mut name = match self.tok().clone() {
            Tok::Ident(n) => self.name_here(n),
            Tok::Sym(s) if ops::infix(&s).is_some() || ops::prefix(&s).is_some() || ops::postfix(&s).is_some() => {
                self.name_here(s)
            }
            _ => return self.expected("a definition name"),
        };
        while self.is_sym("!") && self.is_qual_name_at(1) {
            self.advance();
            let part = self.take_name()?;
            name.text.push('!');
            name.text.push_str(&part);
            name.span.end = part.span.end;
        }
        Ok(name)
    }

    /// A step number used as an expression (`BY <1>2`, `x <=> <4>4`); only legal inside a proof.
    fn parse_step_ref(&mut self) -> PResult<Name> {
        let start = self.start();
        let (level, has_label, has_dot) = self.header_shape();
        let d = self.proof_depth();
        let level_known = d >= 0 && self.proof_stack[d as usize] >= 0;
        if has_dot || !has_label && level != "*" {
            return self.expected("a fact");
        }
        if !level_known && d <= 0 {
            return Err(self.error_here("step number used outside a proof".into()));
        }
        if level == "+" {
            return Err(self.error_here("`<+>` step number used in an expression".into()));
        }
        self.advance();
        self.advance();
        self.advance();
        let mut text = format!("<{level}>");
        if has_label {
            text.push_str(&self.take_name()?);
        }
        Ok(Name { text, span: self.span_from(start) })
    }

    fn fact_starts(&self) -> bool {
        if self.is_kw("DEF") || self.is_kw("DEFS") || self.starts_unit() {
            return false;
        }
        if matches!(self.tok(), Tok::Kw(k) if matches!(*k, "PROOF" | "BY" | "OBVIOUS" | "OMITTED" | "QED")) {
            return false;
        }
        if self.at_step_header() {
            // only a labelled, dot-less step number (`<1>2`, `<*>2`) is a fact; `<1>` or `<1>2.` starts a step
            let (_, has_label, has_dot) = self.header_shape();
            return has_label && !has_dot;
        }
        true
    }

    fn parse_by_clause(&mut self, allow_only: bool) -> PResult<ByClause> {
        let mut only = false;
        if self.is_kw("ONLY") {
            if !allow_only {
                return Err(self.error_here("`ONLY` is not allowed here".into()));
            }
            self.advance();
            only = true;
        }
        let (mut facts, mut fact_modules) = (Vec::new(), Vec::new());
        if self.fact_starts() {
            loop {
                match self.parse_module_ref()? {
                    Some(m) => fact_modules.push(m),
                    None => facts.push(self.parse_expr()?),
                }
                if !self.is_sym(",") {
                    break;
                }
                self.advance();
            }
        }
        let (mut defs, mut def_modules) = (Vec::new(), Vec::new());
        if self.is_kw("DEF") || self.is_kw("DEFS") {
            loop {
                self.advance(); // DEF or `,`
                match self.parse_module_ref()? {
                    Some(m) => def_modules.push(m),
                    None => defs.push(self.parse_def_name()?),
                }
                if !self.is_sym(",") {
                    break;
                }
            }
        }
        Ok(ByClause { only, facts, fact_modules, defs, def_modules })
    }

    /// `MODULE M` in the lists of `BY`, `USE` and `HIDE`.
    fn parse_module_ref(&mut self) -> PResult<Option<Name>> {
        if !self.is_kw("MODULE") {
            return Ok(None);
        }
        self.advance();
        self.expect_ident().map(Some)
    }

    /// SANY `Proof()`: pushes a proof level, parses a terminal proof or a step list ending in QED.
    fn parse_proof(&mut self) -> PResult<Proof> {
        if self.proof_depth() >= 99 {
            return Err(self.error_here("proofs nested too deeply".into()));
        }
        self.proof_stack.push(-1);
        let r = self.nested(Self::parse_proof_body);
        self.proof_stack.pop();
        r
    }

    fn parse_proof_body(&mut self) -> PResult<Proof> {
        if self.is_kw("PROOF") {
            self.advance();
        }
        if self.is_kw("BY") {
            self.advance();
            return Ok(Proof::By(self.parse_by_clause(true)?));
        }
        if self.is_kw("OBVIOUS") {
            self.advance();
            return Ok(Proof::Obvious);
        }
        if self.is_kw("OMITTED") {
            self.advance();
            return Ok(Proof::Omitted);
        }
        let mut steps = Vec::new();
        loop {
            if !self.at_step_header() {
                return self.expected("a proof step `<n>...` (a proof must end with a QED step)");
            }
            let n = self.header_len();
            if matches!(self.tok_at(n), Tok::Kw("QED")) {
                break;
            }
            steps.push(self.parse_step()?);
        }
        steps.push(self.parse_step()?);
        Ok(Proof::Steps(steps))
    }

    fn parse_step(&mut self) -> PResult<Step> {
        let start = self.start();
        let code = self.header_code();
        if !self.correct_level(code) {
            return Err(self.error_here("step number has the wrong level".into()));
        }
        let (level, label) = self.parse_header()?;
        let kind = self.parse_step_kind()?;
        let may_have_proof = matches!(
            kind,
            StepKind::Qed | StepKind::Assert(_) | StepKind::Suffices(_) | StepKind::Case(_) | StepKind::Pick { .. }
        );
        let mut proof = None;
        if self.begins_proof() {
            if !may_have_proof {
                return Err(self.error_here("this kind of step does not take a proof".into()));
            }
            proof = Some(self.parse_proof()?);
        }
        Ok(Step { level, label, kind, proof, span: self.span_from(start) })
    }

    fn starts_definition(&self) -> bool {
        !self.at_step_header()
            && (self.is_ident_at(0) || self.prefix_decl_lex().is_some() || self.is_kw("RECURSIVE") || self.is_kw("LOCAL"))
    }

    fn parse_step_kind(&mut self) -> PResult<StepKind> {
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
                StepKind::Use(self.parse_by_clause(true)?)
            }
            Some("HIDE") => {
                self.advance();
                StepKind::Hide(self.parse_by_clause(true)?)
            }
            Some("DEFINE") => {
                self.advance();
                let mut defs = Vec::new();
                while self.starts_definition() && !self.is_kw("RECURSIVE") {
                    defs.push(self.parse_nested_def()?);
                }
                if defs.is_empty() {
                    return self.expected("a definition");
                }
                StepKind::Define(defs)
            }
            Some("INSTANCE") => {
                StepKind::Define(vec![self.unit(|p| {
                    Ok(UnitKind::Instance { local: false, inst: p.parse_instance_body()? })
                })?])
            }
            _ => {
                // a definition written directly as a step: `<1> P(b) == ...`
                if self.is_ident_at(0) || self.prefix_decl_lex().is_some() {
                    if let Some(def) = self.attempt(|p| p.unit(|p| p.parse_definition(false))) {
                        let mut defs = vec![def];
                        while self.starts_definition() && !self.is_kw("RECURSIVE") {
                            defs.push(self.parse_nested_def()?);
                        }
                        return Ok(StepKind::Define(defs));
                    }
                }
                StepKind::Assert(self.parse_assertion()?)
            }
        })
    }

    fn parse_instance_body(&mut self) -> PResult<Instance> {
        self.expect_kw("INSTANCE")?;
        let module = self.field_name()?;
        let mut subs = Vec::new();
        if self.is_kw("WITH") {
            self.advance();
            loop {
                let n = match self.tok().clone() {
                    Tok::Sym(op) if op != "_" && ops::infix(&op).is_some() => self.name_here(op),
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

    fn parse_definition(&mut self, local: bool) -> PResult<UnitKind> {
        // prefix-operator definition: `- a == ...`
        if let Some(s) = self.prefix_decl_lex() {
            if self.is_ident_at(1) && self.is_sym_at(2, "==") {
                let op = self.name_here(s);
                let p = self.expect_ident()?;
                self.advance(); // ==
                let body = self.parse_expr()?;
                return Ok(UnitKind::OpDef {
                    local,
                    def: OpDef { name: op, fixity: Fixity::Prefix, params: vec![Self::plain(p)], body },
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
            return Ok(UnitKind::FnDef { local, name, bounds, body });
        }
        if let Tok::Sym(s) = self.tok().clone() {
            if ops::infix(&s).is_some() && self.is_ident_at(1) && self.is_sym_at(2, "==") {
                let op = self.name_here(s);
                let rhs = self.expect_ident()?;
                self.advance(); // ==
                let body = self.parse_expr()?;
                return Ok(UnitKind::OpDef {
                    local,
                    def: OpDef {
                        name: op,
                        fixity: Fixity::Infix,
                        params: vec![Self::plain(name), Self::plain(rhs)],
                        body,
                    },
                });
            }
            if ops::postfix(&s).is_some() && self.is_sym_at(1, "==") {
                let op = self.name_here(s);
                self.advance(); // ==
                let body = self.parse_expr()?;
                return Ok(UnitKind::OpDef {
                    local,
                    def: OpDef { name: op, fixity: Fixity::Postfix, params: vec![Self::plain(name)], body },
                });
            }
        }
        let params = if self.is_sym("(") { self.parse_params()? } else { vec![] };
        self.expect_sym("==")?;
        if self.is_kw("INSTANCE") {
            let inst = self.parse_instance_body()?;
            return Ok(UnitKind::NamedInstance { local, name, params, inst });
        }
        let body = self.parse_expr()?;
        Ok(UnitKind::OpDef { local, def: OpDef { name, fixity: Fixity::Plain, params, body } })
    }

    // ---------- modules ----------
    fn parse_unit(&mut self) -> PResult<UnitKind> {
        let kw = match self.tok() {
            Tok::Kw(k) => Some(*k),
            _ => None,
        };
        match kw {
            Some("CONSTANT") | Some("CONSTANTS") => {
                self.advance();
                Ok(UnitKind::Constants(self.parse_decl_list()?))
            }
            Some("VARIABLE") | Some("VARIABLES") => {
                self.advance();
                let mut v = vec![self.expect_ident()?];
                while self.is_sym(",") {
                    self.advance();
                    v.push(self.expect_ident()?);
                }
                Ok(UnitKind::Variables(v))
            }
            Some("RECURSIVE") => {
                self.advance();
                Ok(UnitKind::Recursive(self.parse_decl_list()?))
            }
            Some(k @ ("ASSUME" | "ASSUMPTION" | "AXIOM")) => {
                let _ = k;
                self.advance();
                let name = self.optional_name();
                Ok(UnitKind::Assume { name, expr: self.parse_expr()? })
            }
            Some(k @ ("THEOREM" | "LEMMA" | "PROPOSITION" | "COROLLARY")) => {
                self.advance();
                let name = self.optional_name();
                let expr = self.parse_assertion()?;
                let proof = if self.begins_proof() { Some(self.parse_proof()?) } else { None };
                Ok(UnitKind::Theorem { kind: k.to_string(), name, expr, proof })
            }
            Some(k @ ("USE" | "HIDE")) => {
                self.advance();
                let clause = self.parse_by_clause(false)?;
                Ok(UnitKind::Use { hide: k == "HIDE", clause })
            }
            Some("LOCAL") => {
                self.advance();
                if self.is_kw("INSTANCE") {
                    Ok(UnitKind::Instance { local: true, inst: self.parse_instance_body()? })
                } else {
                    self.parse_definition(true)
                }
            }
            Some("INSTANCE") => Ok(UnitKind::Instance { local: false, inst: self.parse_instance_body()? }),
            Some("EXTENDS") => Err(self.error_here("`EXTENDS` must come right after the module header".into())),
            _ => self.parse_definition(false),
        }
    }

    fn optional_name(&mut self) -> Option<Name> {
        if self.is_ident_at(0) && self.is_sym_at(1, "==") {
            let n = self.expect_ident().ok();
            self.advance();
            n
        } else {
            None
        }
    }

    pub fn parse_module(&mut self) -> PResult<Module> {
        self.nested(Self::parse_module_body)
    }

    fn parse_module_body(&mut self) -> PResult<Module> {
        let start = self.start();
        if !matches!(self.tok(), Tok::Sep) {
            return self.expected("`---- MODULE`");
        }
        self.advance();
        self.expect_kw("MODULE")?;
        let name = self.field_name()?;
        if !matches!(self.tok(), Tok::Sep) {
            return self.expected("`----` after the module name");
        }
        self.advance();
        let mut extends = Vec::new();
        if self.is_kw("EXTENDS") {
            self.advance();
            extends.push(self.field_name()?);
            while self.is_sym(",") {
                self.advance();
                extends.push(self.field_name()?);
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
                        units.push(self.unit(|p| Ok(UnitKind::Module(p.parse_module()?)))?);
                    } else {
                        self.advance();
                    }
                }
                _ => units.push(self.unit(Self::parse_unit)?),
            }
        }
        Ok(Module { name, extends, units, span: self.span_from(start) })
    }
}

/// Parse a complete TLA+ source file (text outside the module is ignored).
pub fn parse_module(src: &str) -> PResult<Module> {
    parse_module_with(src, ops::Dialect::default())
}

pub fn parse_module_with(src: &str, dialect: ops::Dialect) -> PResult<Module> {
    Parser::new(tokenize_with(src, true, dialect != ops::Dialect::Sany2024)).with_dialect(dialect).parse_module()
}

/// Parse a single expression (no module wrapper).
pub fn parse_expression(src: &str) -> PResult<Expr> {
    parse_expression_with(src, ops::Dialect::default())
}

pub fn parse_expression_with(src: &str, dialect: ops::Dialect) -> PResult<Expr> {
    let mut p = Parser::new(tokenize_with(src, false, dialect != ops::Dialect::Sany2024)).with_dialect(dialect);
    let e = p.parse_expr()?;
    if !matches!(p.tok(), Tok::Eof) {
        return p.expected("end of expression");
    }
    Ok(e)
}
