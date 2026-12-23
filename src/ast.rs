//! AST for TLA+ modules and expressions, with a compact `Display` pretty-printer.
//!
//! `/\` and `\/` lists print on several lines, aligned to the column where the text of the printed
//! node starts. To print one as part of other text, start it in the first column.
//!
//! Every [`Expr`], [`Unit`], [`Module`], [`Step`] and [`Name`] carries the [`Span`] of source text
//! it was parsed from. `==` on these types compares structure only and ignores spans, so a module
//! equals its reparsed pretty-print.
use crate::deep::{self, deeper};
use std::fmt::{self, Debug, Display, Formatter};
use std::ops::Deref;

/// A source position. `line` and `col` are 1-based and `col` counts characters;
/// `offset` is the 0-based byte offset into the source string.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Pos {
    pub offset: usize,
    pub line: usize,
    pub col: usize,
}

/// `Clone` and `Debug` as derived, for the types that contain themselves.
macro_rules! clone_and_debug {
    ($($type:ident { $($field:ident),* })*) => {$(
        impl Clone for $type {
            fn clone(&self) -> Self {
                deeper(|| $type { $($field: self.$field.clone()),* })
            }
        }

        impl Debug for $type {
            fn fmt(&self, f: &mut Formatter) -> fmt::Result {
                deep::debug(self, f, |f| f.debug_struct(stringify!($type))$(.field(stringify!($field), &self.$field))*.finish())
            }
        }
    )*};
}

clone_and_debug! {
    Module { name, extends, units, span }
    Step { level, label, kind, proof, span }
    Expr { kind, span }
}

impl Display for Pos {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// A half-open source range: `end` is the position just after the last character.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: Pos,
    pub end: Pos,
}

impl Span {
    /// The text this span covers; `src` must be the string that was parsed.
    pub fn text<'a>(&self, src: &'a str) -> &'a str {
        &src[self.start.offset..self.end.offset]
    }
}

impl Display for Span {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}-{}", self.start, self.end)
    }
}

/// Same as `Display`, to keep AST dumps readable.
impl Debug for Span {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{self}")
    }
}

/// A declared or referenced name and where it appears. Dereferences to `str`.
#[derive(Clone, Eq)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

impl Deref for Name {
    type Target = str;
    fn deref(&self) -> &str {
        &self.text
    }
}

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
    }
}

impl PartialEq<str> for Name {
    fn eq(&self, other: &str) -> bool {
        self.text == other
    }
}

impl PartialEq<&str> for Name {
    fn eq(&self, other: &&str) -> bool {
        self.text == *other
    }
}

impl Display for Name {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}", self.text)
    }
}

impl Debug for Name {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{:?} @ {}", self.text, self.span)
    }
}

pub struct Module {
    pub name: Name,
    pub extends: Vec<Name>,
    pub units: Vec<Unit>,
    /// From the `----` of the header to the closing `====`.
    pub span: Span,
}

impl PartialEq for Module {
    fn eq(&self, other: &Self) -> bool {
        deeper(|| {
            self.name == other.name && self.extends == other.extends && self.units == other.units
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fixity {
    Plain,
    Prefix,
    Infix,
    Postfix,
}

/// A declared operator: `c`, `F(_, _)`, `_ \prec _`, ...
#[derive(Debug, Clone, PartialEq)]
pub struct OpDecl {
    pub name: Name,
    pub arity: usize,
    pub fixity: Fixity,
}

#[derive(Debug, Clone, PartialEq)]
pub struct OpDef {
    pub name: Name,
    pub fixity: Fixity,
    pub params: Vec<OpDecl>,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Instance {
    pub module: Name,
    pub subs: Vec<(Name, Expr)>,
}

/// A module-level unit, or a definition inside `LET` / `DEFINE`.
/// The span includes a leading `LOCAL` and, for theorems, the proof.
#[derive(Debug, Clone)]
pub struct Unit {
    pub kind: UnitKind,
    pub span: Span,
}

impl PartialEq for Unit {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum UnitKind {
    Constants(Vec<OpDecl>),
    Variables(Vec<Name>),
    Assume { name: Option<Name>, expr: Expr },
    Theorem { kind: String, name: Option<Name>, expr: Expr, proof: Option<Proof> },
    Recursive(Vec<OpDecl>),
    OpDef { local: bool, def: OpDef },
    FnDef { local: bool, name: Name, bounds: Vec<QBound>, body: Expr },
    Instance { local: bool, inst: Instance },
    NamedInstance { local: bool, name: Name, params: Vec<OpDecl>, inst: Instance },
    Use { hide: bool, clause: ByClause },
    Module(Module),
}

/// `[ONLY] facts [DEF defs]` of BY / USE / HIDE.
#[derive(Debug, Clone, PartialEq)]
pub struct ByClause {
    pub only: bool,
    pub facts: Vec<Expr>,
    /// `MODULE M` among the facts.
    pub fact_modules: Vec<Name>,
    pub defs: Vec<Name>,
    /// `MODULE M` after `DEF`.
    pub def_modules: Vec<Name>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Proof {
    Obvious,
    Omitted,
    By(ByClause),
    Steps(Vec<Step>),
}

/// A numbered proof step `<level>label. kind [proof]`. `level` is a number, `*` or `+`.
/// The span covers the header, the step and its proof.
pub struct Step {
    pub level: String,
    pub label: Option<String>,
    pub kind: StepKind,
    pub proof: Option<Proof>,
    pub span: Span,
}

impl PartialEq for Step {
    fn eq(&self, other: &Self) -> bool {
        deeper(|| {
            self.level == other.level && self.label == other.label && self.kind == other.kind && self.proof == other.proof
        })
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum StepKind {
    Qed,
    Suffices(Expr),
    Assert(Expr),
    Case(Expr),
    Pick { bounds: Vec<QBound>, body: Expr },
    Have(Expr),
    Take(Vec<QBound>),
    Witness(Vec<Expr>),
    Use(ByClause),
    Hide(ByClause),
    Define(Vec<Unit>),
}

/// One assumption of `ASSUME ... PROVE ...`.
#[derive(Debug, Clone, PartialEq)]
pub enum Assume {
    New { kind: Option<String>, decl: OpDecl, domain: Option<Expr> },
    Fact(Expr),
}

#[derive(Debug, Clone, PartialEq)]
pub enum BoundName {
    Id(Name),
    Tuple(Vec<Name>),
}

/// `x, y \in S` (domain `None` for unbounded `\E x : P`).
#[derive(Debug, Clone, PartialEq)]
pub struct QBound {
    pub names: Vec<BoundName>,
    pub domain: Option<Expr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Quant {
    Forall,
    Exists,
    TForall,
    TExists,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Junction {
    And,
    Or,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fair {
    Weak,
    Strong,
}

#[derive(Debug, Clone, PartialEq)]
pub enum PathElem {
    Field(String),
    Index(Vec<Expr>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Segment {
    /// Empty (with an empty span) for an argument list on its own, `A!(x, y)`.
    pub name: Name,
    pub args: Option<Vec<Expr>>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CaseArm {
    /// `None` is the `OTHER` arm.
    pub guard: Option<Expr>,
    pub body: Expr,
}

pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        deeper(|| self.kind == other.kind)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum ExprKind {
    Ident(String),
    Number(String),
    Str(String),
    At,
    Apply { name: String, args: Vec<Expr> },
    /// Instance-qualified reference `A(x)!B!C(y)`.
    Qualified(Vec<Segment>),
    Prefix { op: String, arg: Box<Expr> },
    Infix { op: String, lhs: Box<Expr>, rhs: Box<Expr> },
    Postfix { op: String, arg: Box<Expr> },
    Paren(Box<Expr>),
    FnApply { f: Box<Expr>, args: Vec<Expr> },
    Field { base: Box<Expr>, name: String },
    Tuple(Vec<Expr>),
    SetEnum(Vec<Expr>),
    SetFilter { name: BoundName, domain: Box<Expr>, pred: Box<Expr> },
    SetMap { expr: Box<Expr>, bounds: Vec<QBound> },
    FnCons { bounds: Vec<QBound>, body: Box<Expr> },
    FnSet { dom: Box<Expr>, range: Box<Expr> },
    Record(Vec<(String, Expr)>),
    RecordSet(Vec<(String, Expr)>),
    Except { base: Box<Expr>, updates: Vec<(Vec<PathElem>, Expr)> },
    BoxAction { action: Box<Expr>, sub: Box<Expr> },
    AngleAction { actions: Vec<Expr>, sub: Box<Expr> },
    /// `[e]` with no subscript (SANY accepts it syntactically).
    Bracket(Box<Expr>),
    FairCond { kind: Fair, sub: Box<Expr>, action: Box<Expr> },
    Quant { q: Quant, bounds: Vec<QBound>, body: Box<Expr> },
    Choose { name: BoundName, domain: Option<Box<Expr>>, body: Box<Expr> },
    If { cond: Box<Expr>, then_branch: Box<Expr>, else_branch: Box<Expr> },
    Case { arms: Vec<CaseArm> },
    Let { defs: Vec<Unit>, body: Box<Expr> },
    Junction { kind: Junction, items: Vec<Expr> },
    AssumeProve { assumes: Vec<Assume>, goal: Box<Expr> },
    /// `Name :: expr` or `Op(a, b) :: expr`.
    Label { label: Box<Expr>, body: Box<Expr> },
    Lambda { params: Vec<Name>, body: Box<Expr> },
}
