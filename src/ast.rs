//! AST for TLA+ modules and expressions, with a compact `Display` pretty-printer.
use std::fmt::{self, Display, Formatter};

#[derive(Debug, Clone, PartialEq)]
pub struct Module {
    pub name: String,
    pub extends: Vec<String>,
    pub units: Vec<Unit>,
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
    pub name: String,
    pub arity: usize,
    pub fixity: Fixity,
}

#[derive(Debug, Clone, PartialEq)]
pub struct OpDef {
    pub name: String,
    pub fixity: Fixity,
    pub params: Vec<OpDecl>,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Instance {
    pub module: String,
    pub subs: Vec<(String, Expr)>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Unit {
    Constants(Vec<OpDecl>),
    Variables(Vec<String>),
    Assume { name: Option<String>, expr: Expr },
    Theorem { kind: String, name: Option<String>, expr: Expr, proof: Option<Proof> },
    Recursive(Vec<OpDecl>),
    OpDef { local: bool, def: OpDef },
    FnDef { local: bool, name: String, bounds: Vec<QBound>, body: Expr },
    Instance { local: bool, inst: Instance },
    NamedInstance { local: bool, name: String, params: Vec<OpDecl>, inst: Instance },
    Use { hide: bool, clause: ByClause },
    Module(Module),
}

/// `[ONLY] facts [DEF defs]` of BY / USE / HIDE.
#[derive(Debug, Clone, PartialEq)]
pub struct ByClause {
    pub only: bool,
    pub facts: Vec<Expr>,
    pub defs: Vec<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Proof {
    Obvious,
    Omitted,
    By(ByClause),
    Steps(Vec<Step>),
}

/// A numbered proof step `<level>label. kind [proof]`. `level` is a number, `*` or `+`.
#[derive(Debug, Clone, PartialEq)]
pub struct Step {
    pub level: String,
    pub label: Option<String>,
    pub kind: StepKind,
    pub proof: Option<Proof>,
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
    Id(String),
    Tuple(Vec<String>),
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
    pub name: String,
    pub args: Option<Vec<Expr>>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CaseArm {
    /// `None` is the `OTHER` arm.
    pub guard: Option<Expr>,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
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
    Lambda { params: Vec<String>, body: Box<Expr> },
}

fn join<T: Display>(items: &[T], sep: &str) -> String {
    items.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(sep)
}

impl Display for BoundName {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            BoundName::Id(s) => write!(f, "{s}"),
            BoundName::Tuple(v) => write!(f, "<<{}>>", v.join(", ")),
        }
    }
}

impl Display for QBound {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}", join(&self.names, ", "))?;
        if let Some(d) = &self.domain {
            write!(f, " \\in {d}")?;
        }
        Ok(())
    }
}

impl Display for PathElem {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            PathElem::Field(n) => write!(f, ".{n}"),
            PathElem::Index(a) => write!(f, "[{}]", join(a, ", ")),
        }
    }
}

impl Display for Segment {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}", self.name)?;
        if let Some(a) = &self.args {
            write!(f, "({})", join(a, ", "))?;
        }
        Ok(())
    }
}

impl Display for Expr {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        use Expr::*;
        match self {
            Ident(s) | Number(s) => write!(f, "{s}"),
            Str(s) => write!(f, "\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"")),
            At => write!(f, "@"),
            Apply { name, args } => write!(f, "{name}({})", join(args, ", ")),
            Qualified(segs) => write!(f, "{}", join(segs, "!")),
            Prefix { op, arg } => {
                if op.starts_with('\\') || op.chars().all(|c| c.is_ascii_alphabetic()) {
                    write!(f, "{op} {arg}")
                } else {
                    write!(f, "{op}{arg}")
                }
            }
            Infix { op, lhs, rhs } => write!(f, "{lhs} {op} {rhs}"),
            Postfix { op, arg } => write!(f, "{arg}{op}"),
            Paren(e) => write!(f, "({e})"),
            FnApply { f: func, args } => write!(f, "{func}[{}]", join(args, ", ")),
            Field { base, name } => write!(f, "{base}.{name}"),
            Tuple(v) => write!(f, "<<{}>>", join(v, ", ")),
            SetEnum(v) => write!(f, "{{{}}}", join(v, ", ")),
            SetFilter { name, domain, pred } => write!(f, "{{{name} \\in {domain} : {pred}}}"),
            SetMap { expr, bounds } => write!(f, "{{{expr} : {}}}", join(bounds, ", ")),
            FnCons { bounds, body } => write!(f, "[{} |-> {body}]", join(bounds, ", ")),
            FnSet { dom, range } => write!(f, "[{dom} -> {range}]"),
            Record(v) => {
                let parts: Vec<String> = v.iter().map(|(n, e)| format!("{n} |-> {e}")).collect();
                write!(f, "[{}]", parts.join(", "))
            }
            RecordSet(v) => {
                let parts: Vec<String> = v.iter().map(|(n, e)| format!("{n} : {e}")).collect();
                write!(f, "[{}]", parts.join(", "))
            }
            Except { base, updates } => {
                let parts: Vec<String> = updates
                    .iter()
                    .map(|(p, e)| format!("!{} = {e}", p.iter().map(|x| x.to_string()).collect::<String>()))
                    .collect();
                write!(f, "[{base} EXCEPT {}]", parts.join(", "))
            }
            BoxAction { action, sub } => write!(f, "[{action}]_{sub}"),
            AngleAction { actions, sub } => write!(f, "<<{}>>_{sub}", join(actions, ", ")),
            Bracket(e) => write!(f, "[{e}]"),
            FairCond { kind, sub, action } => {
                let k = if *kind == Fair::Weak { "WF" } else { "SF" };
                write!(f, "{k}_{sub}({action})")
            }
            Quant { q, bounds, body } => {
                let s = match q {
                    self::Quant::Forall => "\\A",
                    self::Quant::Exists => "\\E",
                    self::Quant::TForall => "\\AA",
                    self::Quant::TExists => "\\EE",
                };
                write!(f, "{s} {} : {body}", join(bounds, ", "))
            }
            Choose { name, domain, body } => {
                write!(f, "CHOOSE {name}")?;
                if let Some(d) = domain {
                    write!(f, " \\in {d}")?;
                }
                write!(f, " : {body}")
            }
            If { cond, then_branch, else_branch } => {
                write!(f, "IF {cond} THEN {then_branch} ELSE {else_branch}")
            }
            Case { arms } => {
                let parts: Vec<String> = arms
                    .iter()
                    .map(|a| match &a.guard {
                        Some(g) => format!("{g} -> {}", a.body),
                        None => format!("OTHER -> {}", a.body),
                    })
                    .collect();
                write!(f, "CASE {}", parts.join(" [] "))
            }
            Let { defs, body } => write!(f, "LET {} IN {body}", join(defs, " ")),
            Label { label, body } => write!(f, "{label} :: {body}"),
            AssumeProve { assumes, goal } => write!(f, "ASSUME {} PROVE {goal}", join(assumes, ", ")),
            Lambda { params, body } => write!(f, "LAMBDA {} : {body}", params.join(", ")),
            Junction { kind, items } => {
                let b = if *kind == self::Junction::And { "/\\" } else { "\\/" };
                let parts: Vec<String> = items.iter().map(|i| format!("{b} {i}")).collect();
                write!(f, "({})", parts.join(" "))
            }
        }
    }
}

impl Display for OpDecl {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self.fixity {
            Fixity::Plain => {
                write!(f, "{}", self.name)?;
                if self.arity > 0 {
                    write!(f, "({})", vec!["_"; self.arity].join(", "))?;
                }
                Ok(())
            }
            Fixity::Prefix => write!(f, "{} _", self.name),
            Fixity::Infix => write!(f, "_ {} _", self.name),
            Fixity::Postfix => write!(f, "_ {}", self.name),
        }
    }
}

impl Display for Instance {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "INSTANCE {}", self.module)?;
        if !self.subs.is_empty() {
            let parts: Vec<String> = self.subs.iter().map(|(n, e)| format!("{n} <- {e}")).collect();
            write!(f, " WITH {}", parts.join(", "))?;
        }
        Ok(())
    }
}

impl Display for Unit {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let loc = |l: &bool| if *l { "LOCAL " } else { "" };
        match self {
            Unit::Constants(d) => write!(f, "CONSTANT {}", join(d, ", ")),
            Unit::Variables(v) => write!(f, "VARIABLE {}", v.join(", ")),
            Unit::Assume { name, expr } => match name {
                Some(n) => write!(f, "ASSUME {n} == {expr}"),
                None => write!(f, "ASSUME {expr}"),
            },
            Unit::Theorem { kind, name, expr, proof } => {
                match name {
                    Some(n) => write!(f, "{kind} {n} == {expr}")?,
                    None => write!(f, "{kind} {expr}")?,
                }
                match proof {
                    None => Ok(()),
                    Some(p) => write!(f, " PROOF {p}"),
                }
            }
            Unit::Recursive(d) => write!(f, "RECURSIVE {}", join(d, ", ")),
            Unit::OpDef { local, def } => {
                write!(f, "{}", loc(local))?;
                let p = &def.params;
                match def.fixity {
                    Fixity::Plain => {
                        write!(f, "{}", def.name)?;
                        if !p.is_empty() {
                            write!(f, "({})", join(p, ", "))?;
                        }
                    }
                    Fixity::Prefix => write!(f, "{} {}", def.name, p[0])?,
                    Fixity::Infix => write!(f, "{} {} {}", p[0], def.name, p[1])?,
                    Fixity::Postfix => write!(f, "{} {}", p[0], def.name)?,
                }
                write!(f, " == {}", def.body)
            }
            Unit::FnDef { local, name, bounds, body } => {
                write!(f, "{}{name}[{}] == {body}", loc(local), join(bounds, ", "))
            }
            Unit::Instance { local, inst } => write!(f, "{}{inst}", loc(local)),
            Unit::NamedInstance { local, name, params, inst } => {
                write!(f, "{}{name}", loc(local))?;
                if !params.is_empty() {
                    write!(f, "({})", join(params, ", "))?;
                }
                write!(f, " == {inst}")
            }
            Unit::Use { hide, clause } => {
                write!(f, "{}{}", if *hide { "HIDE" } else { "USE" }, clause_text(clause))
            }
            Unit::Module(m) => write!(f, "{m}"),
        }
    }
}

impl Display for Module {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        writeln!(f, "---- MODULE {} ----", self.name)?;
        if !self.extends.is_empty() {
            writeln!(f, "EXTENDS {}", self.extends.join(", "))?;
        }
        for u in &self.units {
            writeln!(f, "{u}")?;
        }
        write!(f, "====")
    }
}

fn clause_text(c: &ByClause) -> String {
    let mut out = String::new();
    if c.only {
        out += " ONLY";
    }
    if !c.facts.is_empty() {
        out += &format!(" {}", join(&c.facts, ", "));
    }
    if !c.defs.is_empty() {
        out += &format!(" DEF {}", c.defs.join(", "));
    }
    out
}

impl Display for Proof {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Proof::Obvious => write!(f, "OBVIOUS"),
            Proof::Omitted => write!(f, "OMITTED"),
            Proof::By(c) => write!(f, "BY{}", clause_text(c)),
            Proof::Steps(v) => write!(f, "{}", join(v, " ")),
        }
    }
}

impl Display for Assume {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Assume::Fact(e) => write!(f, "{e}"),
            Assume::New { kind, decl, domain } => {
                write!(f, "NEW ")?;
                if let Some(k) = kind {
                    write!(f, "{k} ")?;
                }
                write!(f, "{decl}")?;
                if let Some(d) = domain {
                    write!(f, " \\in {d}")?;
                }
                Ok(())
            }
        }
    }
}

impl Display for Step {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "<{}>{}. ", self.level, self.label.as_deref().unwrap_or(""))?;
        match &self.kind {
            StepKind::Qed => write!(f, "QED")?,
            StepKind::Suffices(e) => write!(f, "SUFFICES {e}")?,
            StepKind::Assert(e) => write!(f, "{e}")?,
            StepKind::Case(e) => write!(f, "CASE {e}")?,
            StepKind::Pick { bounds, body } => write!(f, "PICK {} : {body}", join(bounds, ", "))?,
            StepKind::Have(e) => write!(f, "HAVE {e}")?,
            StepKind::Take(b) => write!(f, "TAKE {}", join(b, ", "))?,
            StepKind::Witness(v) => write!(f, "WITNESS {}", join(v, ", "))?,
            StepKind::Use(c) => write!(f, "USE{}", clause_text(c))?,
            StepKind::Hide(c) => write!(f, "HIDE{}", clause_text(c))?,
            StepKind::Define(d) => write!(f, "DEFINE {}", join(d, " "))?,
        }
        if let Some(p) = &self.proof {
            write!(f, " {p}")?;
        }
        Ok(())
    }
}
