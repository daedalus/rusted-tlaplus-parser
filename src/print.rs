//! `Display` for the AST: TLA+ text that parses to the same tree.
//!
//! The items of a `/\` or `\/` list go on lines of their own, aligned below each other, since the
//! list ends where the alignment does. The printer therefore keeps track of the column.
use crate::ast::*;
use crate::deep::deeper;
use std::fmt::{self, Display, Formatter};

#[derive(Default)]
struct Printer {
    out: String,
    /// Characters since the last line break.
    col: usize,
    /// First column to the right of the bullet of the innermost list being printed.
    left: usize,
    /// Column of the outermost list that ends where the output ends. An operator that comes next
    /// would become part of the last item, unless it is written to the left of this column.
    open_list: Option<usize>,
    /// The output ends with an operator symbol, which could run into the next token.
    after_symbol: bool,
}

impl Printer {
    fn text(&mut self, s: &str) {
        if s.is_empty() {
            return;
        }
        if std::mem::take(&mut self.after_symbol) && !s.starts_with([' ', '\n', ',']) {
            self.text(" ");
        }
        self.out.push_str(s);
        self.col = match s.rfind('\n') {
            Some(i) => s[i + 1..].chars().count(),
            None => self.col + s.chars().count(),
        };
        self.open_list = None;
    }

    /// The name of an operator, without its operands if it is a symbol. `(+)` is an operator of its
    /// own and `(*` starts a comment, so symbols are kept apart from what precedes them.
    fn operator(&mut self, name: &str) {
        if is_symbol(name) && !self.out.is_empty() && !self.out.ends_with([' ', '\n']) {
            self.text(" ");
        }
        self.text(name);
    }

    fn new_line(&mut self, col: usize) {
        self.text("\n");
        self.text(&" ".repeat(col));
    }

    /// Makes room for a list that starts here and is followed by an operator.
    fn before_operand(&mut self, e: &Expr) {
        if self.col == self.left && matches!(first(e).kind, ExprKind::Junction { .. }) {
            self.text(" ");
        }
    }

    /// Text that continues the expression just printed, such as an infix operator.
    fn after_operand(&mut self, s: &str) {
        match self.open_list {
            // Lists with something after them start to the right of `left`.
            Some(col) => {
                let s = s.trim_start();
                self.new_line(self.left.max(col.saturating_sub(s.trim_end().chars().count() + 1)).min(col - 1));
                self.text(s);
            }
            None => self.text(s),
        }
    }
}

/// Whether a name consists of punctuation, like `+` and `\\X`. The names of steps, like `<1>a`, do not.
fn is_symbol(name: &str) -> bool {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let step = name.starts_with('<') && name.ends_with(word);
    !name.starts_with(word) && !step && !matches!(name, "" | "@" | ":")
}

/// The leftmost operand in an expression.
fn first(mut e: &Expr) -> &Expr {
    use ExprKind::*;
    while let Infix { lhs: x, .. } | Postfix { arg: x, .. } | FnApply { f: x, .. } | Field { base: x, .. } | Label { label: x, .. } = &e.kind {
        e = x;
    }
    e
}

trait Print {
    fn print(&self, p: &mut Printer);
}

/// Prints its arguments one after the other.
macro_rules! put {
    ($p:expr, $($x:expr),+ $(,)?) => {{ $($x.print($p);)+ }};
}

impl<T: Print + ?Sized> Print for &T {
    fn print(&self, p: &mut Printer) {
        (**self).print(p)
    }
}

impl<T: Print + ?Sized> Print for Box<T> {
    fn print(&self, p: &mut Printer) {
        (**self).print(p)
    }
}

impl Print for str {
    fn print(&self, p: &mut Printer) {
        p.text(self)
    }
}

impl Print for String {
    fn print(&self, p: &mut Printer) {
        p.text(self)
    }
}

impl Print for Name {
    fn print(&self, p: &mut Printer) {
        p.text(&self.text)
    }
}

/// Items with a separator between them.
struct List<'a, T>(&'a [T], &'a str);

impl<T: Print> Print for List<'_, T> {
    fn print(&self, p: &mut Printer) {
        for (i, x) in self.0.iter().enumerate() {
            if i > 0 {
                p.text(self.1);
            }
            x.print(p);
        }
    }
}

/// A field name or parameter and its value.
struct Pair<'a, N>(&'a N, &'a str, &'a Expr);

impl<N: Print> Print for Pair<'_, N> {
    fn print(&self, p: &mut Printer) {
        put!(p, self.0, self.1, self.2)
    }
}

fn pairs<'a, N>(pairs: &'a [(N, Expr)], sep: &'a str) -> Vec<Pair<'a, N>> {
    pairs.iter().map(|(n, e)| Pair(n, sep, e)).collect()
}

/// `(items)`
struct Args<'a, T>(&'a [T]);

impl<T: Print> Print for Args<'_, T> {
    fn print(&self, p: &mut Printer) {
        put!(p, "(", List(self.0, ", "), ")")
    }
}

/// `(items)`, or nothing if there are none.
struct Params<'a, T>(&'a [T]);

impl<T: Print> Print for Params<'_, T> {
    fn print(&self, p: &mut Printer) {
        if !self.0.is_empty() {
            Args(self.0).print(p)
        }
    }
}

impl<T: Print> Print for Option<T> {
    fn print(&self, p: &mut Printer) {
        if let Some(x) = self {
            x.print(p)
        }
    }
}

/// ` \in domain`, if there is one.
struct In<'a>(Option<&'a Expr>);

impl Print for In<'_> {
    fn print(&self, p: &mut Printer) {
        if let Some(d) = self.0 {
            put!(p, " \\in ", d)
        }
    }
}

impl Print for BoundName {
    fn print(&self, p: &mut Printer) {
        match self {
            BoundName::Id(s) => s.print(p),
            BoundName::Tuple(v) => put!(p, "<<", List(v, ", "), ">>"),
        }
    }
}

impl Print for QBound {
    fn print(&self, p: &mut Printer) {
        put!(p, List(&self.names, ", "), In(self.domain.as_ref()))
    }
}

impl Print for PathElem {
    fn print(&self, p: &mut Printer) {
        match self {
            PathElem::Field(n) => put!(p, ".", n),
            PathElem::Index(a) => put!(p, "[", List(a, ", "), "]"),
        }
    }
}

impl Print for Segment {
    fn print(&self, p: &mut Printer) {
        put!(p, self.name, self.args.as_ref().map(|a| Args(a)))
    }
}

impl Print for CaseArm {
    fn print(&self, p: &mut Printer) {
        match &self.guard {
            Some(g) => put!(p, g, " -> ", self.body),
            None => put!(p, "OTHER -> ", self.body),
        }
    }
}

impl Print for Expr {
    fn print(&self, p: &mut Printer) {
        deeper(|| print_expr(self, p))
    }
}

fn print_expr(e: &Expr, p: &mut Printer) {
    use ExprKind::*;
    match &e.kind {
        Ident(s) => {
            p.operator(s);
            p.after_symbol = is_symbol(s);
        }
        Number(s) => s.print(p),
        Str(s) => {
            let mut text = String::from("\"");
            for c in s.chars() {
                match c {
                    '\\' => text += "\\\\",
                    '"' => text += "\\\"",
                    '\n' => text += "\\n",
                    '\t' => text += "\\t",
                    '\r' => text += "\\r",
                    '\x0c' => text += "\\f",
                    c => text.push(c),
                }
            }
            put!(p, text, "\"")
        }
        At => p.text("@"),
        Apply { name, args } => {
            p.operator(name);
            put!(p, "(", List(args, ", "), ")")
        }
        Qualified(segs) => {
            for (i, s) in segs.iter().enumerate() {
                match i {
                    0 => p.operator(&s.name),
                    // `!!` is an operator
                    _ => put!(p, if s.name.starts_with('!') { "! " } else { "!" }, s.name),
                }
                put!(p, s.args.as_ref().map(|a| Args(a)));
            }
            let last = segs.last().filter(|s| s.args.is_none());
            p.after_symbol = last.is_some_and(|s| is_symbol(&s.name));
        }
        Prefix { op, arg } => {
            // `- -x` must not become `--x`
            let minus = match &first(arg).kind {
                Ident(s) | Prefix { op: s, .. } | Apply { name: s, .. } => s.starts_with('-'),
                Qualified(segs) => segs.first().is_some_and(|s| s.name.starts_with('-')),
                Junction { .. } => true,
                _ => false,
            };
            op.print(p);
            if minus || op.starts_with('\\') || op.chars().all(|c| c.is_ascii_alphabetic()) {
                p.text(" ");
            }
            arg.print(p)
        }
        Infix { op, lhs, rhs } => {
            p.before_operand(lhs);
            lhs.print(p);
            p.after_operand(&format!(" {op} "));
            rhs.print(p)
        }
        Postfix { op, arg } => {
            p.before_operand(arg);
            arg.print(p);
            p.after_operand(op)
        }
        Paren(e) => put!(p, "(", e, ")"),
        FnApply { f, args } => {
            p.before_operand(f);
            f.print(p);
            p.after_operand("[");
            put!(p, List(args, ", "), "]")
        }
        Field { base, name } => {
            p.before_operand(base);
            base.print(p);
            p.after_operand(&format!(".{name}"))
        }
        Tuple(v) => put!(p, "<<", List(v, ", "), ">>"),
        SetEnum(v) => put!(p, "{", List(v, ", "), "}"),
        SetFilter { name, domain, pred } => put!(p, "{", name, " \\in ", domain, " : ", pred, "}"),
        SetMap { expr, bounds } => put!(p, "{", expr, " : ", List(bounds, ", "), "}"),
        FnCons { bounds, body } => put!(p, "[", List(bounds, ", "), " |-> ", body, "]"),
        FnSet { dom, range } => put!(p, "[", dom, " -> ", range, "]"),
        Record(v) => put!(p, "[", List(&pairs(v, " |-> "), ", "), "]"),
        RecordSet(v) => put!(p, "[", List(&pairs(v, " : "), ", "), "]"),
        Except { base, updates } => {
            put!(p, "[", base, " EXCEPT ");
            for (i, (path, value)) in updates.iter().enumerate() {
                put!(p, if i > 0 { ", !" } else { "!" }, List(path, ""), " = ", value)
            }
            p.text("]")
        }
        BoxAction { action, sub } => put!(p, "[", action, "]_", sub),
        AngleAction { actions, sub } => put!(p, "<<", List(actions, ", "), ">>_", sub),
        Bracket(e) => put!(p, "[", e, "]"),
        FairCond { kind, sub, action } => {
            put!(p, if *kind == Fair::Weak { "WF_" } else { "SF_" }, sub, "(", action, ")")
        }
        Quant { q, bounds, body } => {
            let s = match q {
                self::Quant::Forall => "\\A ",
                self::Quant::Exists => "\\E ",
                self::Quant::TForall => "\\AA ",
                self::Quant::TExists => "\\EE ",
            };
            put!(p, s, List(bounds, ", "), " : ", body)
        }
        Choose { name, domain, body } => put!(p, "CHOOSE ", name, In(domain.as_deref()), " : ", body),
        If { cond, then_branch, else_branch } => {
            put!(p, "IF ", cond, " THEN ", then_branch, " ELSE ", else_branch)
        }
        Case { arms } => put!(p, "CASE ", List(arms, " [] ")),
        Let { defs, body } => put!(p, "LET ", List(defs, " "), " IN ", body),
        Label { label, body } => put!(p, label, " :: ", body),
        AssumeProve { assumes, goal } => put!(p, "ASSUME ", List(assumes, ", "), " PROVE ", goal),
        Lambda { params, body } => put!(p, "LAMBDA ", List(params, ", "), " : ", body),
        Junction { kind, items } => {
            let bullet = if *kind == self::Junction::And { "/\\ " } else { "\\/ " };
            let (col, left) = (p.col, p.left);
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    p.new_line(col);
                }
                p.text(bullet);
                p.left = col + 1;
                item.print(p);
            }
            p.left = left;
            p.open_list = Some(col);
        }
    }
}

impl Print for OpDecl {
    fn print(&self, p: &mut Printer) {
        match self.fixity {
            Fixity::Plain => put!(p, self.name, Params(&vec!["_"; self.arity])),
            Fixity::Prefix => put!(p, self.name, " _"),
            Fixity::Infix => put!(p, "_ ", self.name, " _"),
            Fixity::Postfix => put!(p, "_ ", self.name),
        }
    }
}

impl Print for Instance {
    fn print(&self, p: &mut Printer) {
        put!(p, "INSTANCE ", self.module);
        if !self.subs.is_empty() {
            put!(p, " WITH ", List(&pairs(&self.subs, " <- "), ", "))
        }
    }
}

impl Print for Unit {
    fn print(&self, p: &mut Printer) {
        let loc = |l: &bool| if *l { "LOCAL " } else { "" };
        let named = |n: &Option<Name>| n.as_ref().map(|n| format!("{n} == "));
        match &self.kind {
            UnitKind::Constants(d) => put!(p, "CONSTANT ", List(d, ", ")),
            UnitKind::Variables(v) => put!(p, "VARIABLE ", List(v, ", ")),
            UnitKind::Assume { name, expr } => put!(p, "ASSUME ", named(name), expr),
            UnitKind::Theorem { kind, name, expr, proof } => {
                put!(p, kind, " ", named(name), expr);
                if let Some(proof) = proof {
                    put!(p, " PROOF ", proof)
                }
            }
            UnitKind::Recursive(d) => put!(p, "RECURSIVE ", List(d, ", ")),
            UnitKind::OpDef { local, def } => {
                loc(local).print(p);
                let params = &def.params;
                match def.fixity {
                    Fixity::Plain => put!(p, def.name, Params(params)),
                    Fixity::Prefix => put!(p, def.name, " ", params[0]),
                    Fixity::Infix => put!(p, params[0], " ", def.name, " ", params[1]),
                    Fixity::Postfix => put!(p, params[0], " ", def.name),
                }
                put!(p, " == ", def.body)
            }
            UnitKind::FnDef { local, name, bounds, body } => {
                put!(p, loc(local), name, "[", List(bounds, ", "), "] == ", body)
            }
            UnitKind::Instance { local, inst } => put!(p, loc(local), inst),
            UnitKind::NamedInstance { local, name, params, inst } => {
                put!(p, loc(local), name, Params(params), " == ", inst)
            }
            UnitKind::Use { hide, clause } => put!(p, if *hide { "HIDE" } else { "USE" }, clause),
            UnitKind::Module(m) => m.print(p),
        }
    }
}

impl Print for Module {
    fn print(&self, p: &mut Printer) {
        deeper(|| {
            put!(p, "---- MODULE ", self.name, " ----\n");
            if !self.extends.is_empty() {
                put!(p, "EXTENDS ", List(&self.extends, ", "), "\n")
            }
            for u in &self.units {
                put!(p, u, "\n")
            }
            p.text("====")
        })
    }
}

/// Each item is preceded by a space.
impl Print for ByClause {
    fn print(&self, p: &mut Printer) {
        if self.only {
            p.text(" ONLY");
        }
        let mut sep = " ";
        for f in &self.facts {
            put!(p, sep, f);
            sep = ", ";
        }
        for m in &self.fact_modules {
            put!(p, sep, "MODULE ", m);
            sep = ", ";
        }
        sep = " DEF ";
        for d in &self.defs {
            put!(p, sep, d);
            sep = ", ";
        }
        for m in &self.def_modules {
            put!(p, sep, "MODULE ", m);
            sep = ", ";
        }
    }
}

impl Print for Proof {
    fn print(&self, p: &mut Printer) {
        match self {
            Proof::Obvious => p.text("OBVIOUS"),
            Proof::Omitted => p.text("OMITTED"),
            Proof::By(c) => put!(p, "BY", c),
            Proof::Steps(v) => List(v, " ").print(p),
        }
    }
}

impl Print for Assume {
    fn print(&self, p: &mut Printer) {
        match self {
            Assume::Fact(e) => e.print(p),
            Assume::New { kind, decl, domain } => {
                p.text("NEW ");
                if let Some(k) = kind {
                    put!(p, k, " ")
                }
                put!(p, decl, In(domain.as_ref()))
            }
        }
    }
}

impl Print for Step {
    fn print(&self, p: &mut Printer) {
        deeper(|| {
            put!(p, "<", self.level, ">", self.label, ". ");
            match &self.kind {
                StepKind::Qed => p.text("QED"),
                StepKind::Suffices(e) => put!(p, "SUFFICES ", e),
                StepKind::Assert(e) => e.print(p),
                StepKind::Case(e) => put!(p, "CASE ", e),
                StepKind::Pick { bounds, body } => put!(p, "PICK ", List(bounds, ", "), " : ", body),
                StepKind::Have(e) => put!(p, "HAVE ", e),
                StepKind::Take(b) => put!(p, "TAKE ", List(b, ", ")),
                StepKind::Witness(v) => put!(p, "WITNESS ", List(v, ", ")),
                StepKind::Use(c) => put!(p, "USE", c),
                StepKind::Hide(c) => put!(p, "HIDE", c),
                StepKind::Define(d) => put!(p, "DEFINE ", List(d, " ")),
            }
            if let Some(proof) = &self.proof {
                // Without `PROOF`, a first step `<*>` would be the next step at this level.
                let implicit = matches!(proof, Proof::Steps(v) if v.first().is_some_and(|s| s.level == "*"));
                put!(p, if implicit { " PROOF " } else { " " }, proof)
            }
        })
    }
}

macro_rules! display {
    ($($type:ident)*) => {$(
        impl Display for $type {
            fn fmt(&self, f: &mut Formatter) -> fmt::Result {
                let mut p = Printer::default();
                self.print(&mut p);
                f.write_str(&p.out)
            }
        }
    )*};
}

display! { BoundName QBound PathElem Segment Expr OpDecl Instance Unit Module Proof Assume Step }
