//! Name resolution: links every name in a loaded [`Spec`] to its declaration.
//!
//! The scoping rules are those of SANY's semantic pass (`tla2sany/semantic/Generator.java`):
//! a name must be declared before it is used, and may not be declared again while it is in scope.
//! Labels and subexpression selectors (`Op!lab`, `Op!1!2`) are resolved too. See
//! [`crate::levels`] for what comes next.
use crate::ast::*;
use crate::deep::deeper;
use crate::diag::{Code, Diagnostic};
use crate::hash::{Map, Set};
use crate::loader::Spec;
use crate::ops;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

mod labels;
use labels::{Body, Found, Goal, Label, LabelScope, Selection, path};

/// A place in a [`Spec`]; `file` indexes [`Spec::files`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Location {
    pub file: usize,
    pub span: Span,
}

impl Hash for Location {
    /// The offsets determine the rest of the span.
    fn hash<H: Hasher>(&self, state: &mut H) {
        (self.file, self.span.start.offset, self.span.end.offset).hash(state)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SymbolId(usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SymbolKind {
    /// Part of the language, e.g. `TRUE`, `=` or `ENABLED`. `+` is not: it comes from `Naturals`.
    Builtin,
    Constant,
    Variable,
    /// An operator parameter or a bound variable.
    Param,
    /// An operator or function definition.
    Operator,
    /// `I == INSTANCE M`; its operators are separate symbols named `I!Op`.
    Instance,
    Theorem,
    Assumption,
    /// `NEW ...` in an `ASSUME`.
    NewConstant,
    NewVariable,
    NewState,
    NewAction,
    NewTemporal,
    /// A named proof step, `<1>2`.
    Step,
    /// A nested module.
    Module,
}

#[derive(Debug, Clone)]
pub struct Symbol {
    /// Canonical spelling (see [`ops::canonical`]); unary minus is `-.`.
    pub name: String,
    pub kind: SymbolKind,
    /// The arity of each parameter: `[0, 2]` for `F(x, G(_, _))`.
    pub params: Vec<usize>,
    /// Number of arguments of a function defined with `f[x \in S] == ...`.
    pub fn_args: Option<usize>,
    pub local: bool,
    /// Where the name is declared. For a symbol obtained through `INSTANCE`, the `INSTANCE` unit.
    /// `None` for built-in symbols.
    pub declared: Option<Location>,
    /// For a symbol obtained through `INSTANCE`, the definition in the instantiated module.
    pub instance_of: Option<SymbolId>,
    module: usize,
}

/// What replaces a constant or variable of an instantiated module.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Substitution {
    /// The expression at this index of [`Instance::subs`].
    Explicit(usize),
    /// Not mentioned in `WITH`: the symbol of the same name where the `INSTANCE` appears.
    Implicit(SymbolId),
}

/// What a name with selectors, such as `Op(1)!lab(2)!3`, picks.
#[derive(Debug, Clone)]
pub(crate) struct Selected {
    /// What the arguments in the name stand for, in order.
    pub params: Vec<SelectedParam>,
    /// The units of the instances that the picked part belongs to, outermost first.
    pub instances: Vec<Location>,
    pub target: Target,
    /// The name ends with a label.
    pub by_label: bool,
    expression: Option<Location>,
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum SelectedParam {
    /// The parameters of this definition.
    Of(SymbolId),
    Variable(SymbolId),
    /// A label parameter that was reported as undefined.
    Undefined,
}

#[derive(Debug, Clone)]
pub(crate) enum Target {
    Expr(Location),
    /// Expressions side by side, such as `x, y` in `f[x, y]`.
    Items(Vec<Location>),
    /// A definition inside a `LET`, or a whole function, theorem or step.
    Symbol(SymbolId),
    /// The name of an operator given as an argument.
    Operator(Location),
    Lambda { params: Vec<SymbolId>, body: Location },
    /// Something that only a fact can be, such as `NEW x`.
    Other,
}

#[derive(Debug, Clone, Default)]
pub struct Resolution {
    symbols: Vec<Symbol>,
    refs: Map<Location, SymbolId>,
    instances: Map<Location, Vec<(SymbolId, Substitution)>>,
    module_symbols: Map<Location, Vec<SymbolId>>,
    selected: Map<Location, Selected>,
    pub diagnostics: Vec<Diagnostic>,
}

impl Resolution {
    pub fn symbol(&self, id: SymbolId) -> &Symbol {
        &self.symbols[id.0]
    }

    pub fn symbol_ids(&self) -> impl Iterator<Item = SymbolId> {
        (0..self.symbols.len()).map(SymbolId)
    }

    /// The symbols at the top level of a module, including those it extends or imports. `name`
    /// is the place of the name in the module's header.
    pub fn module_symbols(&self, name: Location) -> &[SymbolId] {
        self.module_symbols.get(&name).map_or(&[], Vec::as_slice)
    }

    /// The symbol a node of `file` refers to. For an expression pass its span: identifiers,
    /// applications, qualified names and operator expressions refer to a symbol. For a name that
    /// is declared, substituted for, or listed after `DEF`, pass the span of the [`Name`]; for a
    /// named proof step, the span of the [`Step`].
    pub fn symbol_at(&self, file: usize, span: Span) -> Option<SymbolId> {
        self.refs.get(&Location { file, span }).copied()
    }

    /// The expression picked by a qualified name with labels or subexpression selectors, such as
    /// `Op!lab` or `Op!1`, given its span. Its parameters and bound variables stand for the
    /// arguments in the name.
    pub fn selected_at(&self, file: usize, span: Span) -> Option<Location> {
        self.selection(Location { file, span })?.expression
    }

    pub(crate) fn selection(&self, at: Location) -> Option<&Selected> {
        self.selected.get(&at)
    }

    pub(crate) fn selections(&self) -> impl Iterator<Item = &Selected> {
        self.selected.values()
    }

    /// The substitutions made by the `INSTANCE` whose unit has this span: one for each constant
    /// and variable of the instantiated module.
    pub fn substitutions(&self, file: usize, unit: Span) -> Option<&[(SymbolId, Substitution)]> {
        self.instances.get(&Location { file, span: unit }).map(Vec::as_slice)
    }

    pub fn has_errors(&self) -> bool {
        self.diagnostics.iter().any(Diagnostic::is_error)
    }
}

/// Resolves all names in `spec`. Problems are listed in [`Resolution::diagnostics`].
pub fn resolve(spec: &Spec) -> Resolution {
    let mut r = Resolver {
        spec,
        file: 0,
        out: Resolution::default(),
        scopes: vec![Scope::default()],
        modules: Vec::new(),
        external: HashMap::new(),
        module: 0,
        except_depth: 0,
        let_depth: 0,
        pending: Vec::new(),
        proof_levels: Vec::new(),
        not_expressions: Map::default(),
        define_steps: Set::default(),
        bodies: Map::default(),
        lets: Map::default(),
        labels: Vec::new(),
        label_scopes: Vec::new(),
        selections: Map::default(),
        goals: Vec::new(),
        goal: None,
        goal_after_new: false,
        assume_depths: Vec::new(),
        except_values: 0,
    };
    for (name, arity) in BUILTINS {
        let symbol = r.new_symbol(name, SymbolKind::Builtin, vec![0; *arity], None);
        r.scopes[0].insert(name.to_string(), symbol);
    }
    for (i, f) in spec.files.iter().enumerate() {
        r.file = i;
        let module = r.module(&f.module);
        r.external.insert(f.module.name.text.clone(), module);
    }
    r.out
}

const BUILTINS: &[(&str, usize)] = &[
    ("STRING", 0), ("FALSE", 0), ("TRUE", 0), ("BOOLEAN", 0), ("=", 2), ("/=", 2), ("'", 1), ("\\lnot", 1),
    ("\\land", 2), ("\\lor", 2), ("\\equiv", 2), ("=>", 2), ("SUBSET", 1), ("UNION", 1), ("DOMAIN", 1),
    ("\\subseteq", 2), ("\\in", 2), ("\\notin", 2), ("\\", 2), ("\\intersect", 2), ("\\union", 2),
    ("\\times", 2), ("~>", 2), ("[]", 1), ("<>", 1), ("ENABLED", 1), ("UNCHANGED", 1), ("\\cdot", 2), ("-+->", 2),
];

/// Nested modules share the scope map with other symbols but live in their own namespace.
fn module_key(name: &str) -> String {
    format!("MODULE {name}")
}

fn is_operator_symbol(s: &str) -> bool {
    ops::infix(s).is_some() || ops::prefix(s).is_some() || ops::postfix(s).is_some() || s == "-."
}

#[derive(Debug, Clone, Default)]
struct Scope {
    by_name: HashMap<String, SymbolId>,
    /// In declaration order, so that importers see symbols in a fixed order.
    order: Vec<(String, SymbolId)>,
}

impl Scope {
    fn insert(&mut self, name: String, id: SymbolId) {
        self.order.push((name.clone(), id));
        self.by_name.insert(name, id);
    }
}

struct ResolvedModule {
    scope: Scope,
    /// Declares (or inherits) no constants or variables, so `INSTANCE` leaves it unchanged.
    parameter_free: bool,
}

/// A `RECURSIVE` declaration still waiting for its definition.
struct Pending {
    symbol: SymbolId,
    let_depth: usize,
}

/// How a name is being used, which decides what it may refer to.
#[derive(Clone, Copy, PartialEq)]
enum Use {
    Expr,
    /// As an operator argument with this many parameters.
    Operator(usize),
    /// In `BY`, `USE` or `HIDE`.
    Fact,
    /// After `DEF`.
    Definition,
}

type Args<'e> = Option<&'e [Expr]>;
/// A part of a qualified name with its arguments. The name of `!(x, y)` is empty.
type Part<'e> = (&'e str, Args<'e>);

struct Resolver<'s> {
    spec: &'s Spec,
    file: usize,
    out: Resolution,
    /// Innermost scope last; the first one holds the built-in symbols.
    scopes: Vec<Scope>,
    modules: Vec<ResolvedModule>,
    external: HashMap<String, usize>,
    /// The module being resolved.
    module: usize,
    /// Number of enclosing `EXCEPT` values (and proof steps) that give `@` a meaning.
    except_depth: usize,
    let_depth: usize,
    pending: Vec<Pending>,
    proof_levels: Vec<i64>,
    /// Theorems and steps that do not stand for an expression, and why.
    not_expressions: Map<SymbolId, Code>,
    /// `DEFINE` steps, which may appear after `DEF`.
    define_steps: Set<SymbolId>,
    /// What each operator, theorem and step stands for.
    bodies: Map<SymbolId, Body<'s>>,
    /// The names defined by each `LET` expression.
    lets: Map<Location, HashMap<String, SymbolId>>,
    labels: Vec<Label<'s>>,
    label_scopes: Vec<LabelScope>,
    /// What each qualified name with selectors stands for.
    selections: Map<Location, Selection<'s>>,
    goals: Vec<Goal>,
    /// The goal whose `ASSUME` is being resolved, and whether a `NEW` was seen in it.
    goal: Option<usize>,
    goal_after_new: bool,
    /// For each enclosing `ASSUME`, whether a `NEW` was seen in it.
    assume_depths: Vec<bool>,
    /// Number of enclosing `EXCEPT` values.
    except_values: usize,
}

impl<'s> Resolver<'s> {
    // ---------- symbols and scopes ----------
    fn report(&mut self, code: Code, span: Span, message: String) {
        let path = self.spec.files[self.file].path.clone();
        self.out.diagnostics.push(Diagnostic { code, message, path, span: Some(span) });
    }

    fn at(&self, span: Span) -> Location {
        Location { file: self.file, span }
    }

    fn new_symbol(&mut self, name: &str, kind: SymbolKind, params: Vec<usize>, span: Option<Span>) -> SymbolId {
        let declared = span.map(|s| self.at(s));
        let module = self.module;
        let name = name.to_string();
        self.out.symbols.push(Symbol {
            name, kind, params, fn_args: None, local: false, declared, instance_of: None, module,
        });
        SymbolId(self.out.symbols.len() - 1)
    }

    fn sym(&self, id: SymbolId) -> &Symbol {
        &self.out.symbols[id.0]
    }

    fn lookup(&self, name: &str) -> Option<SymbolId> {
        self.scopes.iter().rev().find_map(|s| s.by_name.get(name)).copied()
    }

    fn refer(&mut self, span: Span, id: SymbolId) {
        let at = self.at(span);
        self.out.refs.insert(at, id);
    }

    fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.scopes.push(Scope::default());
        let r = f(self);
        self.scopes.pop();
        r
    }

    /// "`x` is already declared at ..."
    fn conflict(&self, name: &str, with: SymbolId) -> String {
        match self.sym(with).declared {
            Some(l) => format!("`{name}` is already declared at {}:{}", self.spec.files[l.file].path, l.span.start),
            None => format!("`{name}` is a built-in operator and cannot be redefined"),
        }
    }

    /// The definition a symbol was ultimately copied from.
    fn source(&self, mut id: SymbolId) -> SymbolId {
        while let Some(s) = self.sym(id).instance_of {
            id = s;
        }
        id
    }

    /// SANY's `sameOriginallyDefinedInModule`: the same thing imported twice.
    fn same_origin(&self, a: SymbolId, b: SymbolId) -> bool {
        class(self.sym(a).kind) == class(self.sym(b).kind)
            && match class(self.sym(a).kind) {
                Class::Declaration => self.sym(a).module == self.sym(b).module,
                _ => self.source(a) == self.source(b),
            }
    }

    /// Adds a symbol to the innermost scope unless its name is taken (SANY's `addSymbol`).
    fn add(&mut self, id: SymbolId, span: Span) {
        let name = self.sym(id).name.clone();
        let Some(old) = self.lookup(&name) else {
            self.scopes.last_mut().unwrap().insert(name, id);
            return;
        };
        if old == id {
            return;
        }
        let (new_kind, old_kind) = (self.sym(id).kind, self.sym(old).kind);
        let states_no_fact = |id| self.not_expressions.get(&id) == Some(&Code::StepAsFact);
        let same_shape = same_kind(new_kind, old_kind)
            && states_no_fact(id) == states_no_fact(old)
            && self.sym(id).params.len() == self.sym(old).params.len();
        if old_kind == SymbolKind::Builtin {
            self.report(Code::BuiltinRedefined, span, self.conflict(&name, old));
        } else if new_kind == SymbolKind::Param || !same_shape {
            self.report(Code::SymbolRedefined, span, self.conflict(&name, old));
        } else if !self.same_origin(id, old) || self.sym(id).declared == Some(self.at(span)) && self.sym(id).instance_of.is_none() {
            let message = format!("{}; this declaration is ignored", self.conflict(&name, old));
            self.report(Code::AmbiguousName, span, message);
        }
    }

    fn declare(&mut self, name: &Name, kind: SymbolKind, params: Vec<usize>) -> SymbolId {
        let id = self.new_symbol(ops::canonical(name), kind, params, Some(name.span));
        self.refer(name.span, id);
        self.add(id, name.span);
        id
    }

    fn declare_op(&mut self, d: &OpDecl, kind: SymbolKind) -> SymbolId {
        self.declare(&d.name, kind, vec![0; d.arity])
    }

    fn declare_params(&mut self, params: &[OpDecl]) -> Vec<usize> {
        params.iter().for_each(|p| {
            self.declare_op(p, SymbolKind::Param);
        });
        params.iter().map(|p| p.arity).collect()
    }

    // ---------- modules ----------
    fn module(&mut self, m: &'s Module) -> usize {
        deeper(|| self.module_body(m))
    }

    fn module_body(&mut self, m: &'s Module) -> usize {
        let index = self.modules.len();
        self.modules.push(ResolvedModule { scope: Scope::default(), parameter_free: true });
        let outer = std::mem::replace(&mut self.module, index);
        self.scopes.push(Scope::default());
        m.extends.iter().for_each(|e| self.extend(e));
        m.units.iter().for_each(|u| self.top_level_unit(u));
        self.finish_recursive();
        let scope = self.scopes.pop().unwrap();
        self.modules[index].parameter_free = !scope.order.iter().any(|(_, s)| is_module_parameter(self.sym(*s).kind));
        let at = self.at(m.name.span);
        self.out.module_symbols.insert(at, scope.order.iter().map(|(_, id)| *id).collect());
        self.modules[index].scope = scope;
        self.module = outer;
        index
    }

    fn find_module(&mut self, name: &Name) -> Option<usize> {
        if let Some(id) = self.lookup(&module_key(name)) {
            self.refer(name.span, id);
            // A nested module's symbol is created after the module, so it records its index.
            return Some(self.sym(id).module);
        }
        let found = self.external.get(&name.text).copied();
        if found.is_none() {
            self.report(Code::ModuleNotFound, name.span, format!("cannot find module `{name}`"));
        }
        found
    }

    /// Merges the public symbols of an extended module into this one (SANY's `mergeExtendContext`).
    fn extend(&mut self, name: &Name) {
        let Some(module) = self.find_module(name) else { return };
        for (key, id) in self.modules[module].scope.order.clone() {
            if self.sym(id).local {
                continue;
            }
            let top = self.scopes.last_mut().unwrap();
            let Some(&old) = top.by_name.get(&key) else {
                top.insert(key, id);
                continue;
            };
            if old == id {
                continue;
            }
            let message = format!("extending `{name}`: {}", self.conflict(&key, old));
            if class(self.sym(old).kind) != class(self.sym(id).kind) {
                self.report(Code::ExtendsConflict, name.span, message);
            } else if !self.same_origin(old, id) {
                self.report(Code::AmbiguousName, name.span, format!("{message}; that one is used"));
            }
        }
    }

    fn top_level_unit(&mut self, u: &'s Unit) {
        let declaration = match &u.kind {
            UnitKind::Variables(_) => Some("a VARIABLE declaration"),
            UnitKind::Constants(_) => Some("a CONSTANT declaration"),
            UnitKind::Module(_) => Some("a nested module"),
            UnitKind::Theorem { .. } => Some("a theorem"),
            UnitKind::Assume { .. } => Some("an assumption"),
            UnitKind::Use { .. } => Some("USE or HIDE"),
            _ => None,
        };
        if let (Some(what), false) = (declaration, self.pending.is_empty()) {
            let message = format!("{what} cannot appear between a RECURSIVE declaration and its definition");
            self.report(Code::IllegalInRecursiveSection, u.span, message);
        }
        match &u.kind {
            UnitKind::Constants(ds) => ds.iter().for_each(|d| {
                self.declare_op(d, SymbolKind::Constant);
            }),
            UnitKind::Variables(vs) => vs.iter().for_each(|v| {
                self.declare(v, SymbolKind::Variable, vec![]);
            }),
            UnitKind::Assume { name: Some(name), expr } => {
                let (_, labels) = self.labelled(|r| r.expr(expr));
                let id = self.declare(name, SymbolKind::Assumption, vec![]);
                self.define_statement(id, expr, None, labels);
            }
            UnitKind::Assume { name: None, expr } => self.expr(expr),
            UnitKind::Theorem { name, expr, proof, .. } => {
                let (assumed, goal) = if let Some(n) = name {
                    let ((scope, goal), labels) = self.labelled(|r| r.goal(expr, true, false));
                    let id = self.declare(n, SymbolKind::Theorem, vec![]);
                    self.define_statement(id, expr, goal, labels);
                    if goal.is_some() {
                        self.not_expressions.insert(id, Code::AssumeProveAsExpression);
                    }
                    (scope, goal)
                } else {
                    (self.assertion(expr), None)
                };
                self.scopes.push(assumed);
                proof.iter().for_each(|p| self.proof(p));
                self.scopes.pop();
                self.end_proof(goal);
            }
            UnitKind::Use { hide, clause } => self.clause(clause, *hide),
            UnitKind::Module(m) => {
                let index = self.module(m);
                let id = self.new_symbol(&module_key(&m.name), SymbolKind::Module, vec![], Some(m.name.span));
                self.out.symbols[id.0].module = index;
                self.refer(m.name.span, id);
                if let Some(old) = self.lookup(&module_key(&m.name)) {
                    let message = self.conflict(&format!("module {}", m.name), old);
                    self.report(Code::ModuleRedefined, m.name.span, message);
                } else if self.external.contains_key(&m.name.text) {
                    let message = format!("module `{}` has the same name as another module of this specification", m.name);
                    self.report(Code::ModuleRedefined, m.name.span, message);
                } else {
                    self.scopes.last_mut().unwrap().insert(module_key(&m.name), id);
                }
            }
            _ => self.definition(u, true),
        }
    }

    // ---------- definitions ----------
    /// A unit that may also occur in `LET` or `DEFINE`.
    fn definition(&mut self, u: &'s Unit, top_level: bool) {
        match &u.kind {
            UnitKind::OpDef { local, def } => {
                self.scopes.push(Scope::default());
                let params = self.declare_params(&def.params);
                let recursive = self.begin_definition(&def.name, &params);
                let (_, labels) = self.labelled(|r| r.expr(&def.body));
                self.scopes.pop();
                if let Some(id) = self.end_definition(&def.name, params, None, *local, recursive) {
                    self.define_operator(id, &def.body, labels);
                }
            }
            UnitKind::FnDef { local, name, bounds, body } => {
                self.scopes.push(Scope::default());
                let variables = self.bounds(bounds);
                let recursive = self.begin_definition(name, &[]);
                let scope = self.scopes.pop().unwrap();
                // Unlike an operator, a function is visible in its own body.
                let id = self.end_definition(name, vec![], None, *local, recursive);
                self.scopes.push(scope);
                let (_, labels) = self.labelled(|r| r.binding(&variables, body));
                self.scopes.pop();
                if let Some(id) = id {
                    self.define_function(id, bounds, body, labels);
                    let args = bounds.iter().flat_map(|b| &b.names).count();
                    self.out.symbols[id.0].fn_args = Some(args);
                }
            }
            UnitKind::Recursive(ds) => {
                for d in ds {
                    let id = self.declare_op(d, SymbolKind::Operator);
                    self.pending.push(Pending { symbol: id, let_depth: self.let_depth });
                }
            }
            UnitKind::NamedInstance { local, name, params, inst } => self.named_instance(u.span, *local, name, params, inst),
            UnitKind::Instance { local, inst } => self.unnamed_instance(u.span, *local, inst, top_level),
            _ => unreachable!("not a definition"),
        }
    }

    /// Checks that `name` may be defined here. If a `RECURSIVE` declaration is waiting for this
    /// definition, returns its symbol; the error case is `Err`.
    fn begin_definition(&mut self, name: &Name, params: &[usize]) -> Result<Option<SymbolId>, ()> {
        let key = ops::canonical(name).to_string();
        let Some(old) = self.lookup(&key) else { return Ok(None) };
        let Some(i) = self.pending.iter().position(|p| p.symbol == old) else {
            let builtin = self.sym(old).kind == SymbolKind::Builtin;
            let code = if builtin { Code::BuiltinRedefined } else { Code::SymbolRedefined };
            self.report(code, name.span, self.conflict(&key, old));
            return Err(());
        };
        if self.pending[i].let_depth != self.let_depth {
            let message = format!("`{key}` must be defined at the same LET level as its RECURSIVE declaration");
            self.report(Code::RecursiveWrongLevel, name.span, message);
            return Err(());
        }
        let declared = self.sym(old).params.len();
        // SANY only looks at the arity of the last parameter.
        if declared != params.len() || params.last().is_some_and(|a| *a != 0) {
            let message = format!("`{key}` was declared RECURSIVE with {declared} expression parameter(s)");
            self.report(Code::RecursiveArity, name.span, message);
        }
        self.out.symbols[old.0].params = params.to_vec();
        self.pending.remove(i);
        Ok(Some(old))
    }

    fn end_definition(
        &mut self, name: &Name, params: Vec<usize>, fn_args: Option<usize>, local: bool,
        begun: Result<Option<SymbolId>, ()>,
    ) -> Option<SymbolId> {
        let id = match begun {
            Err(()) => return None,
            Ok(Some(id)) => {
                let declared = self.at(name.span);
                self.out.symbols[id.0].declared = Some(declared);
                self.refer(name.span, id);
                id
            }
            Ok(None) => {
                let id = self.new_symbol(ops::canonical(name), SymbolKind::Operator, vec![], Some(name.span));
                self.refer(name.span, id);
                self.scopes.last_mut().unwrap().insert(ops::canonical(name).to_string(), id);
                id
            }
        };
        let symbol = &mut self.out.symbols[id.0];
        symbol.params = params;
        symbol.fn_args = fn_args;
        symbol.local = local;
        Some(id)
    }

    /// Reports `RECURSIVE` declarations of the current LET level that were never defined.
    fn finish_recursive(&mut self) {
        let depth = self.let_depth;
        let (undefined, rest) = std::mem::take(&mut self.pending).into_iter().partition(|p| p.let_depth == depth);
        self.pending = rest;
        let undefined: Vec<Pending> = undefined;
        for p in undefined {
            let s = self.sym(p.symbol);
            let (name, span) = (s.name.clone(), s.declared.unwrap().span);
            self.report(Code::RecursiveUndefined, span, format!("`{name}` is declared RECURSIVE but never defined"));
        }
    }

    // ---------- INSTANCE ----------
    /// Checks the `WITH` clause and records what replaces each parameter of the module.
    fn substitutions(&mut self, unit: Span, inst: &'s Instance) -> Option<usize> {
        let Some(module) = self.find_module(&inst.module) else {
            inst.subs.iter().for_each(|(_, e)| self.lenient_arg(e));
            return None;
        };
        let mut chosen: Map<SymbolId, Substitution> = Map::default();
        for (i, (target, value)) in inst.subs.iter().enumerate() {
            let found = self.modules[module].scope.by_name.get(ops::canonical(target)).copied();
            let Some(id) = found.filter(|id| is_module_parameter(self.sym(*id).kind)) else {
                let message = format!("`{target}` is not a constant or variable of module `{}`", inst.module);
                self.report(Code::IllegalSubstitutionTarget, target.span, message);
                self.lenient_arg(value);
                continue;
            };
            self.refer(target.span, id);
            if chosen.insert(id, Substitution::Explicit(i)).is_some() {
                self.report(Code::DuplicateSubstitution, target.span, format!("`{target}` is substituted more than once"));
            }
            match self.sym(id).params.len() {
                0 => self.expr(value),
                n => self.operator_value(value, n, Code::SubstitutionArity, Code::SubstitutionArity, target),
            }
        }
        let mut all = Vec::new();
        for (name, id) in self.modules[module].scope.order.clone() {
            if !is_module_parameter(self.sym(id).kind) {
                continue;
            }
            if let Some(s) = chosen.get(&id) {
                all.push((id, *s));
            } else if let Some(here) = self.lookup(&name) {
                let (want, got) = (self.sym(id).params.len(), self.sym(here).params.len());
                if want != got {
                    let message = format!("`{name}` has {got} parameter(s) here but {want} in module `{}`", inst.module);
                    self.report(Code::SubstitutionArity, inst.module.span, message);
                }
                all.push((id, Substitution::Implicit(here)));
            } else {
                let message = format!("no substitution for `{name}` of module `{}`", inst.module);
                self.report(Code::MissingSubstitution, inst.module.span, message);
            }
        }
        let at = self.at(unit);
        self.out.instances.insert(at, all);
        Some(module)
    }

    /// The definitions and theorems a module offers to `INSTANCE`.
    fn instantiable(&self, module: usize) -> Vec<SymbolId> {
        let public = |id: &SymbolId| !self.sym(*id).local && class(self.sym(*id).kind) != Class::Declaration
            && !matches!(self.sym(*id).kind, SymbolKind::Module | SymbolKind::Builtin);
        self.modules[module].scope.order.iter().map(|(_, id)| *id).filter(public).collect()
    }

    fn copy_symbol(&mut self, id: SymbolId, name: String, unit: Span, outer: &[usize], local: bool) -> SymbolId {
        let mut s = self.sym(id).clone();
        s.name = name;
        s.params.splice(0..0, outer.iter().copied());
        s.local = local;
        s.declared = Some(self.at(unit));
        s.instance_of = Some(id);
        self.out.symbols.push(s);
        SymbolId(self.out.symbols.len() - 1)
    }

    fn named_instance(&mut self, unit: Span, local: bool, name: &Name, params: &[OpDecl], inst: &'s Instance) {
        self.scopes.push(Scope::default());
        let params = self.declare_params(params);
        let module = self.substitutions(unit, inst);
        self.scopes.pop();
        for id in module.map(|m| self.instantiable(m)).unwrap_or_default() {
            let qualified = format!("{name}!{}", self.sym(id).name);
            let copy = self.copy_symbol(id, qualified, unit, &params, local);
            self.out.symbols[copy.0].module = self.module;
            self.add(copy, unit);
        }
        let id = self.declare(name, SymbolKind::Instance, params);
        self.out.symbols[id.0].local = local;
    }

    fn unnamed_instance(&mut self, unit: Span, local: bool, inst: &'s Instance, top_level: bool) {
        let Some(module) = self.substitutions(unit, inst) else { return };
        for id in self.instantiable(module) {
            if self.sym(id).kind == SymbolKind::Instance {
                continue; // its operators are imported, the instance name is not
            }
            // Definitions that do not depend on the module's parameters are shared, not copied.
            let shared = self.modules[module].parameter_free || self.modules[self.sym(id).module].parameter_free;
            if shared && !(local && top_level) {
                self.add(id, unit);
            } else {
                let copy = self.copy_symbol(id, self.sym(id).name.clone(), unit, &[], local);
                if !shared {
                    self.out.symbols[copy.0].module = self.module;
                }
                self.add(copy, unit);
            }
        }
    }

    // ---------- names ----------
    /// The name under which a symbol written `part` is stored.
    fn key(&self, part: &str) -> String {
        match self.proof_levels.last() {
            Some(level) if is_step_name(part) => part.replacen("<*>", &format!("<{level}>"), 1),
            _ => ops::canonical(part).to_string(),
        }
    }

    fn undefined(&mut self, name: &str, span: Span) {
        let hint = match name {
            "+" | "*" | "^" | "<" | ">" | "\\leq" | "\\geq" | ".." | "%" | "\\div" | "-" | "Nat" => " (EXTENDS Naturals?)",
            "-." | "Int" => " (EXTENDS Integers?)",
            "/" | "Real" => " (EXTENDS Reals?)",
            "\\o" | "Seq" | "Len" | "Append" | "Head" | "Tail" | "SubSeq" => " (EXTENDS Sequences?)",
            "Cardinality" | "IsFiniteSet" => " (EXTENDS FiniteSets?)",
            ":>" | "@@" | "Print" | "PrintT" | "Assert" => " (EXTENDS TLC?)",
            _ => "",
        };
        self.report(Code::UndefinedSymbol, span, format!("`{name}` is not defined{hint}"));
    }

    fn operator(&mut self, op: &str, span: Span) {
        let name = ops::canonical(op);
        match self.lookup(name) {
            Some(id) => self.refer(span, id),
            None => self.undefined(name, span),
        }
    }

    /// Resolves `A(x)!B!C(y)`: the longest chain of instance names, then an operator. Anything
    /// after a complete operator name selects a label or subexpression.
    fn reference(&mut self, segs: &[Part<'s>], span: Span, usage: Use) {
        let Some(found) = self.find_operator(segs, 0, None, span, usage) else { return };
        let (id, name) = (found.symbol, path(&segs[..=found.at]));
        self.refer(span, id);
        if found.at + 1 < segs.len() {
            if let Some(selection) = self.select(segs, found, span, usage) {
                let at = self.at(span);
                self.out.selected.insert(at, self.selected(&selection));
                self.selections.insert(at, selection);
            }
            return;
        }
        if let Use::Operator(want) = usage {
            let params = &self.sym(id).params;
            if params.len() != want {
                let message = format!("`{name}` has {} parameter(s), but an operator with {want} is required", params.len());
                self.report(Code::OperatorArgumentArity, span, message);
            } else if params.iter().any(|n| *n > 0) {
                let message = format!("`{name}` takes operators as arguments, so it cannot be an argument itself");
                self.report(Code::OperatorArgumentArity, span, message);
            }
        }
        if let Some(&code) = self.not_expressions.get(&self.source(id)) {
            if usage == Use::Expr {
                self.report(code, span, format!("`{name}` does not name an expression"));
            } else if code == Code::StepAsFact {
                self.report(code, span, format!("step `{name}` does not state a fact"));
            }
        }
    }

    /// Finds the operator whose name starts at `segs[from]`, in `scope` if that is given, and
    /// resolves its arguments. Returns `None` after reporting a problem.
    fn find_operator(
        &mut self, segs: &[Part<'s>], from: usize, scope: Option<&HashMap<String, SymbolId>>, span: Span, usage: Use,
    ) -> Option<Found<'s>> {
        let mut name = String::new();
        let mut instance_params = 0;
        let (mut args, mut all_args): (Vec<&'s Expr>, _) = (Vec::new(), Vec::new());
        for (i, (part, part_args)) in segs.iter().enumerate().skip(from) {
            let last = i + 1 == segs.len();
            args.extend(part_args.iter().copied().flatten());
            if i > from && is_selector(part) {
                continue;
            }
            if !name.is_empty() {
                name.push('!');
            }
            name.push_str(&self.key(part));
            let Some(id) = scope.map_or_else(|| self.lookup(&name), |s| s.get(&name).copied()) else { continue };
            let (kind, params) = (self.sym(id).kind, self.sym(id).params.clone());
            let selectable = matches!(kind, SymbolKind::Operator | SymbolKind::Instance | SymbolKind::Theorem | SymbolKind::Assumption)
                || kind == SymbolKind::Step && self.not_expressions.get(&id) != Some(&Code::StepAsFact);
            if !last && !selectable {
                self.report(Code::NoSubexpressions, span, format!("`{name}` has no subexpressions to select"));
                return None;
            }
            if matches!(usage, Use::Expr | Use::Fact) {
                let params = params.get(instance_params..).unwrap_or(&[]);
                if args.len() != params.len() {
                    let message = format!("`{name}` takes {} argument(s), but {} given", params.len(), args.len());
                    self.report(Code::WrongArgumentCount, span, message);
                    args.iter().for_each(|a| self.lenient_arg(a));
                    return None;
                }
                for (a, n) in args.iter().zip(params) {
                    self.arg(a, *n, &name);
                }
            }
            all_args.append(&mut args);
            if kind == SymbolKind::Instance {
                instance_params = params.len();
                if last && !matches!(usage, Use::Fact | Use::Definition) {
                    self.report(Code::IncompleteName, span, format!("`{name}` is an INSTANCE; expected `{name}!Operator`"));
                }
                if !last {
                    continue;
                }
            }
            return Some(Found { symbol: id, at: i, args: all_args });
        }
        args.into_iter().for_each(|a| self.lenient_arg(a));
        self.undefined(&name, span);
        None
    }

    /// An argument where nothing is known about the parameter.
    fn lenient_arg(&mut self, e: &'s Expr) {
        match &e.kind {
            ExprKind::Lambda { params, body } => self.lambda(params, body),
            ExprKind::Ident(s) => {
                if let Some(id) = self.lookup(ops::canonical(s)) {
                    self.refer(e.span, id);
                } else if !is_operator_symbol(s) {
                    self.undefined(s, e.span);
                }
            }
            _ => self.expr(e),
        }
    }

    fn arg(&mut self, e: &'s Expr, arity: usize, of: &str) {
        if arity == 0 {
            self.expr(e);
        } else {
            let of = Name { text: of.to_string(), span: e.span };
            self.operator_value(e, arity, Code::OperatorRequired, Code::LambdaArity, &of);
        }
    }

    /// A value that must be an operator with `arity` parameters: a name, a symbol or a `LAMBDA`.
    fn operator_value(&mut self, e: &'s Expr, arity: usize, not_operator: Code, wrong_lambda: Code, of: &Name) {
        match &e.kind {
            ExprKind::Lambda { params, body } => {
                if params.len() != arity {
                    let message = format!("`{of}` needs an operator with {arity} parameter(s), but this LAMBDA has {}", params.len());
                    self.report(wrong_lambda, e.span, message);
                }
                self.lambda(params, body);
            }
            ExprKind::Ident(s) => {
                let before = self.out.diagnostics.len();
                self.reference(&[(s, None)], e.span, Use::Operator(arity));
                self.recode(before, not_operator);
            }
            ExprKind::Qualified(segs) if segs.last().is_some_and(|s| s.args.is_none() || s.name.is_empty()) => {
                if segs.iter().any(|s| s.args.is_some()) {
                    let message = "an operator given as an argument is named without arguments".to_string();
                    return self.report(Code::InvalidSelector, e.span, message);
                }
                let before = self.out.diagnostics.len();
                self.reference(&segments(segs), e.span, Use::Operator(arity));
                self.recode(before, not_operator);
            }
            _ => {
                let message = format!("`{of}` needs an operator with {arity} parameter(s) here, not an expression");
                self.report(not_operator, e.span, message);
                self.expr(e);
            }
        }
    }

    /// Arity problems in a substitution have their own code.
    fn recode(&mut self, from: usize, context: Code) {
        if context == Code::SubstitutionArity {
            for d in &mut self.out.diagnostics[from..] {
                if d.code == Code::OperatorArgumentArity {
                    d.code = context;
                }
            }
        }
    }

    fn lambda(&mut self, params: &'s [Name], body: &'s Expr) {
        self.scoped(|r| {
            let variables: Vec<_> = params.iter().map(|p| r.declare(p, SymbolKind::Param, vec![])).collect();
            r.binding(&variables, body);
        });
    }

    // ---------- expressions ----------
    fn bound_name(&mut self, b: &BoundName) -> Vec<SymbolId> {
        let names = match b {
            BoundName::Id(n) => std::slice::from_ref(n),
            BoundName::Tuple(v) => v,
        };
        names.iter().map(|n| self.declare(n, SymbolKind::Param, vec![])).collect()
    }

    /// Declares bound variables in the innermost scope. No domain can mention any of them.
    fn bounds(&mut self, bounds: &'s [QBound]) -> Vec<SymbolId> {
        bounds.iter().flat_map(|b| &b.domain).for_each(|d| self.expr(d));
        bounds.iter().flat_map(|b| &b.names).flat_map(|n| self.bound_name(n)).collect()
    }

    fn exprs(&mut self, es: &'s [Expr]) {
        es.iter().for_each(|e| self.expr(e));
    }

    fn fields(&mut self, fields: &'s [(String, Expr)], span: Span) {
        for (i, (name, value)) in fields.iter().enumerate() {
            if fields[..i].iter().any(|(n, _)| n == name) {
                self.report(Code::DuplicateField, span, format!("field `{name}` appears more than once"));
            }
            self.expr(value);
        }
    }

    fn expr(&mut self, e: &'s Expr) {
        deeper(|| self.expr_kind(e))
    }

    fn expr_kind(&mut self, e: &'s Expr) {
        use ExprKind::*;
        match &e.kind {
            Number(_) | Str(_) => {}
            At => {
                if self.except_depth == 0 {
                    self.report(Code::AtOutsideExcept, e.span, "`@` has no meaning here".into());
                }
            }
            Ident(s) if is_operator_symbol(s) => {
                self.report(Code::OperatorAsExpression, e.span, format!("operator `{s}` used as an expression"));
            }
            Ident(s) => self.reference(&[(s, None)], e.span, Use::Expr),
            Apply { name, args } => self.reference(&[(name, Some(args))], e.span, Use::Expr),
            Qualified(segs) => self.reference(&segments(segs), e.span, Use::Expr),
            Prefix { op, arg } => {
                self.operator(if op == "-" { "-." } else { op }, e.span);
                self.expr(arg);
            }
            Postfix { op, arg } => {
                self.operator(op, e.span);
                self.expr(arg);
            }
            Infix { op, lhs, rhs } => {
                self.operator(op, e.span);
                self.expr(lhs);
                self.expr(rhs);
            }
            Paren(x) | Bracket(x) => self.expr(x),
            FnApply { f, args } => {
                self.expr(f);
                if let Some(s) = self.symbol_of(f) {
                    match s.fn_args {
                        Some(n) if args.len() > 1 && args.len() != n => {
                            let message = format!("function `{}` takes {n} argument(s), but {} given", s.name, args.len());
                            self.report(Code::FunctionArgumentCount, e.span, message);
                        }
                        _ => {}
                    }
                }
                self.exprs(args);
            }
            Field { base, .. } => self.expr(base),
            Tuple(v) | SetEnum(v) | Junction { items: v, .. } => self.exprs(v),
            SetFilter { name, domain, pred } => {
                self.expr(domain);
                self.scoped(|r| {
                    let variables = r.bound_name(name);
                    r.binding(&variables, pred);
                });
            }
            SetMap { expr: body, bounds } | FnCons { bounds, body } | Quant { bounds, body, .. } => self.scoped(|r| {
                let variables = r.bounds(bounds);
                r.binding(&variables, body);
            }),
            FnSet { dom, range } => {
                self.expr(dom);
                self.expr(range);
            }
            Record(v) | RecordSet(v) => self.fields(v, e.span),
            Except { base, updates } => {
                self.expr(base);
                for (path, value) in updates {
                    for p in path {
                        if let PathElem::Index(args) = p {
                            self.exprs(args);
                        }
                    }
                    self.except_depth += 1;
                    self.except_values += 1;
                    self.expr(value);
                    self.except_values -= 1;
                    self.except_depth -= 1;
                }
            }
            BoxAction { action, sub } | FairCond { action, sub, .. } => {
                self.expr(action);
                self.expr(sub);
            }
            AngleAction { actions, sub } => {
                self.exprs(actions);
                self.expr(sub);
            }
            Choose { name, domain, body } => {
                domain.iter().for_each(|d| self.expr(d));
                self.scoped(|r| {
                    let variables = r.bound_name(name);
                    r.binding(&variables, body);
                });
            }
            If { cond, then_branch, else_branch } => {
                self.expr(cond);
                self.expr(then_branch);
                self.expr(else_branch);
            }
            Case { arms } => {
                for a in arms {
                    a.guard.iter().for_each(|g| self.expr(g));
                    self.expr(&a.body);
                }
            }
            Let { defs, body } => self.scoped(|r| {
                r.let_depth += 1;
                defs.iter().for_each(|d| r.definition(d, false));
                r.finish_recursive();
                r.let_depth -= 1;
                r.expr(body);
                let at = r.at(e.span);
                r.lets.insert(at, r.scopes.last().unwrap().by_name.clone());
            }),
            AssumeProve { .. } => {
                self.assertion(e);
            }
            Label { label, body } => self.label(label, body),
            Lambda { params, body } => {
                self.report(Code::LambdaAsExpression, e.span, "LAMBDA used where an expression is required".into());
                self.lambda(params, body);
            }
        }
    }

    fn symbol_of(&self, e: &Expr) -> Option<&Symbol> {
        let at = self.at(e.span);
        self.out.refs.get(&at).map(|id| self.sym(*id)).filter(|_| {
            matches!(e.kind, ExprKind::Ident(_) | ExprKind::Apply { .. } | ExprKind::Qualified(_))
        })
    }

    // ---------- proofs ----------
    /// An expression or `ASSUME ... PROVE ...`. Returns the scope holding its `NEW` symbols,
    /// which are visible in the proof.
    fn assertion(&mut self, e: &'s Expr) -> Scope {
        let ExprKind::AssumeProve { assumes, goal } = &e.kind else {
            self.expr(e);
            return Scope::default();
        };
        self.scopes.push(Scope::default());
        self.assume_depths.push(false);
        for a in assumes {
            if self.assume_depths.len() == 1 {
                self.goal_after_new = self.assume_depths[0];
            }
            match a {
                Assume::Fact(x) => self.expr(x),
                Assume::New { kind, decl, domain } => {
                    domain.iter().for_each(|d| self.expr(d));
                    let kind = match kind.as_deref() {
                        Some("VARIABLE") => SymbolKind::NewVariable,
                        Some("STATE") => SymbolKind::NewState,
                        Some("ACTION") => SymbolKind::NewAction,
                        Some("TEMPORAL") => SymbolKind::NewTemporal,
                        _ => SymbolKind::NewConstant,
                    };
                    self.declare_op(decl, kind);
                    *self.assume_depths.last_mut().unwrap() = true;
                }
            }
        }
        if self.assume_depths.len() == 1 {
            self.goal_after_new = self.assume_depths[0];
        }
        self.expr(goal);
        self.assume_depths.pop();
        self.scopes.pop().unwrap()
    }

    fn clause(&mut self, c: &'s ByClause, hide: bool) {
        for m in c.fact_modules.iter().chain(&c.def_modules) {
            if let Some(id) = self.lookup(&module_key(m)) {
                self.refer(m.span, id);
            } else if !self.external.contains_key(&m.text) && self.spec.files[self.file].module.name != *m {
                self.report(Code::ModuleNotImported, m.span, format!("cannot find module `{m}`"));
            }
        }
        for f in &c.facts {
            match &f.kind {
                ExprKind::Ident(s) if !is_operator_symbol(s) => {
                    self.reference(&[(s, None)], f.span, Use::Fact)
                }
                ExprKind::Qualified(segs) if segs.last().is_some_and(|s| s.args.is_none() || s.name.is_empty()) => self.reference(&segments(segs), f.span, Use::Fact),
                _ => self.expr(f),
            }
            let kind = self.symbol_of(f).map(|s| class(s.kind));
            if hide && applies_operator(f) && kind != Some(Class::Theorem) {
                let message = "HIDE accepts only the names of theorems, assumptions and steps as facts".to_string();
                self.report(Code::IllegalHideFact, f.span, message);
            }
        }
        for d in &c.defs {
            let (prefix, last) = d.rsplit_once('!').filter(|(p, l)| !p.is_empty() && !l.is_empty()).unwrap_or(("", d));
            let name = if prefix.is_empty() { self.key(d) } else { format!("{prefix}!{}", ops::canonical(last)) };
            match self.lookup(&name).map(|id| (id, self.sym(id).kind)) {
                Some((id, SymbolKind::Operator | SymbolKind::Instance | SymbolKind::Builtin | SymbolKind::Theorem | SymbolKind::Assumption)) => {
                    self.refer(d.span, id)
                }
                Some((id, _)) if self.define_steps.contains(&id) => self.refer(d.span, id),
                Some(_) => self.report(Code::UndefinedSymbol, d.span, format!("`{name}` is not a definition")),
                // `Op!1!g` names a definition in a LET.
                None => {
                    let segs: Vec<Part> = d.text.split('!').map(|part| (part, None)).collect();
                    self.reference(&segs, d.span, Use::Definition);
                }
            }
        }
    }

    fn proof(&mut self, p: &'s Proof) {
        let steps = match p {
            Proof::Obvious | Proof::Omitted => return,
            Proof::By(c) => return self.clause(c, false),
            Proof::Steps(steps) => steps,
        };
        let depth = self.scopes.len();
        self.scopes.push(Scope::default());
        let parent = self.proof_levels.last().copied().unwrap_or(-1);
        let level = steps.first().and_then(|s| s.level.parse().ok()).unwrap_or(parent + 1);
        self.proof_levels.push(level);
        // `@` in a step stands for the right-hand side of the previous step's equation.
        let mut chain = false;
        for s in steps {
            chain = deeper(|| self.step(s, level, chain));
        }
        self.proof_levels.pop();
        self.scopes.truncate(depth);
    }

    /// Returns whether the next step may start with `@`.
    fn step(&mut self, s: &'s Step, level: i64, chain: bool) -> bool {
        let name = s.label.as_ref().map(|l| format!("<{level}>{l}"));
        if name.is_some() && s.level.parse::<i64>().is_err() {
            self.report(Code::NamedImplicitStep, s.span, "`<*>` and `<+>` steps cannot be named".into());
        }
        let mut assumed = Scope::default();
        let mut picked = None;
        let mut chains = false;
        let mut goal = None;
        if name.is_some() {
            self.label_scopes.push(LabelScope::default());
        }
        match &s.kind {
            StepKind::Qed => {}
            StepKind::Suffices(e) => (assumed, goal) = self.goal(e, name.is_some(), true),
            StepKind::Assert(e) => {
                let starts_with_at = matches!(&e.kind, ExprKind::Infix { lhs, .. } if lhs.kind == ExprKind::At);
                chains = matches!(e.kind, ExprKind::Infix { .. });
                let given = (chain && starts_with_at) as usize;
                self.except_depth += given;
                (assumed, goal) = self.goal(e, name.is_some(), false);
                self.except_depth -= given;
            }
            StepKind::Case(e) | StepKind::Have(e) => self.expr(e),
            StepKind::Pick { bounds, body } => {
                self.scopes.push(Scope::default());
                let variables = self.bounds(bounds);
                self.binding(&variables, body);
                picked = self.scopes.pop();
            }
            StepKind::Take(bounds) => {
                self.bounds(bounds);
            }
            StepKind::Witness(es) => self.exprs(es),
            StepKind::Use(c) => self.clause(c, false),
            StepKind::Hide(c) => self.clause(c, true),
            StepKind::Define(us) => us.iter().for_each(|u| self.definition(u, false)),
        }
        if let Some(n) = name {
            let labels = self.label_scopes.pop().unwrap().into_labels();
            let id = self.new_symbol(&n, SymbolKind::Step, vec![], Some(s.span));
            self.define_step(id, &s.kind, goal, labels);
            if matches!(s.kind, StepKind::Define(_)) {
                self.define_steps.insert(id);
            }
            match &s.kind {
                StepKind::Assert(e) | StepKind::Suffices(e) if matches!(e.kind, ExprKind::AssumeProve { .. }) => {
                    self.not_expressions.insert(id, Code::AssumeProveAsExpression);
                }
                StepKind::Assert(_) => {}
                StepKind::Define(_) | StepKind::Use(_) | StepKind::Hide(_) => {
                    self.not_expressions.insert(id, Code::StepAsFact);
                }
                _ => {
                    self.not_expressions.insert(id, Code::StepAsExpression);
                }
            }
            self.refer(s.span, id);
            self.add(id, s.span);
        }
        let suffices = matches!(s.kind, StepKind::Suffices(_));
        if let Some(p) = &s.proof {
            // The assumptions of an ordinary step are available in its proof; those of SUFFICES
            // are available after it.
            let scope = if suffices { Scope::default() } else { assumed.clone() };
            self.scopes.push(scope);
            self.proof(p);
            self.scopes.pop();
        }
        self.end_proof(goal);
        if suffices {
            self.scopes.push(assumed);
        }
        if let Some(scope) = picked {
            scope.order.into_iter().for_each(|(_, id)| self.add(id, s.span));
        }
        chains
    }
}

fn segments(segs: &[Segment]) -> Vec<Part<'_>> {
    segs.iter().map(|s| (s.name.text.as_str(), s.args.as_deref())).collect()
}

/// `1`, `<<`, `>>`, `:`, `@` or an argument list on its own: selects part of an expression.
fn is_selector(part: &str) -> bool {
    matches!(part, "<<" | ">>" | ":" | "@") || part.chars().all(|c| c.is_ascii_digit())
}

/// `<1>2` and `<*>2`; the lexer never puts `<` at the start of another identifier.
fn is_step_name(s: &str) -> bool {
    s.starts_with('<') && s.ends_with(|c: char| c.is_alphanumeric() || c == '_')
}

/// Parentheses have no node of their own in SANY.
pub(crate) fn strip_parens(mut e: &Expr) -> &Expr {
    while let ExprKind::Paren(x) = &e.kind {
        e = x;
    }
    e
}

/// Whether SANY represents the expression as an operator application, which is everything but
/// literals and `LET`. Undefined names are reported anyway.
pub(crate) fn applies_operator(e: &Expr) -> bool {
    use ExprKind::*;
    !matches!(strip_parens(e).kind, Number(_) | Str(_) | At | Let { .. } | Label { .. })
}

fn is_module_parameter(k: SymbolKind) -> bool {
    matches!(k, SymbolKind::Constant | SymbolKind::Variable)
}

/// The SANY node class of a symbol. Two imports with the same name are only an error if their
/// classes differ.
#[derive(PartialEq)]
enum Class {
    Definition,
    Declaration,
    Param,
    Theorem,
    Module,
}

fn class(k: SymbolKind) -> Class {
    use SymbolKind::*;
    match k {
        Builtin | Operator | Instance => Class::Definition,
        Constant | Variable | NewConstant | NewVariable | NewState | NewAction | NewTemporal => Class::Declaration,
        Param => Class::Param,
        Theorem | Assumption | Step => Class::Theorem,
        Module => Class::Module,
    }
}

fn same_kind(a: SymbolKind, b: SymbolKind) -> bool {
    a == b || class(a) == Class::Theorem && class(b) == Class::Theorem
}
