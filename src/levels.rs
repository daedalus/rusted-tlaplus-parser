//! Level checking: every expression is a constant, a state function, an action or a temporal
//! formula, and operators limit which of these their arguments may be.
//!
//! This follows SANY (`levelCheck` in `tla2sany/semantic/*Node.java`). The level of `F(x) == x'`
//! depends on what `x` is, so for each expression we compute its level when all parameters are
//! constant, plus the constraints it puts on the parameters ([`Info`]). A definition turns the
//! constraints on its own parameters into limits on its arguments ([`Def`]).
//!
//! `docs/SANY_NOTES.md` lists the differences from SANY.
use crate::ast::*;
use crate::deep::deeper;
use crate::diag::{Code, Diagnostic};
use crate::hash::{Map, Set};
use crate::loader::Spec;
use crate::resolve::{
    applies_operator, strip_parens, Location, Resolution, Selected, SelectedParam, Substitution, SymbolId, SymbolKind, Target,
};
use std::fmt::{self, Display, Formatter};
use std::sync::Arc;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub enum Level {
    /// The same in all states.
    #[default]
    Constant,
    /// Depends on one state: contains unprimed variables or `ENABLED`.
    State,
    /// Depends on two states: contains primes or `UNCHANGED`.
    Action,
    /// Depends on a whole behavior.
    Temporal,
}

use Level::{Action, Constant, State, Temporal};

impl Display for Level {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.write_str(match self {
            Constant => "a constant",
            State => "a state function",
            Action => "an action",
            Temporal => "a temporal formula",
        })
    }
}

#[derive(Debug, Clone, Default)]
pub struct Levels {
    exprs: Map<Location, Level>,
    symbols: Map<SymbolId, Level>,
    pub diagnostics: Vec<Diagnostic>,
}

impl Levels {
    /// The level of the expression with this span, taking operator parameters and bound
    /// variables to be constants.
    pub fn expr(&self, file: usize, span: Span) -> Option<Level> {
        self.exprs.get(&Location { file, span }).copied()
    }

    /// The level of a definition or theorem when its arguments are constants.
    pub fn symbol(&self, id: SymbolId) -> Option<Level> {
        self.symbols.get(&id).copied()
    }

    pub fn has_errors(&self) -> bool {
        self.diagnostics.iter().any(Diagnostic::is_error)
    }
}

/// Checks the levels in a specification whose names were resolved without errors.
pub fn check_levels(spec: &Spec, names: &Resolution) -> Levels {
    let mut copies: Map<Location, Vec<SymbolId>> = Map::default();
    for id in names.symbol_ids() {
        let s = names.symbol(id);
        if let (Some(_), Some(unit)) = (s.instance_of, s.declared) {
            copies.entry(unit).or_default().push(id);
        }
    }
    let selected = names.selections().flat_map(|s| match &s.target {
        Target::Expr(at) | Target::Lambda { body: at, .. } => std::slice::from_ref(at),
        Target::Items(items) => items,
        _ => &[],
    });
    let mut c = Checker {
        spec,
        names,
        file: 0,
        out: Levels::default(),
        seen: Set::default(),
        defs: Map::default(),
        recursive: Set::default(),
        copies,
        modules: Map::default(),
        selected: selected.map(|at| (*at, None)).collect(),
        instances: Map::default(),
        at: Vec::new(),
        functions: Vec::new(),
        steps: Map::default(),
    };
    for (i, f) in spec.files.iter().enumerate() {
        c.file = i;
        c.module(&f.module);
    }
    c.out.symbols = c.defs.iter().map(|(id, d)| (*id, d.info.level)).collect();
    c.out
}

/// Position `.1` (from 0) of the operator parameter `.0`.
type Position = (SymbolId, usize);

/// What is known about an expression in terms of the parameters (constants, variables, operator
/// parameters, bound variables) that occur in it. Field names follow SANY's `LevelNode`.
#[derive(Debug, Clone, PartialEq)]
struct Info {
    /// No errors were found inside. Errors that may be a consequence of others are not reported.
    ok: bool,
    level: Level,
    /// Parameters whose level contributes to the level of the expression.
    level_params: Set<SymbolId>,
    /// The highest level that may be substituted for a parameter.
    limits: Map<SymbolId, Level>,
    /// An operator substituted for the parameter must accept an argument of this level here.
    arg_limits: Map<Position, Level>,
    /// The parameter `.1` occurs in an argument at this position of another parameter.
    arg_params: Set<(Position, SymbolId)>,
    all_params: Set<SymbolId>,
    /// Parameters that occur where equals cannot be replaced by equals, e.g. `x` in `x'`.
    non_leibniz: Set<SymbolId>,
}

impl Default for Info {
    fn default() -> Self {
        Info {
            ok: true,
            level: Constant,
            level_params: Set::default(),
            limits: Map::default(),
            arg_limits: Map::default(),
            arg_params: Set::default(),
            all_params: Set::default(),
            non_leibniz: Set::default(),
        }
    }
}

impl Info {
    fn limit(&mut self, param: SymbolId, level: Level) {
        self.limits.entry(param).and_modify(|l| *l = level.min(*l)).or_insert(level);
    }

    fn arg_limit(&mut self, at: Position, level: Level) {
        self.arg_limits.entry(at).and_modify(|l| *l = level.max(*l)).or_insert(level);
    }

    /// Adds the constraints of `other` but not its level or parameters.
    fn constrain(&mut self, other: &Info) {
        other.limits.iter().for_each(|(p, l)| self.limit(*p, *l));
        other.arg_limits.iter().for_each(|(p, l)| self.arg_limit(*p, *l));
        self.arg_params.extend(&other.arg_params);
    }

    fn merge(&mut self, other: &Info) {
        self.ok &= other.ok;
        self.level = self.level.max(other.level);
        self.level_params.extend(&other.level_params);
        self.all_params.extend(&other.all_params);
        self.non_leibniz.extend(&other.non_leibniz);
        self.constrain(other);
    }

    fn remove_params(&mut self, params: &[SymbolId]) {
        for p in params {
            self.level_params.remove(p);
            self.all_params.remove(p);
            self.non_leibniz.remove(p);
            self.limits.remove(p);
        }
    }
}

/// An operator definition, built-in operator, theorem or `LAMBDA`.
#[derive(Debug, Clone, PartialEq)]
struct Def {
    params: Vec<(SymbolId, usize)>,
    /// The body, including constraints on the parameters.
    body: Info,
    /// The body with the parameters taken out.
    info: Info,
    max: Vec<Level>,
    /// Whether the level of an argument contributes to the level of the result.
    weight: Vec<bool>,
    leibniz: Vec<bool>,
    /// Any number of arguments, all treated as the first one.
    variadic: bool,
}

impl Def {
    fn new(params: Vec<(SymbolId, usize)>, body: Info) -> Def {
        let mut info = body.clone();
        let ids: Vec<SymbolId> = params.iter().map(|p| p.0).collect();
        info.remove_params(&ids);
        info.arg_limits.retain(|(p, _), _| !ids.contains(p));
        info.arg_params.retain(|((op, _), p)| !(ids.contains(op) && ids.contains(p)));
        Def {
            max: ids.iter().map(|p| body.limits.get(p).copied().unwrap_or(Temporal)).collect(),
            weight: ids.iter().map(|p| body.level_params.contains(p)).collect(),
            leibniz: ids.iter().map(|p| !body.non_leibniz.contains(p)).collect(),
            variadic: false,
            params,
            body,
            info,
        }
    }

    /// `args` are the highest level of each argument and whether it contributes to the result.
    fn builtin(level: Level, args: &[(Level, bool)], variadic: bool) -> Def {
        Def {
            params: vec![],
            body: Info::default(),
            info: Info { level, ..Info::default() },
            max: args.iter().map(|a| a.0).collect(),
            weight: args.iter().map(|a| a.1).collect(),
            leibniz: args.iter().map(|a| a.1).collect(),
            variadic,
        }
    }

    /// What is assumed about a `RECURSIVE` operator before looking at its definition.
    fn undefined(params: usize) -> Def {
        Def::builtin(Constant, &vec![(Action, true); params], false)
    }

    /// Combines with an earlier, less informed result for the same recursive definition.
    fn refine(mut self, old: &Def) -> Def {
        self.body.merge(&old.body);
        self.info.merge(&old.info);
        self.max.iter_mut().zip(&old.max).for_each(|(a, b)| *a = (*a).min(*b));
        self.weight.iter_mut().zip(&old.weight).for_each(|(a, b)| *a |= b);
        self.leibniz.iter_mut().zip(&old.leibniz).for_each(|(a, b)| *a &= b);
        self
    }

    fn index(&self, i: usize) -> usize {
        if self.variadic { 0 } else { i }
    }

    fn max(&self, i: usize) -> Level {
        self.max.get(self.index(i)).copied().unwrap_or(Temporal)
    }

    /// Level that an operator passed as argument `i` must accept as its argument `k`.
    fn required(&self, i: usize, k: usize) -> Level {
        self.params.get(i).and_then(|p| self.body.arg_limits.get(&(p.0, k))).copied().unwrap_or(Constant)
    }

    /// Whether argument `j` ends up as argument `k` of the operator passed as argument `i`.
    fn passes(&self, i: usize, j: usize, k: usize) -> bool {
        match (self.params.get(i), self.params.get(j)) {
            (Some(op), Some(p)) => self.body.arg_params.contains(&((op.0, k), p.0)),
            _ => false,
        }
    }
}

/// An operator used as an argument or applied.
#[derive(Clone)]
enum Operator {
    Def(Arc<Def>),
    Param { id: SymbolId, arity: usize, level: Level },
}

struct Arg {
    info: Info,
    /// Set if the argument is an operator, not an expression.
    operator: Option<Operator>,
    span: Span,
}

type Substitutions = Map<SymbolId, Arg>;

struct ModuleInfo {
    constraints: Info,
    constant: bool,
    /// The highest level of a theorem, including those of extended modules.
    theorems: Level,
}

struct Checker<'s> {
    spec: &'s Spec,
    names: &'s Resolution,
    file: usize,
    out: Levels,
    /// Diagnostics already reported; recursive definitions are checked repeatedly.
    seen: Set<(Location, Code)>,
    defs: Map<SymbolId, Arc<Def>>,
    recursive: Set<SymbolId>,
    /// The symbols made by each `INSTANCE` unit.
    copies: Map<Location, Vec<SymbolId>>,
    /// By the place of the module's name.
    modules: Map<Location, Arc<ModuleInfo>>,
    /// The expressions that selectors pick, once they are checked.
    selected: Map<Location, Option<Info>>,
    /// The substitutions of each `INSTANCE` unit, and whether its module is constant.
    instances: Map<Location, Arc<(Substitutions, bool)>>,
    /// What `@` stands for, innermost last.
    at: Vec<Info>,
    /// Functions whose own definition is being checked, where they act as bound variables.
    functions: Vec<SymbolId>,
    /// Level of what each proof step states.
    steps: Map<Location, Level>,
}

const ANY: (Level, bool) = (Temporal, true);
const ACT: (Level, bool) = (Action, true);

fn builtin(name: &str) -> Def {
    let two = |a| Def::builtin(Constant, &[a, a], false);
    let one = |a| Def::builtin(Constant, &[a], false);
    match name {
        "'" => Def::builtin(Action, &[(State, false)], false),
        "UNCHANGED" => Def::builtin(Action, &[(State, false)], false),
        "ENABLED" => Def::builtin(State, &[(Action, false)], false),
        "\\cdot" => Def::builtin(Action, &[(Action, false); 2], false),
        "[]" | "<>" => Def::builtin(Temporal, &[(Temporal, false)], false),
        "~>" | "-+->" => Def::builtin(Temporal, &[(Temporal, false); 2], false),
        "\\lnot" => one(ANY),
        "\\land" | "\\lor" | "\\equiv" | "=>" => two(ANY),
        "SUBSET" | "UNION" | "DOMAIN" => one(ACT),
        "TRUE" | "FALSE" | "BOOLEAN" | "STRING" => Def::builtin(Constant, &[], false),
        _ => two(ACT),
    }
}

impl<'s> Checker<'s> {
    fn report(&mut self, code: Code, span: Span, message: String) {
        if self.seen.insert((self.at_span(span), code)) {
            let path = self.spec.files[self.file].path.clone();
            self.out.diagnostics.push(Diagnostic { code, message, path, span: Some(span) });
        }
    }

    fn at_span(&self, span: Span) -> Location {
        Location { file: self.file, span }
    }

    fn id(&self, span: Span) -> Option<SymbolId> {
        self.names.symbol_at(self.file, span)
    }

    fn name(&self, id: SymbolId) -> &'s str {
        &self.names.symbol(id).name
    }

    fn param_ids(&self, params: &[OpDecl]) -> Vec<(SymbolId, usize)> {
        params.iter().filter_map(|p| Some((self.id(p.name.span)?, p.arity))).collect()
    }

    fn bound_ids<'a>(&self, names: impl IntoIterator<Item = &'a BoundName>) -> Vec<SymbolId> {
        let mut ids = Vec::new();
        for n in names {
            match n {
                BoundName::Id(n) => ids.extend(self.id(n.span)),
                BoundName::Tuple(ns) => ids.extend(ns.iter().filter_map(|n| self.id(n.span))),
            }
        }
        ids
    }

    fn operator(&mut self, id: SymbolId) -> Operator {
        let s = self.names.symbol(id);
        let level = match s.kind {
            _ if self.functions.contains(&id) => Constant,
            SymbolKind::Constant | SymbolKind::NewConstant | SymbolKind::Param => Constant,
            SymbolKind::Variable | SymbolKind::NewVariable | SymbolKind::NewState => State,
            SymbolKind::NewAction => Action,
            SymbolKind::NewTemporal => Temporal,
            _ => {
                let new = || Arc::new(if s.kind == SymbolKind::Builtin { builtin(&s.name) } else { Def::new(vec![], Info::default()) });
                return Operator::Def(self.defs.entry(id).or_insert_with(new).clone());
            }
        };
        Operator::Param { id, arity: s.params.len(), level }
    }

    // ---------- applying operators ----------
    /// The level information of `op(args)`. `ranges` are the domains of the bound variables
    /// `bound`, if the operator is a quantifier or similar.
    fn apply(&mut self, span: Span, name: &str, op: &Operator, args: &[Arg], ranges: &[Arg], bound: &[SymbolId]) -> Info {
        let def = match op {
            Operator::Def(def) => def,
            Operator::Param { id, level, .. } => return apply_param(*id, *level, args),
        };
        let mut out = Info { ok: def.info.ok, level: def.info.level, ..Info::default() };
        for a in args.iter().chain(ranges) {
            out.ok &= a.info.ok;
        }
        self.check_arguments(span, name, def, args, &mut out);
        for r in ranges {
            if r.info.level > Action {
                if r.info.ok {
                    self.report(Code::TemporalBound, r.span, "a bound cannot be a temporal formula".into());
                }
                out.ok = false;
            }
        }

        out.level_params.extend(&def.info.level_params);
        out.all_params.extend(&def.info.all_params);
        out.non_leibniz.extend(&def.info.non_leibniz);
        for (i, a) in args.iter().enumerate() {
            if def.weight.get(def.index(i)) == Some(&true) {
                out.level = out.level.max(a.info.level);
                out.level_params.extend(&a.info.level_params);
            }
            out.all_params.extend(&a.info.all_params);
            out.non_leibniz.extend(&a.info.non_leibniz);
            if def.leibniz.get(def.index(i)) == Some(&false) {
                out.non_leibniz.extend(&a.info.all_params);
            }
            out.constrain(&a.info);
        }
        for r in ranges {
            out.level = out.level.max(r.info.level);
            out.level_params.extend(&r.info.level_params);
            out.all_params.extend(&r.info.all_params);
            out.non_leibniz.extend(&r.info.non_leibniz);
            out.constrain(&r.info);
        }
        def.info.limits.iter().for_each(|(p, l)| out.limit(*p, *l));
        def.info.arg_limits.iter().for_each(|(p, l)| out.arg_limit(*p, *l));
        for (i, a) in args.iter().enumerate() {
            a.info.level_params.iter().for_each(|p| out.limit(*p, def.max(i)));
            match &a.operator {
                Some(Operator::Def(f)) => {
                    for (b, k) in passed(def, i, args, f.max.len()) {
                        b.info.level_params.iter().for_each(|p| out.limit(*p, f.max(k)));
                        if !f.leibniz[k] {
                            out.non_leibniz.extend(&b.info.all_params);
                        }
                    }
                }
                Some(Operator::Param { id, arity, .. }) => {
                    for k in 0..*arity {
                        out.arg_limit((*id, k), def.required(i, k));
                    }
                    for (b, k) in passed(def, i, args, *arity) {
                        out.arg_limit((*id, k), b.info.level);
                        out.arg_params.extend(b.info.level_params.iter().map(|p| ((*id, k), *p)));
                    }
                }
                None => {}
            }
        }
        // Parameters of the enclosing scope that the definition itself mentions.
        let arg = |p: SymbolId| def.params.iter().position(|q| q.0 == p).and_then(|i| args.get(i));
        for &((f, k), p) in &def.info.arg_params {
            match arg(f).map(|a| &a.operator) {
                Some(Some(Operator::Def(g))) => out.limit(p, g.max(k)),
                Some(Some(Operator::Param { id, .. })) => {
                    out.arg_params.insert(((*id, k), p));
                }
                Some(None) => {}
                None => match arg(p) {
                    Some(a) => {
                        out.arg_limit((f, k), a.info.level);
                        out.arg_params.extend(a.info.level_params.iter().map(|q| ((f, k), *q)));
                    }
                    None => {
                        out.arg_params.insert(((f, k), p));
                    }
                },
            }
        }
        // Bound variables are constants, so constraints on them always hold. This comes last because the steps
        // above add constraints; any left over would reach all users of the definition.
        out.remove_params(bound);
        out.arg_params.retain(|(_, p)| !bound.contains(p));
        out
    }

    fn check_arguments(&mut self, span: Span, name: &str, def: &Def, args: &[Arg], out: &mut Info) {
        for (i, a) in args.iter().enumerate() {
            if a.info.level > def.max(i) {
                if def.info.ok && a.info.ok {
                    let message = format!("argument {} of `{name}` has the level of {}, but at most {} is allowed", i + 1, a.info.level, def.max(i));
                    self.report(Code::ArgumentLevel, a.span, message);
                }
                out.ok = false;
            }
            let Some(Operator::Def(f)) = &a.operator else { continue };
            for k in 0..f.max.len() {
                if f.max(k) < def.required(i, k) {
                    if def.info.ok && a.info.ok {
                        let message = format!("`{name}` applies this operator to {}, but its argument {} can be at most {}", def.required(i, k), k + 1, f.max(k));
                        self.report(Code::OperatorParameterLevel, a.span, message);
                    }
                    out.ok = false;
                }
            }
            for (b, k) in passed(def, i, args, f.max.len()) {
                if b.info.level > f.max(k) {
                    if a.info.ok && b.info.ok {
                        let message = format!("`{name}` applies an operator to this argument, which is {}, but the operator accepts at most {}", b.info.level, f.max(k));
                        self.report(Code::OperatorCoparameterLevel, if b.span == a.span { span } else { b.span }, message);
                    }
                    out.ok = false;
                }
            }
        }
    }

    fn construct(&mut self, span: Span, name: &str, max: Level, args: &[Arg]) -> Info {
        let op = Operator::Def(Arc::new(Def::builtin(Constant, &[(max, true)], true)));
        self.apply(span, name, &op, args, &[], &[])
    }

    /// Restrictions on the temporal operators beyond the levels of their arguments.
    fn check_temporal(&mut self, name: &str, args: &[&Expr], infos: &[Arg], out: &mut Info) {
        let level = |i: usize| infos[i].info.level;
        let problem = match name {
            "[]" | "<>" if level(0) == Action && applies_operator(args[0]) => {
                let inner = strip_parens(args[0]);
                match (name, &inner.kind) {
                    ("[]", ExprKind::BoxAction { .. }) | ("<>", ExprKind::AngleAction { .. }) => None,
                    ("[]", _) => Some((Code::AlwaysAction, "`[]` can only be applied to an action of the form [A]_v")),
                    _ => Some((Code::EventuallyAction, "`<>` can only be applied to an action of the form <<A>>_v")),
                }
            }
            "~>" | "-+->" if level(0) == Action || level(1) == Action => {
                Some((Code::LeadsToAction, "an action cannot be used here, only a temporal formula or state predicate"))
            }
            _ => None,
        };
        if let Some((code, message)) = problem {
            let i = (0..infos.len()).find(|i| level(*i) == Action).unwrap_or(0);
            self.report(code, infos[i].span, message.into());
            out.ok = false;
        }
        if matches!(name, "\\land" | "\\lor" | "=>" | "\\equiv") {
            self.check_mixed(infos, out);
        }
    }

    fn check_mixed(&mut self, args: &[Arg], out: &mut Info) {
        let find = |l: Level| args.iter().find(|a| a.info.level == l);
        if let (Some(action), Some(_)) = (find(Action), find(Temporal)) {
            let message = "this action is combined with a temporal formula".to_string();
            self.report(Code::MixedActionTemporal, action.span, message);
            out.ok = false;
        }
    }

    // ---------- expressions ----------
    fn arg(&mut self, e: &Expr) -> Arg {
        Arg { info: self.expr(e), operator: None, span: e.span }
    }

    fn args<'a>(&mut self, es: impl IntoIterator<Item = &'a Expr>) -> Vec<Arg> {
        es.into_iter().map(|e| self.arg(e)).collect()
    }

    /// An argument for a parameter of the given arity.
    fn operator_arg(&mut self, e: &Expr, arity: usize) -> Arg {
        if arity == 0 {
            return self.arg(e);
        }
        if let ExprKind::Lambda { params, body } = &e.kind {
            let params = params.iter().filter_map(|p| Some((self.id(p.span)?, 0))).collect();
            let def = Arc::new(Def::new(params, self.expr(body)));
            return operator_value(Operator::Def(def), e.span);
        }
        match self.operator_at(self.at_span(e.span)) {
            Some(op) => operator_value(op, e.span),
            None => Arg { info: Info::default(), operator: None, span: e.span },
        }
    }

    /// The operator named at this place.
    fn operator_at(&mut self, at: Location) -> Option<Operator> {
        let names = self.names;
        if let Some(s) = names.selection(at) {
            return Some(Operator::Def(Arc::new(deeper(|| self.selection(s)))));
        }
        names.symbol_at(at.file, at.span).map(|id| self.operator(id))
    }

    /// What a selector picks, as an operator whose parameters are those of the definitions and the
    /// bound variables around it.
    fn selection(&mut self, s: &Selected) -> Def {
        let mut params = Vec::new();
        for p in &s.params {
            match p {
                SelectedParam::Variable(id) => params.push((*id, 0)),
                SelectedParam::Undefined => {}
                SelectedParam::Of(id) => params.extend(self.defs.get(id).iter().flat_map(|d| &d.params)),
            }
        }
        let known = |c: &Self, at: &Location| {
            let mut info = c.selected.get(at).cloned().flatten().unwrap_or_default();
            if s.by_label {
                info.non_leibniz.clear();
            }
            info
        };
        let mut picked = match &s.target {
            Target::Expr(at) => Operator::Def(Arc::new(Def::new(vec![], known(self, at)))),
            Target::Items(items) => {
                let mut all = Info::default();
                items.iter().for_each(|at| all.merge(&known(self, at)));
                Operator::Def(Arc::new(Def::new(vec![], all)))
            }
            Target::Symbol(id) => Operator::Def(Arc::new(Def::new(vec![], self.defs.get(id).map_or_else(Info::default, |d| d.body.clone())))),
            Target::Lambda { params, body } => {
                Operator::Def(Arc::new(Def::new(params.iter().map(|p| (*p, 0)).collect(), known(self, body))))
            }
            Target::Operator(at) => self.operator_at(*at).unwrap_or_else(|| Operator::Def(Arc::new(Def::new(vec![], Info::default())))),
            Target::Other => Operator::Def(Arc::new(Def::new(vec![], Info::default()))),
        };
        for unit in s.instances.iter().rev() {
            let Some(instance) = self.instances.get(unit).cloned() else { continue };
            let (subs, constant_module) = &*instance;
            picked = match picked {
                Operator::Param { id, arity, level } => match subs.get(&id).and_then(|a| a.operator.clone()) {
                    Some(op) => op,
                    None => Operator::Param { id, arity, level },
                },
                // Built-in operators have no parameters to replace.
                Operator::Def(d) if d.params.len() < d.max.len() => Operator::Def(d),
                Operator::Def(d) => {
                    Operator::Def(Arc::new(Def::new(d.params.clone(), self.substitute(&d.body, subs, *constant_module))))
                }
            };
        }
        match picked {
            Operator::Def(d) => {
                params.extend(&d.params);
                let mut def = Def::new(params, d.body.clone());
                if d.params.len() < d.max.len() {
                    def.info = d.info.clone();
                    def.max.extend(&d.max);
                    def.weight.extend(&d.weight);
                    def.leibniz.extend(&d.leibniz);
                }
                def
            }
            Operator::Param { id, arity, level } => {
                let mut def = Def::new(params, apply_param(id, level, &[]));
                def.max.extend(vec![Temporal; arity]);
                def.weight.extend(vec![true; arity]);
                def.leibniz.extend(vec![true; arity]);
                def
            }
        }
    }

    fn expr(&mut self, e: &Expr) -> Info {
        let info = deeper(|| self.expr_info(e));
        let at = self.at_span(e.span);
        self.out.exprs.insert(at, info.level);
        if let Some(known) = self.selected.get_mut(&at) {
            *known = Some(info.clone());
        }
        info
    }

    fn call(&mut self, e: &Expr, args: &[&Expr]) -> Info {
        let Some(id) = self.id(e.span) else { return Info::default() };
        let params = &self.names.symbol(id).params;
        let infos: Vec<Arg> =
            args.iter().enumerate().map(|(i, a)| self.operator_arg(a, params.get(i).copied().unwrap_or(0))).collect();
        let op = self.operator(id);
        let name = self.name(id);
        let mut out = self.apply(e.span, name, &op, &infos, &[], &[]);
        if self.names.symbol(id).kind == SymbolKind::Builtin {
            self.check_temporal(name, args, &infos, &mut out);
        }
        out
    }

    /// Quantifiers and other expressions that bind variables.
    fn binder(&mut self, span: Span, name: &str, level: Level, max: (Level, bool), bounds: &[QBound], body: Option<&Expr>) -> Info {
        let ranges = self.args(bounds.iter().flat_map(|b| &b.domain));
        let bound = self.bound_ids(bounds.iter().flat_map(|b| &b.names));
        let args = self.args(body);
        let op = Operator::Def(Arc::new(Def::builtin(level, &[max], false)));
        self.apply(span, name, &op, &args, &ranges, &bound)
    }

    fn bind_one(&mut self, span: Span, name: &str, var: &BoundName, domain: Option<&Expr>, body: &Expr) -> Info {
        let ranges = self.args(domain);
        let bound = self.bound_ids([var]);
        let args = [self.arg(body)];
        let op = Operator::Def(Arc::new(Def::builtin(Constant, &[ACT], false)));
        self.apply(span, name, &op, &args, &ranges, &bound)
    }

    fn fields(&mut self, span: Span, name: &str, max: Level, fields: &[(String, Expr)]) -> Info {
        let args = self.args(fields.iter().map(|(_, v)| v));
        let pairs: Vec<Arg> = args
            .into_iter()
            .map(|a| Arg { info: self.construct(a.span, name, Temporal, std::slice::from_ref(&a)), ..a })
            .collect();
        self.construct(span, name, max, &pairs)
    }

    fn expr_info(&mut self, e: &Expr) -> Info {
        use ExprKind::*;
        match &e.kind {
            Number(_) | Str(_) => Info::default(),
            At => self.at.last().cloned().unwrap_or_default(),
            Ident(_) => self.call(e, &[]),
            Apply { args, .. } => self.call(e, &args.iter().collect::<Vec<_>>()),
            Qualified(segs) => self.qualified(e, segs),
            Prefix { arg, .. } | Postfix { arg, .. } => self.call(e, &[arg]),
            Infix { lhs, rhs, .. } => self.call(e, &[lhs, rhs]),
            Paren(x) | Bracket(x) => self.expr(x),
            FnApply { f, args } => {
                let mut all = vec![self.arg(f)];
                all.extend(self.args(args));
                self.construct(e.span, "function application", Action, &all)
            }
            Field { base, .. } => {
                let args = [self.arg(base)];
                self.construct(e.span, "field selection", Action, &args)
            }
            Tuple(v) => {
                let args = self.args(v);
                self.construct(e.span, "<<...>>", Action, &args)
            }
            SetEnum(v) => {
                let args = self.args(v);
                self.construct(e.span, "{...}", Action, &args)
            }
            Junction { items, .. } => {
                let args = self.args(items);
                let mut out = self.construct(e.span, "junction list", Temporal, &args);
                self.check_mixed(&args, &mut out);
                out
            }
            SetFilter { name, domain, pred } => self.bind_one(e.span, "{x \\in S : ...}", name, Some(domain), pred),
            SetMap { expr, bounds } => self.binder(e.span, "{... : x \\in S}", Constant, ACT, bounds, Some(expr)),
            FnCons { bounds, body } => self.binder(e.span, "[x \\in S |-> ...]", Constant, ANY, bounds, Some(body)),
            FnSet { dom, range } => {
                let args = self.args([&**dom, &**range]);
                self.construct(e.span, "[S -> T]", Action, &args)
            }
            Record(v) => self.fields(e.span, "record", Temporal, v),
            RecordSet(v) => self.fields(e.span, "record set", Action, v),
            Except { base, updates } => self.except(e.span, base, updates),
            BoxAction { action, sub } => {
                let args = [self.arg(action), self.arg(sub)];
                self.special(e.span, "[A]_v", Action, &args, &[Action, State])
            }
            AngleAction { actions, sub } => {
                let mut args = self.args(actions);
                args.push(self.arg(sub));
                let mut max = vec![Action; actions.len()];
                max.push(State);
                self.special(e.span, "<<A>>_v", Action, &args, &max)
            }
            FairCond { sub, action, .. } => {
                let args = [self.arg(sub), self.arg(action)];
                self.special(e.span, "fairness", Temporal, &args, &[State, Action])
            }
            Quant { q, bounds, body } => self.quantifier(e.span, *q, bounds, body),
            Choose { name, domain, body } => self.bind_one(e.span, "CHOOSE", name, domain.as_deref(), body),
            If { cond, then_branch, else_branch } => {
                let args = self.args([&**cond, &**then_branch, &**else_branch]);
                self.construct(e.span, "IF", Temporal, &args)
            }
            Case { arms } => {
                let args = self.args(arms.iter().flat_map(|a| a.guard.iter().chain([&a.body])));
                self.construct(e.span, "CASE", Temporal, &args)
            }
            Let { defs, body } => self.let_in(defs, body),
            AssumeProve { assumes, goal } => self.assume_prove(assumes, goal),
            Label { body, .. } => Info { non_leibniz: Set::default(), ..self.expr(body) },
            Lambda { body, .. } => self.expr(body), // reported during name resolution
        }
    }

    fn special(&mut self, span: Span, name: &str, level: Level, args: &[Arg], max: &[Level]) -> Info {
        let max: Vec<(Level, bool)> = max.iter().map(|l| (*l, false)).collect();
        let op = Operator::Def(Arc::new(Def::builtin(level, &max, false)));
        self.apply(span, name, &op, args, &[], &[])
    }

    fn qualified(&mut self, e: &Expr, segs: &[Segment]) -> Info {
        let args: Vec<&Expr> = segs.iter().flat_map(|s| s.args.iter().flatten()).collect();
        let names = self.names;
        let Some(selected) = names.selection(self.at_span(e.span)) else { return self.call(e, &args) };
        let def = self.selection(selected);
        if def.params.is_empty() {
            return def.info;
        }
        let args: Vec<Arg> = args.iter().zip(&def.params).map(|(a, p)| self.operator_arg(a, p.1)).collect();
        let part = |s: &Segment| if s.name.is_empty() { "(...)".to_string() } else { s.name.to_string() };
        let name = segs.iter().map(part).collect::<Vec<_>>().join("!");
        self.apply(e.span, &name, &Operator::Def(Arc::new(def)), &args, &[], &[])
    }

    fn except(&mut self, span: Span, base: &Expr, updates: &[(Vec<PathElem>, Expr)]) -> Info {
        let mut args = vec![self.arg(base)];
        for (path, value) in updates {
            let index = path.iter().flat_map(|p| match p {
                PathElem::Index(v) => v.as_slice(),
                PathElem::Field(_) => &[],
            });
            let index = self.args(index);
            let path = self.construct(value.span, "EXCEPT", Action, &index);
            let mut old = Info::default();
            args.iter().for_each(|a| old.merge(&a.info));
            old.ok = true;
            old.non_leibniz.clear();
            self.at.push(old);
            let value = self.arg(value);
            self.at.pop();
            let span = value.span;
            let pair = [Arg { info: path, operator: None, span }, value];
            args.push(Arg { info: self.construct(span, "EXCEPT", Temporal, &pair), operator: None, span });
        }
        self.construct(span, "EXCEPT", Action, &args)
    }

    fn quantifier(&mut self, span: Span, q: crate::ast::Quant, bounds: &[QBound], body: &Expr) -> Info {
        use crate::ast::Quant::*;
        let (name, level, max) = match q {
            Forall => ("\\A", Constant, ANY),
            Exists => ("\\E", Constant, ANY),
            TForall => ("\\AA", Temporal, (Temporal, false)),
            TExists => ("\\EE", Temporal, (Temporal, false)),
        };
        let mut out = self.binder(span, name, level, max, bounds, Some(body));
        if out.level == Temporal {
            for d in bounds.iter().flat_map(|b| &b.domain) {
                if self.out.expr(self.file, d.span) == Some(Action) {
                    self.report(Code::ActionBound, d.span, "the bound of a quantified temporal formula cannot be an action".into());
                    out.ok = false;
                }
            }
        }
        out
    }

    fn assume_prove(&mut self, assumes: &[Assume], goal: &Expr) -> Info {
        let mut out = Info::default();
        for a in assumes {
            match a {
                Assume::Fact(x) => out.merge(&self.expr(x)),
                Assume::New { decl, domain, .. } => {
                    let declared = match self.id(decl.name.span).map(|id| self.operator(id)) {
                        Some(Operator::Param { level, .. }) => level,
                        _ => Constant,
                    };
                    out.level = out.level.max(declared);
                    if let Some(d) = domain {
                        let info = self.expr(d);
                        if info.level.max(declared) == Temporal {
                            self.report(Code::TemporalNewBound, d.span, "a temporal formula cannot be used as a set".into());
                            out.ok = false;
                        }
                        out.merge(&info);
                    }
                }
            }
        }
        out.merge(&self.expr(goal));
        out.non_leibniz.clear();
        if out.ok {
            for p in out.level_params.clone() {
                if self.names.symbol(p).kind == SymbolKind::Constant {
                    out.limit(p, Action);
                }
            }
        }
        out
    }

    // ---------- definitions ----------
    fn let_in(&mut self, defs: &[Unit], body: &Expr) -> Info {
        let mut constraints = Info::default();
        self.units(defs, &mut |c, u, info| {
            constraints.ok &= info.ok;
            if matches!(u.kind, UnitKind::Instance { .. } | UnitKind::NamedInstance { .. }) {
                constraints.arg_params.extend(&info.arg_params);
            }
            for id in c.defined(u) {
                constraints.constrain(&c.outside(id));
            }
        });
        let mut out = self.expr(body);
        out.ok &= constraints.ok;
        out.constrain(&constraints);
        out.non_leibniz.clear();
        out
    }

    /// The operators a unit defines, including those made by `INSTANCE`.
    fn defined(&self, u: &Unit) -> Vec<SymbolId> {
        match &u.kind {
            UnitKind::OpDef { def: OpDef { name, .. }, .. } | UnitKind::FnDef { name, .. } => self.id(name.span).into_iter().collect(),
            UnitKind::Instance { .. } | UnitKind::NamedInstance { .. } => {
                let ids = self.copies.get(&self.at_span(u.span)).cloned().unwrap_or_default();
                ids.into_iter().filter(|id| self.names.symbol(*id).kind == SymbolKind::Operator).collect()
            }
            _ => vec![],
        }
    }

    /// What a definition says about the parameters of its surroundings.
    fn outside(&self, id: SymbolId) -> Info {
        let Some(def) = self.defs.get(&id) else { return Info::default() };
        let mut info = def.info.clone();
        info.arg_params.retain(|((op, _), p)| !def.params.iter().any(|q| q.0 == *op || q.0 == *p));
        info
    }

    /// Checks units in order and passes each result to `done`. The units from a `RECURSIVE`
    /// declaration to the last definition it announces are first checked assuming that the
    /// operators are constant, then again with what that showed, until nothing changes. This ends
    /// because levels only go up and limits only go down.
    fn units(&mut self, units: &[Unit], done: &mut dyn FnMut(&mut Self, &Unit, &Info)) {
        let mut i = 0;
        while i < units.len() {
            let end = self.recursive_section(&units[i..]) + i;
            if end > i {
                let first: Vec<SymbolId> = units[i..end].iter().flat_map(|u| self.declared_recursive(u)).collect();
                for &id in &first {
                    let arity = self.names.symbol(id).params.len();
                    self.recursive.insert(id);
                    self.defs.entry(id).or_insert_with(|| Arc::new(Def::undefined(arity)));
                }
                loop {
                    let known: Vec<Arc<Def>> = first.iter().map(|id| self.defs[id].clone()).collect();
                    let infos: Vec<Info> = units[i..end].iter().map(|u| self.unit(u)).collect();
                    if first.iter().zip(&known).all(|(id, old)| self.defs[id] == *old) {
                        units[i..end].iter().zip(&infos).for_each(|(u, info)| done(self, u, info));
                        break;
                    }
                }
                i = end;
            } else {
                let info = self.unit(&units[i]);
                done(self, &units[i], &info);
                i += 1;
            }
        }
    }

    fn declared_recursive(&self, u: &Unit) -> Vec<SymbolId> {
        match &u.kind {
            UnitKind::Recursive(ds) => ds.iter().filter_map(|d| self.id(d.name.span)).collect(),
            _ => vec![],
        }
    }

    /// The number of units, starting with the first, that belong to one recursive section.
    fn recursive_section(&self, units: &[Unit]) -> usize {
        let mut pending: Set<SymbolId> = Set::default();
        for (i, u) in units.iter().enumerate() {
            pending.extend(self.declared_recursive(u));
            self.defined(u).iter().for_each(|id| {
                pending.remove(id);
            });
            if pending.is_empty() {
                return if i == 0 { 0 } else { i + 1 };
            }
        }
        units.len()
    }

    fn define(&mut self, name: &Name, params: Vec<(SymbolId, usize)>, body: Info) -> Info {
        let Some(id) = self.id(name.span) else { return body };
        let mut def = Def::new(params, body);
        if let Some(old) = self.defs.get(&id) {
            def = def.refine(old);
        }
        if self.recursive.contains(&id) {
            if let Some(i) = def.max.iter().position(|m| *m < Action) {
                let message = format!("the recursive operator `{name}` primes its argument {}", i + 1);
                self.report(Code::RecursivePrimesParameter, name.span, message);
            }
        }
        let info = def.info.clone();
        self.defs.insert(id, Arc::new(def));
        info
    }

    fn unit(&mut self, u: &Unit) -> Info {
        match &u.kind {
            UnitKind::OpDef { def, .. } => {
                let params = self.param_ids(&def.params);
                let body = self.expr(&def.body);
                self.define(&def.name, params, body)
            }
            UnitKind::FnDef { name, bounds, body, .. } => {
                let id = self.id(name.span).filter(|id| !self.recursive.contains(id));
                let ranges = self.args(bounds.iter().flat_map(|b| &b.domain));
                let mut bound = self.bound_ids(bounds.iter().flat_map(|b| &b.names));
                bound.extend(id);
                self.functions.extend(id);
                let args = [self.arg(body)];
                if id.is_some() {
                    self.functions.pop();
                }
                let op = Operator::Def(Arc::new(Def::builtin(Constant, &[ANY], false)));
                let info = self.apply(u.span, name, &op, &args, &ranges, &bound);
                self.define(name, vec![], info)
            }
            UnitKind::NamedInstance { params, inst, .. } => {
                let params = self.param_ids(params);
                self.instance(u.span, &params, inst)
            }
            UnitKind::Instance { inst, .. } => self.instance(u.span, &[], inst),
            UnitKind::Assume { name, expr } => {
                let info = self.expr(expr);
                if info.level != Constant {
                    let message = format!("an assumption must be a constant, but this is {}", info.level);
                    self.report(Code::AssumptionNotConstant, expr.span, message);
                }
                match name {
                    Some(n) => self.define(n, vec![], info),
                    None => info,
                }
            }
            UnitKind::Theorem { name, expr, proof, .. } => {
                let info = self.expr(expr);
                let level = info.level;
                let mut out = match name {
                    Some(n) => self.define(n, vec![], info),
                    None => info,
                };
                proof.iter().for_each(|p| out.merge(&self.proof(p)));
                if level == Temporal {
                    self.check_temporal_proof(proof.as_ref());
                }
                out
            }
            UnitKind::Use { clause, .. } => self.facts(clause),
            UnitKind::Module(m) => {
                self.module(m);
                Info::default()
            }
            UnitKind::Constants(_) | UnitKind::Variables(_) | UnitKind::Recursive(_) => Info::default(),
        }
    }

    // ---------- modules ----------
    fn module(&mut self, m: &Module) {
        deeper(|| self.module_body(m))
    }

    fn module_body(&mut self, m: &Module) {
        let mut constraints = Info::default();
        let mut theorems = Constant;
        for e in &m.extends {
            if let Some(x) = self.find_module(e) {
                theorems = theorems.max(x.theorems);
            }
        }
        self.units(&m.units, &mut |_, u, info| {
            if !matches!(u.kind, UnitKind::OpDef { .. } | UnitKind::FnDef { .. }) {
                constraints.constrain(info);
            }
            if let UnitKind::Theorem { .. } = u.kind {
                theorems = theorems.max(info.level);
            }
        });
        let at = self.at_span(m.name.span);
        let mut constant = theorems == Constant;
        let symbols = self.names.module_symbols(at);
        for &id in symbols {
            match self.names.symbol(id).kind {
                SymbolKind::Variable => constant = false,
                SymbolKind::Operator => {
                    constant &= self.defs.get(&id).is_none_or(|d| d.body.level == Constant);
                    constraints.constrain(&self.outside(id));
                }
                _ => {}
            }
        }
        if !constant {
            for &id in symbols.iter().filter(|id| self.names.symbol(**id).kind == SymbolKind::Constant) {
                constraints.limit(id, Constant);
            }
        }
        self.modules.insert(at, Arc::new(ModuleInfo { constraints, constant, theorems }));
    }

    fn find_module(&self, name: &Name) -> Option<Arc<ModuleInfo>> {
        let at = match self.id(name.span) {
            Some(nested) => self.names.symbol(nested).declared?,
            None => {
                let file = self.spec.files.iter().position(|f| f.module.name == *name)?;
                Location { file, span: self.spec.files[file].module.name.span }
            }
        };
        self.modules.get(&at).cloned()
    }

    fn instance(&mut self, unit: Span, params: &[(SymbolId, usize)], inst: &Instance) -> Info {
        let Some(module) = self.find_module(&inst.module) else { return Info::default() };
        let mut subs = Substitutions::default();
        for (param, how) in self.names.substitutions(self.file, unit).unwrap_or_default() {
            let arity = self.names.symbol(*param).params.len();
            let arg = match how {
                Substitution::Explicit(i) => self.operator_arg(&inst.subs[*i].1, arity),
                Substitution::Implicit(id) => {
                    let op = self.operator(*id);
                    match arity {
                        0 => Arg { info: self.apply(inst.module.span, "", &op, &[], &[], &[]), operator: None, span: inst.module.span },
                        _ => operator_value(op, inst.module.span),
                    }
                }
            };
            subs.insert(*param, arg);
        }
        let mut out = Info { ok: subs.values().all(|a| a.info.ok), ..Info::default() };
        self.check_substitutions(inst, &module, &subs, &mut out);

        let ids: Vec<SymbolId> = params.iter().map(|p| p.0).collect();
        let mut all = self.substitute(&module.constraints, &subs, module.constant);
        subs.values().for_each(|a| all.constrain(&a.info));
        all.limits.retain(|p, _| !ids.contains(p));
        all.arg_limits.retain(|(p, _), _| !ids.contains(p));
        all.arg_params.retain(|((op, _), p)| !ids.contains(op) && !ids.contains(p));
        out.constrain(&all);

        for id in self.copies.get(&self.at_span(unit)).cloned().unwrap_or_default() {
            let source = self.names.symbol(id).instance_of.unwrap();
            let Some(def) = self.defs.get(&source).cloned() else { continue };
            let body = self.substitute(&def.body, &subs, module.constant);
            let copy = Def::new(params.iter().chain(&def.params).copied().collect(), body);
            self.defs.insert(id, Arc::new(copy));
        }
        self.instances.insert(self.at_span(unit), Arc::new((subs, module.constant)));
        out
    }

    fn check_substitutions(&mut self, inst: &Instance, module: &ModuleInfo, subs: &Substitutions, out: &mut Info) {
        let mut params: Vec<&SymbolId> = subs.keys().collect();
        params.sort();
        for &p in params {
            let (value, name) = (&subs[&p], self.name(p));
            let declared = if self.names.symbol(p).kind == SymbolKind::Variable { State } else { Constant };
            let own = (!module.constant).then_some(declared);
            let limit = module.constraints.limits.get(&p).copied().into_iter().chain(own).min();
            if let Some(limit) = limit.filter(|l| value.info.level > *l) {
                if value.info.ok {
                    let message = format!("`{name}` of module `{}` is replaced by {}, but at most {} is allowed", inst.module, value.info.level, limit);
                    self.report(Code::SubstitutionLevel, value.span, message);
                }
                out.ok = false;
            }
            let Some(Operator::Def(f)) = &value.operator else { continue };
            if f.leibniz.contains(&false) {
                let message = format!("`{name}` of module `{}` is replaced by an operator that is not Leibniz (it depends on more than the value of its argument)", inst.module);
                self.report(Code::NonLeibnizSubstitution, value.span, message);
            }
            for k in 0..f.max.len() {
                let required = module.constraints.arg_limits.get(&(p, k)).copied().unwrap_or(Constant);
                if f.max(k) < required {
                    if f.info.ok {
                        let message = format!("module `{}` applies `{name}` to {required}, but argument {} of this operator can be at most {}", inst.module, k + 1, f.max(k));
                        self.report(Code::SubstitutedOperatorLevel, value.span, message);
                    }
                    out.ok = false;
                }
            }
            for ((op, k), q) in &module.constraints.arg_params {
                let Some(passed) = subs.get(q).filter(|a| *op == p && a.info.level > f.max(*k)) else { continue };
                if f.info.ok && passed.info.ok {
                    let message = format!("module `{}` applies `{name}` to `{}`, which is replaced by {}, but this operator accepts at most {}", inst.module, self.name(*q), passed.info.level, f.max(*k));
                    self.report(Code::SubstitutionCoparameterLevel, value.span, message);
                }
                out.ok = false;
            }
        }
    }

    /// The information about an expression after replacing the parameters of its module.
    fn substitute(&self, body: &Info, subs: &Substitutions, constant_module: bool) -> Info {
        let mut out = Info { ok: body.ok && subs.values().all(|a| a.info.ok), level: body.level, ..Info::default() };
        let level_params = |p: SymbolId| match subs.get(&p) {
            Some(a) => a.info.level_params.iter().copied().collect(),
            None => vec![p],
        };
        for &p in &body.level_params {
            if let Some(a) = subs.get(&p) {
                out.level = out.level.max(a.info.level);
            }
            out.level_params.extend(level_params(p));
        }
        for &p in &body.all_params {
            match subs.get(&p) {
                Some(a) => {
                    out.all_params.extend(&a.info.all_params);
                    out.non_leibniz.extend(&a.info.non_leibniz);
                    if body.non_leibniz.contains(&p) {
                        out.non_leibniz.extend(&a.info.all_params);
                    }
                }
                None => {
                    out.all_params.insert(p);
                    if body.non_leibniz.contains(&p) {
                        out.non_leibniz.insert(p);
                    }
                }
            }
        }
        for (&p, &limit) in &body.limits {
            let limit = match self.names.symbol(p).kind {
                SymbolKind::Constant if !constant_module => Constant,
                SymbolKind::Variable if !constant_module => State,
                _ => limit,
            };
            level_params(p).into_iter().for_each(|q| out.limit(q, limit));
        }
        for (&(p, k), &limit) in &body.arg_limits {
            match subs.get(&p).map(|a| &a.operator) {
                None => out.arg_limit((p, k), limit),
                Some(Some(Operator::Param { id, .. })) => out.arg_limit((*id, k), limit),
                Some(_) => {}
            }
        }
        for &((op, k), p) in &body.arg_params {
            let op = match subs.get(&op).map(|a| &a.operator) {
                None => op,
                Some(Some(Operator::Param { id, .. })) => *id,
                Some(Some(Operator::Def(f))) => {
                    level_params(p).into_iter().for_each(|q| out.limit(q, f.max(k)));
                    continue;
                }
                Some(None) => continue,
            };
            if let Some(a) = subs.get(&p) {
                out.arg_limit((op, k), a.info.level);
            }
            out.arg_params.extend(level_params(p).into_iter().map(|q| ((op, k), q)));
        }
        out
    }

    // ---------- proofs ----------
    fn facts(&mut self, c: &ByClause) -> Info {
        let mut out = Info::default();
        c.facts.iter().for_each(|f| out.merge(&self.expr(f)));
        out
    }

    fn proof(&mut self, p: &Proof) -> Info {
        let steps = match p {
            Proof::Obvious | Proof::Omitted => return Info::default(),
            Proof::By(c) => return self.facts(c),
            Proof::Steps(steps) => steps,
        };
        let mut out = Info::default();
        let mut previous = None;
        for s in steps {
            let stated = deeper(|| self.step(s, previous.take()));
            if let StepKind::Assert(Expr { kind: ExprKind::Infix { rhs, .. }, .. }) = &s.kind {
                // `@` at the start of the next step is this right-hand side.
                previous = Some(self.expr(rhs));
            }
            out.merge(&stated);
        }
        out
    }

    fn step(&mut self, s: &Step, previous: Option<Info>) -> Info {
        let mut out = match &s.kind {
            StepKind::Qed => Info::default(),
            StepKind::Assert(e) => {
                let pushed = previous.map(|p| self.at.push(p)).is_some();
                let info = self.expr(e);
                if pushed {
                    self.at.pop();
                }
                info
            }
            StepKind::Suffices(e) | StepKind::Case(e) | StepKind::Have(e) => {
                let arg = self.arg(e);
                if matches!(e.kind, ExprKind::AssumeProve { .. }) {
                    arg.info
                } else {
                    self.construct(s.span, "step", Temporal, &[arg])
                }
            }
            StepKind::Pick { bounds, body } => {
                let info = self.binder(s.span, "PICK", Constant, ANY, bounds, Some(body));
                if info.level == Temporal {
                    for d in bounds.iter().flat_map(|b| &b.domain) {
                        if self.out.expr(self.file, d.span) != Some(Constant) {
                            self.report(Code::TemporalPickBound, d.span, "the bound of a temporal PICK must be a constant".into());
                        }
                    }
                }
                info
            }
            StepKind::Take(bounds) => self.binder(s.span, "TAKE", Constant, ANY, bounds, None),
            StepKind::Witness(es) => {
                let args = self.args(es);
                self.construct(s.span, "WITNESS", Action, &args)
            }
            StepKind::Use(c) | StepKind::Hide(c) => self.facts(c),
            StepKind::Define(us) => {
                let mut out = Info::default();
                self.units(us, &mut |_, _, info| out.merge(info));
                out
            }
        };
        let at = self.at_span(s.span);
        self.steps.insert(at, out.level);
        if let Some(id) = self.id(s.span) {
            self.defs.insert(id, Arc::new(Def::new(vec![], out.clone())));
        }
        if let Some(p) = &s.proof {
            out.merge(&self.proof(p));
            if self.steps[&at] == Temporal {
                self.check_temporal_proof(Some(p));
            }
        }
        out
    }

    /// Steps that change the goal or assumptions must be constant if the goal is temporal,
    /// because they would only hold in the first state.
    fn check_temporal_proof(&mut self, p: Option<&Proof>) {
        let Some(Proof::Steps(steps)) = p else { return };
        for s in steps {
            let constant = self.steps[&self.at_span(s.span)] == Constant;
            match &s.kind {
                StepKind::Take(_) | StepKind::Witness(_) | StepKind::Have(_) if !constant => {
                    let message = "TAKE, WITNESS and HAVE must be constant when proving a temporal formula".to_string();
                    self.report(Code::TemporalGoalStep, s.span, message);
                }
                StepKind::Case(_) => {
                    if !constant {
                        self.report(Code::TemporalGoalCase, s.span, "CASE must be constant when proving a temporal formula".into());
                    }
                    self.check_temporal_proof(s.proof.as_ref());
                }
                StepKind::Qed => self.check_temporal_proof(s.proof.as_ref()),
                _ => {}
            }
        }
    }
}

fn apply_param(id: SymbolId, level: Level, args: &[Arg]) -> Info {
    let mut out = Info { level, ..Info::default() };
    out.level_params.insert(id);
    out.all_params.insert(id);
    for (i, a) in args.iter().enumerate() {
        out.merge(&a.info);
        out.arg_limit((id, i), a.info.level);
        out.arg_params.extend(a.info.level_params.iter().map(|p| ((id, i), *p)));
    }
    out
}

fn operator_value(op: Operator, span: Span) -> Arg {
    let info = match &op {
        Operator::Def(def) => Info { non_leibniz: Set::default(), ..def.info.clone() },
        Operator::Param { id, level, .. } => apply_param(*id, *level, &[]),
    };
    Arg { info, operator: Some(op), span }
}

/// The arguments that `def` passes on to its operator argument `i`, and at which position.
fn passed<'a>(def: &'a Def, i: usize, args: &'a [Arg], arity: usize) -> impl Iterator<Item = (&'a Arg, usize)> + 'a {
    let pairs = args.iter().enumerate().flat_map(move |(j, a)| (0..arity).map(move |k| (j, a, k)));
    pairs.filter(move |(j, _, k)| def.passes(i, *j, *k)).map(|(_, a, k)| (a, k))
}
