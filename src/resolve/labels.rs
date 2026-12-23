//! Labels (`F(x) == \A y \in S : lab(y) :: P`) and the selectors that refer to them and to other
//! parts of a definition: `F(1)!lab(2)`, `F(1)!2`, `F(1)!(2)!<<`. A port of `generateLabel` and
//! `selectorToNode` in SANY's `Generator.java`.
use super::*;

/// The labels that can be named after `F!` or `F!lab!`; the values index `Resolver::labels`.
pub(super) type LabelSet = HashMap<String, usize>;

#[derive(Debug)]
pub(super) struct Label<'s> {
    params: Vec<SelectedParam>,
    body: Place<'s>,
    inner: LabelSet,
    /// Set when the label is in the scope of a `NEW` in this goal's `ASSUME`.
    under_new_of: Option<usize>,
}

/// The labels of the innermost definition, theorem, named step or label body.
#[derive(Default)]
pub(super) struct LabelScope {
    labels: LabelSet,
    /// Variables bound since the scope began; a label must list exactly these.
    bound: Vec<SymbolId>,
}

/// A named theorem or step that states an `ASSUME`/`PROVE`.
pub(super) struct Goal {
    suffices: bool,
    /// Whether the resolver has not passed the end of its proof yet.
    in_proof: bool,
}

impl LabelScope {
    pub(super) fn into_labels(self) -> LabelSet {
        self.labels
    }
}

impl Goal {
    /// Whether the `NEW` symbols of the goal are in scope here.
    fn assumptions_visible(&self) -> bool {
        self.suffices != self.in_proof
    }
}

/// What a definition, theorem or step stands for.
#[derive(Clone)]
pub(super) struct Body<'s> {
    place: Place<'s>,
    labels: LabelSet,
}

#[derive(Debug, Clone, Copy)]
pub(super) struct Place<'s> {
    file: usize,
    node: Node<'s>,
}

#[derive(Debug, Clone, Copy)]
enum Node<'s> {
    Expr(&'s Expr),
    /// The statement of a named theorem or step. `whole` is set until the `SUFFICES` around it
    /// has been selected away.
    Goal { statement: &'s Expr, goal: usize, whole: bool },
    /// `[x \in S] == e`, `PICK x \in S : e` or `TAKE x \in S`.
    Binder(&'s [QBound], Option<&'s Expr>),
    /// Expressions side by side: the arguments of `f[x, y]` or of a proof step.
    Items(&'s [Expr]),
    /// The name of an operator with this arity, given as an argument.
    Operator(usize, &'s Expr),
    /// A `NEW` declaration.
    New,
    /// A field name, which SANY represents as a string.
    Text,
}

/// The result of following a chain of selectors.
#[derive(Clone)]
pub(super) struct Selection<'s> {
    /// `None` when the chain ends with the name of a `LET` definition.
    place: Option<Place<'s>>,
    /// The last definition whose name is part of the chain.
    symbol: SymbolId,
    trail: Trail<'s>,
    by_label: bool,
}

/// What a chain of selectors met on the way.
#[derive(Clone, Default)]
struct Trail<'s> {
    params: Vec<SelectedParam>,
    /// Arguments for `params`.
    args: Vec<&'s Expr>,
    /// The `INSTANCE` units whose substitutions apply, outermost first.
    instances: Vec<Location>,
}

/// The parts of a node that can be selected.
enum Parts<'s> {
    Args(Vec<Node<'s>>),
    Bound { variables: Vec<SymbolId>, domains: Vec<&'s Expr>, body: Option<&'s Expr> },
    /// `!i!j`: guard or body of an arm.
    Case(&'s [CaseArm]),
    AssumeProve { assumes: &'s [Assume], goal: &'s Expr, of: Option<usize> },
    None,
}

/// An operator name found at the start of a chain or after a `LET` was selected.
pub(super) struct Found<'s> {
    pub symbol: SymbolId,
    /// Index of the last segment of its name.
    pub at: usize,
    pub args: Vec<&'s Expr>,
}

#[derive(Clone, Copy, PartialEq)]
enum Previous {
    Name,
    Label,
    Part,
}

type Failure = (Code, String);

fn invalid<T>(message: String) -> Result<T, Failure> {
    Err((Code::InvalidSelector, message))
}

/// Whether a segment is a name, as opposed to `1`, `<<`, `>>`, `:`, `@` or `(...)`.
fn is_name(part: &str) -> bool {
    !is_selector(part)
}

/// Which of `count` operands `!part` picks, from 0.
fn operand(part: &str, count: usize) -> Option<usize> {
    match part {
        "<<" if count > 0 => Some(0),
        ">>" if count == 2 => Some(1),
        _ => part.parse::<usize>().ok()?.checked_sub(1).filter(|i| *i < count),
    }
}

/// Parentheses have no node of their own in SANY.
fn strip(mut e: &Expr) -> &Expr {
    while let ExprKind::Paren(x) = &e.kind {
        e = x;
    }
    e
}

/// `A \X B \X C` is a single operator with three operands.
fn product<'s>(e: &'s Expr, out: &mut Vec<Node<'s>>) {
    match &e.kind {
        ExprKind::Infix { op, lhs, rhs } if ops::canonical(op) == "\\times" => {
            product(lhs, out);
            out.push(Node::Expr(rhs));
        }
        _ => out.push(Node::Expr(e)),
    }
}

impl<'s> Resolver<'s> {
    // ---------- definitions of labels ----------
    /// Resolves something that may contain labels, and returns them.
    pub(super) fn labelled<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (T, LabelSet) {
        self.label_scopes.push(LabelScope::default());
        let result = f(self);
        (result, self.label_scopes.pop().unwrap().labels)
    }

    /// Resolves the body of an expression that binds `variables`.
    pub(super) fn binding(&mut self, variables: &[SymbolId], body: &'s Expr) {
        let Some(scope) = self.label_scopes.last_mut() else { return self.expr(body) };
        let outer = scope.bound.len();
        scope.bound.extend(variables);
        self.expr(body);
        self.label_scopes.last_mut().unwrap().bound.truncate(outer);
    }

    pub(super) fn label(&mut self, label: &'s Expr, body: &'s Expr) {
        let (name, args): (&str, &[Expr]) = match &label.kind {
            ExprKind::Apply { name, args } => (name, args),
            ExprKind::Ident(name) => (name, &[]),
            _ => return self.expr(body),
        };
        if self.label_scopes.is_empty() {
            let message = format!("label `{name}` is not in a definition, a named theorem or a named proof step");
            return self.report(Code::LabelOutsideDefinition, label.span, message);
        }
        if self.assume_depths.iter().skip(1).any(|under_new| *under_new) {
            let message = format!("label `{name}` is in the scope of a NEW declaration of a nested ASSUME/PROVE");
            return self.report(Code::LabelUnderNestedNew, label.span, message);
        }
        if self.except_values > 0 {
            return self.report(Code::LabelInExcept, label.span, format!("label `{name}` is inside an EXCEPT"));
        }
        let (_, inner) = self.labelled(|r| {
            r.assertion(body);
        });
        self.label_parameters(name, args, label.span);
        let param = |a: &Expr| self.out.refs.get(&self.at(a.span)).map_or(SelectedParam::Undefined, |id| SelectedParam::Variable(*id));
        let new = Label {
            params: args.iter().map(param).collect(),
            body: Place { file: self.file, node: Node::Expr(body) },
            inner,
            under_new_of: self.goal.filter(|_| self.goal_after_new),
        };
        let index = self.labels.len();
        let labels = &mut self.label_scopes.last_mut().unwrap().labels;
        if labels.contains_key(name) {
            self.report(Code::DuplicateLabel, label.span, format!("label `{name}` is already used in the same place"));
        } else {
            labels.insert(name.to_string(), index);
            self.labels.push(new);
        }
    }

    /// The parameters of a label must be exactly the variables bound between it and the enclosing
    /// definition or label.
    fn label_parameters(&mut self, name: &str, args: &'s [Expr], span: Span) {
        let bound = self.label_scopes.last().unwrap().bound.clone();
        let mut given = HashSet::new();
        for a in args {
            let ExprKind::Ident(arg) = &a.kind else { continue };
            let id = self.lookup(ops::canonical(arg));
            if let Some(id) = id {
                self.refer(a.span, id);
            }
            if id.is_some_and(|id| self.sym(id).kind == SymbolKind::Param && !given.insert(id)) {
                self.report(Code::LabelRepeatedParameter, a.span, format!("label `{name}` lists `{arg}` twice"));
            }
            if !id.is_some_and(|id| bound.contains(&id)) {
                // A parameter of the operator itself is given with the operator: `F(1)!lab`.
                let message = format!("`{arg}` cannot be a parameter of label `{name}`: it is not a variable bound inside the definition");
                self.report(Code::LabelExtraParameter, a.span, message);
            }
        }
        for id in bound.iter().filter(|id| !given.contains(id)) {
            let message = format!("label `{name}` must have the bound variable `{}` as a parameter", self.sym(*id).name);
            self.report(Code::LabelMissingParameter, span, message);
        }
    }

    // ---------- what selectors can reach ----------
    fn define(&mut self, id: SymbolId, node: Node<'s>, labels: LabelSet) {
        self.bodies.insert(id, Body { place: Place { file: self.file, node }, labels });
    }

    pub(super) fn define_operator(&mut self, id: SymbolId, body: &'s Expr, labels: LabelSet) {
        self.define(id, Node::Expr(body), labels);
    }

    pub(super) fn define_function(&mut self, id: SymbolId, bounds: &'s [QBound], body: &'s Expr, labels: LabelSet) {
        self.define(id, Node::Binder(bounds, Some(body)), labels);
    }

    /// Resolves the statement of a theorem or step. If `named`, also returns its goal.
    pub(super) fn goal(&mut self, statement: &'s Expr, named: bool, suffices: bool) -> (Scope, Option<usize>) {
        let goal = (named && matches!(statement.kind, ExprKind::AssumeProve { .. })).then(|| {
            self.goals.push(Goal { suffices, in_proof: true });
            self.goals.len() - 1
        });
        self.goal = goal;
        self.goal_after_new = false;
        let scope = self.assertion(statement);
        self.goal = None;
        (scope, goal)
    }

    pub(super) fn end_proof(&mut self, goal: Option<usize>) {
        if let Some(g) = goal {
            self.goals[g].in_proof = false;
        }
    }

    pub(super) fn define_statement(&mut self, id: SymbolId, statement: &'s Expr, goal: Option<usize>, labels: LabelSet) {
        let node = match goal {
            Some(goal) => Node::Goal { statement, goal, whole: true },
            None => Node::Expr(statement),
        };
        self.define(id, node, labels);
    }

    pub(super) fn define_step(&mut self, id: SymbolId, step: &'s StepKind, goal: Option<usize>, labels: LabelSet) {
        let node = match step {
            StepKind::Assert(e) => return self.define_statement(id, e, goal, labels),
            StepKind::Suffices(e) if goal.is_some() => return self.define_statement(id, e, goal, labels),
            StepKind::Suffices(e) | StepKind::Case(e) | StepKind::Have(e) => Node::Items(std::slice::from_ref(e)),
            StepKind::Witness(es) => Node::Items(es),
            StepKind::Pick { bounds, body } => Node::Binder(bounds, Some(body)),
            StepKind::Take(bounds) => Node::Binder(bounds, None),
            StepKind::Qed => Node::Items(&[]),
            StepKind::Use(_) | StepKind::Hide(_) | StepKind::Define(_) => return,
        };
        self.define(id, node, labels);
    }

    // ---------- selectors ----------
    /// Follows the segments after `found`. Returns `None` after reporting a problem.
    pub(super) fn select(&mut self, segs: &[Part<'s>], found: Found<'s>, span: Span, usage: Use) -> Option<Selection<'s>> {
        let Found { mut symbol, at: mut i, args: mut name_args } = found;
        let mut trail = Trail::default();
        let place = loop {
            let source = self.source(symbol);
            let Some(Body { place, mut labels }) = self.bodies.get(&source).cloned() else {
                let message = format!("subexpression of `{}` used inside its own definition", self.sym(symbol).name);
                self.report(Code::InvalidSelector, span, message);
                return None;
            };
            trail.params.push(SelectedParam::Of(symbol));
            trail.args.append(&mut name_args);
            let mut copy = symbol;
            while let Some(original) = self.sym(copy).instance_of {
                trail.instances.extend(self.sym(copy).declared);
                copy = original;
            }
            i += 1;
            let mut last_label = None;
            while let Some((name, label_args)) = segs.get(i).filter(|(part, _)| is_name(part)) {
                let Some(&label) = labels.get(*name) else {
                    let message = format!("`{}` has no label `{name}`", path(&segs[..i]));
                    self.report(Code::NoSuchLabel, span, message);
                    return None;
                };
                self.label_reference(label, name, *label_args, span, usage)?;
                trail.args.extend(label_args.unwrap_or(&[]));
                trail.params.extend(&self.labels[label].params);
                labels = self.labels[label].inner.clone();
                last_label = Some(label);
                i += 1;
            }
            let mut place = last_label.map_or(place, |l| self.labels[l].body);
            if i == segs.len() {
                break Some(place);
            }
            let mut previous = if last_label.is_some() { Previous::Label } else { Previous::Name };
            let next_name = loop {
                if let Err((code, message)) = self.step_into(&mut place, segs, &mut i, previous, &mut trail) {
                    self.report(code, span, message);
                    return None;
                }
                previous = Previous::Part;
                i += 1;
                match segs.get(i) {
                    None => break None,
                    Some((next, _)) if is_name(next) => match self.let_scope(&mut place) {
                        Some(scope) => break Some(scope),
                        None => {
                            let message = format!("`{}` is not a LET expression, so no name can follow it", path(&segs[..i]));
                            self.report(Code::InvalidSelector, span, message);
                            return None;
                        }
                    },
                    Some((":", _)) => {
                        self.report(Code::InvalidSelector, span, "`!:` cannot follow an operand selector".into());
                        return None;
                    }
                    Some(_) => {}
                }
            };
            let Some(scope) = next_name else { break Some(place) };
            let next = self.find_operator(segs, i, Some(&scope), span, usage)?;
            if next.at + 1 == segs.len() {
                trail.params.push(SelectedParam::Of(next.symbol));
                trail.args.extend(next.args);
                symbol = next.symbol;
                break None;
            }
            Found { symbol, at: i, args: name_args } = next;
        };
        let by_label = segs.last().is_some_and(|(part, _)| is_name(part));
        let selection = Selection { place, symbol, trail, by_label };
        self.check_selection(&selection, span, usage)?;
        Some(selection)
    }

    /// Checks that a selected part suits its use.
    fn check_selection(&mut self, selection: &Selection<'s>, span: Span, usage: Use) -> Option<()> {
        let &Selection { place, by_label, ref trail, .. } = selection;
        let count = |p: &SelectedParam| if let SelectedParam::Of(id) = p { self.sym(*id).params.len() } else { 1 };
        let (params, args) = (trail.params.iter().map(count).sum::<usize>(), trail.args.len());
        let operator_arity = place.and_then(|p| match p.node {
            Node::Operator(n, _) => Some(n),
            Node::Expr(e) => match &strip(e).kind {
                ExprKind::Lambda { params, .. } => Some(params.len()),
                _ => None,
            },
            _ => None,
        });
        let is_assume_prove = |e: &Expr| matches!(e.kind, ExprKind::AssumeProve { .. });
        let statement = match place.map(|p| p.node) {
            Some(Node::New) => Some((Code::InvalidSelector, "a NEW declaration")),
            Some(Node::Goal { .. }) => Some((Code::InvalidSelector, "an ASSUME/PROVE")),
            Some(Node::Expr(e)) => match &e.kind {
                ExprKind::AssumeProve { .. } if by_label => Some((Code::AssumeProveAsExpression, "an ASSUME/PROVE")),
                ExprKind::AssumeProve { .. } => Some((Code::InvalidSelector, "an ASSUME/PROVE")),
                ExprKind::Label { body, .. } if is_assume_prove(body) => {
                    Some((Code::AssumeProveAsExpression, "an ASSUME/PROVE"))
                }
                _ => None,
            },
            _ => None,
        };
        let problem = match (statement, usage) {
            (Some(_), Use::Fact) => None,
            (Some((code, what)), _) => Some((code, format!("this selects {what}, not an expression"))),
            (_, Use::Definition) if place.is_some() => {
                Some((Code::UndefinedSymbol, "only definitions can be listed after DEF".to_string()))
            }
            (_, Use::Definition) => None,
            (_, Use::Operator(want)) => {
                let arity = params + operator_arity.unwrap_or(0);
                let message = || format!("an operator with {want} parameter(s) is required, but this selects one with {arity}");
                (arity != want).then(|| (Code::OperatorArgumentArity, message()))
            }
            _ if operator_arity.is_some() => {
                Some((Code::InvalidSelector, "this selects an operator, not an expression".to_string()))
            }
            _ => {
                let message = || format!("{params} argument(s) needed for the parameters and bound variables, but {args} given");
                (params != args).then(|| (Code::SelectorArgumentCount, message()))
            }
        };
        if let Some((code, message)) = problem {
            self.report(code, span, message);
            return None;
        }
        Some(())
    }

    fn label_reference(&mut self, label: usize, name: &str, args: Args<'s>, span: Span, usage: Use) -> Option<()> {
        let Label { ref params, under_new_of, .. } = self.labels[label];
        let arity = params.len();
        if under_new_of.is_some_and(|g| !self.goals[g].assumptions_visible()) {
            let message = format!("label `{name}` is in the scope of a NEW declaration that is not visible here");
            self.report(Code::InvalidSelector, span, message);
            return None;
        }
        if !matches!(usage, Use::Expr | Use::Fact) {
            return Some(());
        }
        let args = args.unwrap_or(&[]);
        if args.len() != arity {
            let message = format!("label `{name}` takes {arity} argument(s), but {} given", args.len());
            self.report(Code::LabelArgumentCount, span, message);
            return None;
        }
        self.exprs(args);
        Some(())
    }

    /// The names defined by a `LET`, if that is what was selected, possibly behind labels.
    fn let_scope(&self, place: &mut Place<'s>) -> Option<HashMap<String, SymbolId>> {
        let Node::Expr(mut e) = place.node else { return None };
        while let ExprKind::Paren(x) | ExprKind::Label { body: x, .. } = &e.kind {
            e = x;
        }
        self.lets.get(&Location { file: place.file, span: e.span }).cloned()
    }

    /// Replaces `place` by the part of it that `segs[*i]` selects.
    fn step_into(
        &mut self, place: &mut Place<'s>, segs: &[Part<'s>], i: &mut usize, previous: Previous, trail: &mut Trail<'s>,
    ) -> Result<(), Failure> {
        let (part, part_args) = segs[*i];
        let is_last = *i + 1 == segs.len();
        if part == ":" {
            let next_is_name = !is_last && is_name(segs[*i + 1].0);
            if previous == Previous::Part || !(is_last && previous == Previous::Name || next_is_name) {
                return invalid("`!:` can only follow a name, at the end or before another name".into());
            }
            return Ok(());
        }
        let missing = || invalid(format!("`{}` has no operand `{part}`", path(&segs[..*i])));
        if let Node::Goal { statement, goal, whole: true } = place.node {
            if self.goals[goal].suffices {
                if operand(part, 1).is_none() {
                    return missing();
                }
                place.node = Node::Goal { statement, goal, whole: false };
                return Ok(());
            }
        }
        place.node = match self.parts(place, &mut trail.instances)? {
            Parts::None => return invalid(format!("`{}` has no subexpressions to select", path(&segs[..*i]))),
            Parts::Args(nodes) => match operand(part, nodes.len()) {
                Some(n) => nodes[n],
                None => return missing(),
            },
            Parts::Bound { variables, domains, body } => {
                let names = variables.len();
                if part == "@" || part.is_empty() {
                    trail.params.extend(variables.into_iter().map(SelectedParam::Variable));
                    if let Some(given) = part_args.filter(|_| part.is_empty()) {
                        if given.len() != names {
                            return invalid(format!("{names} variable(s) are bound here, but {} argument(s) given", given.len()));
                        }
                        self.exprs(given);
                        trail.args.extend(given);
                    }
                    match body {
                        Some(body) => Node::Expr(body),
                        None => return invalid("this has no body to select".into()),
                    }
                } else {
                    match operand(part, domains.len()) {
                        Some(n) => Node::Expr(domains[n]),
                        None => return missing(),
                    }
                }
            }
            Parts::Case(arms) => {
                if is_last {
                    return invalid("part of a CASE is selected with two numbers, `!i!j`".into());
                }
                let Some(arm) = operand(part, arms.len()) else { return missing() };
                *i += 1;
                match (operand(segs[*i].0, 2), &arms[arm].guard) {
                    (Some(0), Some(guard)) => Node::Expr(guard),
                    (Some(0), None) => return invalid("`OTHER` cannot be selected".into()),
                    (Some(_), _) => Node::Expr(&arms[arm].body),
                    (None, _) => return invalid("the second selector of a CASE must be 1 or 2".into()),
                }
            }
            Parts::AssumeProve { assumes, goal, of } => {
                let Some(n) = operand(part, assumes.len() + 1) else { return missing() };
                let under_new = assumes[..n].iter().any(|a| matches!(a, Assume::New { .. }));
                if under_new && !of.is_some_and(|g| self.goals[g].assumptions_visible()) {
                    return invalid("this clause is in the scope of a NEW declaration that is not visible here".into());
                }
                match assumes.get(n) {
                    None => Node::Expr(goal),
                    Some(Assume::Fact(e)) => Node::Expr(e),
                    Some(Assume::New { .. }) if is_last => Node::New,
                    Some(Assume::New { .. }) => return invalid("a NEW declaration has no subexpressions to select".into()),
                }
            }
        };
        Ok(())
    }

    fn parts(&self, place: &mut Place<'s>, instances: &mut Vec<Location>) -> Result<Parts<'s>, Failure> {
        use ExprKind::*;
        let mut goal = None;
        let e = match place.node {
            Node::Expr(e) => e,
            Node::Goal { statement, goal: g, .. } => {
                goal = Some(g);
                statement
            }
            Node::Items(es) => return Ok(Parts::Args(es.iter().map(Node::Expr).collect())),
            Node::Binder(bounds, body) => return Ok(self.binder(place.file, bounds, body)),
            Node::Operator(..) | Node::New | Node::Text => return Ok(Parts::None),
        };
        let nodes = |es: &[&'s Expr]| Parts::Args(es.iter().map(|e| Node::Expr(e)).collect());
        let list = |es: &'s [Expr]| Parts::Args(es.iter().map(Node::Expr).collect());
        let at = Location { file: place.file, span: e.span };
        let symbol = self.out.refs.get(&at).map(|id| self.sym(*id));
        // A name introduced by NEW, a theorem or a step has no operands even when it is applied.
        let has_operands = symbol.is_some_and(|s| {
            matches!(s.kind, SymbolKind::Builtin | SymbolKind::Constant | SymbolKind::Param | SymbolKind::Operator)
        });
        let applied = |args: Vec<&'s Expr>| {
            let arities = symbol.map_or(&[][..], |s| &s.params);
            let node = |(i, e): (usize, &'s Expr)| match arities.get(i) {
                Some(&n) if n > 0 && !matches!(e.kind, Lambda { .. }) => Node::Operator(n, e),
                _ => Node::Expr(e),
            };
            Parts::Args(args.into_iter().enumerate().map(node).collect())
        };
        Ok(match &e.kind {
            Paren(x) | Label { body: x, .. } | Bracket(x) => {
                place.node = Node::Expr(x);
                return self.parts(place, instances);
            }
            Number(_) | Str(_) | At | Ident(_) => Parts::None,
            Qualified(_) if self.selections.contains_key(&at) => {
                let s = &self.selections[&at];
                match s.place {
                    Some(p) if s.trail.args.is_empty() => {
                        // The selected expression counts as the single operand of this one.
                        place.file = p.file;
                        instances.extend(&s.trail.instances);
                        Parts::Args(vec![p.node])
                    }
                    _ => applied(s.trail.args.clone()),
                }
            }
            Apply { .. } | Qualified(_) | Prefix { .. } | Postfix { .. } | Infix { .. } if !has_operands => Parts::None,
            Apply { args, .. } => applied(args.iter().collect()),
            Qualified(segs) => applied(segs.iter().flat_map(|s| s.args.iter().flatten()).collect()),
            Prefix { arg, .. } | Postfix { arg, .. } => nodes(&[arg]),
            Infix { op, .. } if ops::canonical(op) == "\\times" => {
                let mut factors = Vec::new();
                product(e, &mut factors);
                Parts::Args(factors)
            }
            Infix { lhs, rhs, .. } => nodes(&[lhs, rhs]),
            FnApply { f, args } if args.len() == 1 => nodes(&[f, &args[0]]),
            FnApply { f, args } => Parts::Args(vec![Node::Expr(f), Node::Items(args)]),
            Field { base, .. } => Parts::Args(vec![Node::Expr(base), Node::Text]),
            Tuple(es) | SetEnum(es) | Junction { items: es, .. } => list(es),
            SetFilter { name, domain, pred } => {
                Parts::Bound { variables: self.variables(place.file, [name]), domains: vec![domain], body: Some(pred) }
            }
            SetMap { expr: body, bounds } | FnCons { bounds, body } | Quant { bounds, body, .. } => self.binder(place.file, bounds, Some(body)),
            Choose { name, domain, body } => Parts::Bound {
                variables: self.variables(place.file, [name]),
                domains: domain.iter().map(|d| &**d).collect(),
                body: Some(body),
            },
            FnSet { dom, range } => nodes(&[dom, range]),
            Record(fields) | RecordSet(fields) => Parts::Args(fields.iter().map(|(_, e)| Node::Expr(e)).collect()),
            Except { base, .. } => nodes(&[base]),
            BoxAction { action, sub } => nodes(&[action, sub]),
            AngleAction { actions, sub } => nodes(&[&actions[0], sub]),
            FairCond { sub, action, .. } => nodes(&[sub, action]),
            If { cond, then_branch, else_branch } => nodes(&[cond, then_branch, else_branch]),
            Case { arms } => Parts::Case(arms),
            Let { body, .. } => nodes(&[body]),
            AssumeProve { assumes, goal: prove } => Parts::AssumeProve { assumes, goal: prove, of: goal },
            Lambda { params, body } => Parts::Bound {
                variables: self.names(place.file, params),
                domains: vec![],
                body: Some(body),
            },
        })
    }

    fn names<'a>(&self, file: usize, names: impl IntoIterator<Item = &'a Name>) -> Vec<SymbolId> {
        names.into_iter().map(|n| self.out.refs[&Location { file, span: n.span }]).collect()
    }

    fn variables<'a>(&self, file: usize, names: impl IntoIterator<Item = &'a BoundName>) -> Vec<SymbolId> {
        let split = |n: &'a BoundName| match n {
            BoundName::Id(n) => std::slice::from_ref(n),
            BoundName::Tuple(v) => v,
        };
        self.names(file, names.into_iter().flat_map(split))
    }

    fn binder(&self, file: usize, bounds: &'s [QBound], body: Option<&'s Expr>) -> Parts<'s> {
        Parts::Bound {
            variables: self.variables(file, bounds.iter().flat_map(|b| &b.names)),
            domains: bounds.iter().filter_map(|b| b.domain.as_ref()).collect(),
            body,
        }
    }

    /// The part of a selection that later passes need.
    pub(super) fn selected(&self, s: &Selection<'s>) -> Selected {
        let at = |p: &Place, e: &Expr| Location { file: p.file, span: e.span };
        let source = self.source(s.symbol);
        let (target, expression) = match &s.place {
            None => (Target::Symbol(s.symbol), None),
            Some(p) => match p.node {
                Node::Goal { statement, whole: false, .. } => (Target::Expr(at(p, statement)), Some(at(p, statement))),
                Node::Goal { statement, .. } => (Target::Symbol(source), Some(at(p, statement))),
                Node::Expr(e) => {
                    let target = match &strip(e).kind {
                        ExprKind::Lambda { params, body } => {
                            Target::Lambda { params: self.names(p.file, params), body: at(p, body) }
                        }
                        _ => Target::Expr(at(p, e)),
                    };
                    (target, Some(at(p, e)))
                }
                Node::Operator(_, e) => (Target::Operator(at(p, e)), None),
                Node::Items(es) => (Target::Items(es.iter().map(|e| at(p, e)).collect()), None),
                Node::Binder(..) => (Target::Symbol(source), None),
                _ => (Target::Other, None),
            },
        };
        let Trail { params, instances, .. } = s.trail.clone();
        Selected { params, instances, target, by_label: s.by_label, expression }
    }
}

/// `F!lab!1`, for messages.
pub(super) fn path(segs: &[Part<'_>]) -> String {
    let show = |(name, _): &Part<'_>| if name.is_empty() { "(...)" } else { name }.to_string();
    segs.iter().map(show).collect::<Vec<_>>().join("!")
}
