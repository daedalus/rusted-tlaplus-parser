//! Read-only traversal of the AST in source order.
//!
//! Override the methods for the nodes of interest and call the matching `walk_*` function to
//! continue into their children.
use crate::ast::*;

pub trait Visit {
    fn visit_expr(&mut self, e: &Expr) {
        walk_expr(self, e)
    }
    fn visit_unit(&mut self, u: &Unit) {
        walk_unit(self, u)
    }
    fn visit_instance(&mut self, i: &Instance) {
        walk_instance(self, i)
    }
    fn visit_step(&mut self, s: &Step) {
        walk_step(self, s)
    }
}

pub fn walk_bounds<V: Visit + ?Sized>(v: &mut V, bounds: &[QBound]) {
    bounds.iter().flat_map(|b| &b.domain).for_each(|d| v.visit_expr(d));
}

pub fn walk_instance<V: Visit + ?Sized>(v: &mut V, i: &Instance) {
    i.subs.iter().for_each(|(_, e)| v.visit_expr(e));
}

pub fn walk_expr<V: Visit + ?Sized>(v: &mut V, e: &Expr) {
    use ExprKind::*;
    match &e.kind {
        Ident(_) | Number(_) | Str(_) | At => {}
        Apply { args, .. } => args.iter().for_each(|a| v.visit_expr(a)),
        Qualified(segs) => segs.iter().flat_map(|s| s.args.iter().flatten()).for_each(|a| v.visit_expr(a)),
        Prefix { arg, .. } | Postfix { arg, .. } => v.visit_expr(arg),
        Infix { lhs, rhs, .. } => {
            v.visit_expr(lhs);
            v.visit_expr(rhs);
        }
        Paren(x) | Bracket(x) => v.visit_expr(x),
        FnApply { f, args } => {
            v.visit_expr(f);
            args.iter().for_each(|a| v.visit_expr(a));
        }
        Field { base, .. } => v.visit_expr(base),
        Tuple(xs) | SetEnum(xs) | Junction { items: xs, .. } => xs.iter().for_each(|x| v.visit_expr(x)),
        SetFilter { domain, pred, .. } => {
            v.visit_expr(domain);
            v.visit_expr(pred);
        }
        SetMap { expr, bounds } => {
            v.visit_expr(expr);
            walk_bounds(v, bounds);
        }
        FnCons { bounds, body } | Quant { bounds, body, .. } => {
            walk_bounds(v, bounds);
            v.visit_expr(body);
        }
        FnSet { dom, range } => {
            v.visit_expr(dom);
            v.visit_expr(range);
        }
        Record(fs) | RecordSet(fs) => fs.iter().for_each(|(_, x)| v.visit_expr(x)),
        Except { base, updates } => {
            v.visit_expr(base);
            for (path, value) in updates {
                for p in path {
                    if let PathElem::Index(a) = p {
                        a.iter().for_each(|x| v.visit_expr(x));
                    }
                }
                v.visit_expr(value);
            }
        }
        BoxAction { action, sub } => {
            v.visit_expr(action);
            v.visit_expr(sub);
        }
        AngleAction { actions, sub } => {
            actions.iter().for_each(|x| v.visit_expr(x));
            v.visit_expr(sub);
        }
        FairCond { sub, action, .. } => {
            v.visit_expr(sub);
            v.visit_expr(action);
        }
        Choose { domain, body, .. } => {
            domain.iter().for_each(|d| v.visit_expr(d));
            v.visit_expr(body);
        }
        If { cond, then_branch, else_branch } => {
            v.visit_expr(cond);
            v.visit_expr(then_branch);
            v.visit_expr(else_branch);
        }
        Case { arms } => {
            for a in arms {
                a.guard.iter().for_each(|g| v.visit_expr(g));
                v.visit_expr(&a.body);
            }
        }
        Let { defs, body } => {
            defs.iter().for_each(|d| v.visit_unit(d));
            v.visit_expr(body);
        }
        AssumeProve { assumes, goal } => {
            for a in assumes {
                match a {
                    Assume::Fact(x) => v.visit_expr(x),
                    Assume::New { domain, .. } => domain.iter().for_each(|d| v.visit_expr(d)),
                }
            }
            v.visit_expr(goal);
        }
        Label { label, body } => {
            v.visit_expr(label);
            v.visit_expr(body);
        }
        Lambda { body, .. } => v.visit_expr(body),
    }
}

pub fn walk_unit<V: Visit + ?Sized>(v: &mut V, u: &Unit) {
    match &u.kind {
        UnitKind::Constants(_) | UnitKind::Variables(_) | UnitKind::Recursive(_) => {}
        UnitKind::Assume { expr, .. } => v.visit_expr(expr),
        UnitKind::Theorem { expr, proof, .. } => {
            v.visit_expr(expr);
            proof.iter().for_each(|p| walk_proof(v, p));
        }
        UnitKind::OpDef { def, .. } => v.visit_expr(&def.body),
        UnitKind::FnDef { bounds, body, .. } => {
            walk_bounds(v, bounds);
            v.visit_expr(body);
        }
        UnitKind::Instance { inst, .. } | UnitKind::NamedInstance { inst, .. } => v.visit_instance(inst),
        UnitKind::Use { clause, .. } => clause.facts.iter().for_each(|f| v.visit_expr(f)),
        UnitKind::Module(m) => m.units.iter().for_each(|u| v.visit_unit(u)),
    }
}

pub fn walk_proof<V: Visit + ?Sized>(v: &mut V, p: &Proof) {
    match p {
        Proof::Obvious | Proof::Omitted => {}
        Proof::By(c) => c.facts.iter().for_each(|f| v.visit_expr(f)),
        Proof::Steps(steps) => steps.iter().for_each(|s| v.visit_step(s)),
    }
}

pub fn walk_step<V: Visit + ?Sized>(v: &mut V, s: &Step) {
    match &s.kind {
        StepKind::Qed => {}
        StepKind::Suffices(e) | StepKind::Assert(e) | StepKind::Case(e) | StepKind::Have(e) => v.visit_expr(e),
        StepKind::Pick { bounds, body } => {
            walk_bounds(v, bounds);
            v.visit_expr(body);
        }
        StepKind::Take(bounds) => walk_bounds(v, bounds),
        StepKind::Witness(es) => es.iter().for_each(|e| v.visit_expr(e)),
        StepKind::Use(c) | StepKind::Hide(c) => c.facts.iter().for_each(|f| v.visit_expr(f)),
        StepKind::Define(us) => us.iter().for_each(|u| v.visit_unit(u)),
    }
    s.proof.iter().for_each(|p| walk_proof(v, p));
}
