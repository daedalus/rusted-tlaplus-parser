//! Source positions: every node's span must cover exactly the text it was parsed from.
use rusted_tlaplus_parser::*;

/// Direct sub-expressions of `e`, including those inside bounds and LET definitions.
fn children(e: &Expr) -> Vec<&Expr> {
    use ExprKind::*;
    let mut out: Vec<&Expr> = Vec::new();
    match &e.kind {
        Ident(_) | Number(_) | Str(_) | At => {}
        Apply { args, .. } => out.extend(args),
        Qualified(segs) => out.extend(segs.iter().flat_map(|s| s.args.iter().flatten())),
        Prefix { arg, .. } | Postfix { arg, .. } => out.push(arg),
        Infix { lhs, rhs, .. } => out.extend([&**lhs, &**rhs]),
        Paren(x) | Bracket(x) => out.push(x),
        FnApply { f, args } => {
            out.push(f);
            out.extend(args);
        }
        Field { base, .. } => out.push(base),
        Tuple(v) | SetEnum(v) => out.extend(v),
        Junction { items, .. } => out.extend(items),
        SetFilter { domain, pred, .. } => out.extend([&**domain, &**pred]),
        SetMap { expr, bounds } => {
            out.push(expr);
            out.extend(bounds.iter().flat_map(|b| &b.domain));
        }
        FnCons { bounds, body } | Quant { bounds, body, .. } => {
            out.extend(bounds.iter().flat_map(|b| &b.domain));
            out.push(body);
        }
        FnSet { dom, range } => out.extend([&**dom, &**range]),
        Record(v) | RecordSet(v) => out.extend(v.iter().map(|(_, x)| x)),
        Except { base, updates } => {
            out.push(base);
            for (path, x) in updates {
                for p in path {
                    if let PathElem::Index(a) = p {
                        out.extend(a);
                    }
                }
                out.push(x);
            }
        }
        BoxAction { action, sub } | FairCond { action, sub, .. } => out.extend([&**action, &**sub]),
        AngleAction { actions, sub } => {
            out.extend(actions);
            out.push(sub);
        }
        Choose { domain, body, .. } => {
            out.extend(domain.as_deref());
            out.push(body);
        }
        If { cond, then_branch, else_branch } => out.extend([&**cond, &**then_branch, &**else_branch]),
        Case { arms } => {
            for a in arms {
                out.extend(&a.guard);
                out.push(&a.body);
            }
        }
        Let { defs, body } => {
            out.extend(defs.iter().flat_map(unit_exprs));
            out.push(body);
        }
        AssumeProve { assumes, goal } => {
            for a in assumes {
                match a {
                    Assume::Fact(x) => out.push(x),
                    Assume::New { domain, .. } => out.extend(domain),
                }
            }
            out.push(goal);
        }
        Label { label, body } => out.extend([&**label, &**body]),
        Lambda { body, .. } => out.push(body),
    }
    out
}

fn unit_exprs(u: &Unit) -> Vec<&Expr> {
    match &u.kind {
        UnitKind::OpDef { def, .. } => vec![&def.body],
        UnitKind::FnDef { bounds, body, .. } => bounds.iter().flat_map(|b| &b.domain).chain([body]).collect(),
        UnitKind::Assume { expr, .. } | UnitKind::Theorem { expr, .. } => vec![expr],
        UnitKind::Instance { inst, .. } | UnitKind::NamedInstance { inst, .. } => {
            inst.subs.iter().map(|(_, x)| x).collect()
        }
        _ => vec![],
    }
}

fn inside(inner: Span, outer: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

/// Checks `e` and everything below it; returns the number of nodes visited.
fn check(src: &str, e: &Expr) -> usize {
    let text = e.span.text(src);
    assert_eq!(text, text.trim(), "span has surrounding blanks");
    // LAMBDA and ASSUME/PROVE are not expressions on their own; `-` is only a value as an argument.
    let standalone = !matches!(&e.kind, ExprKind::Lambda { .. } | ExprKind::AssumeProve { .. })
        && !matches!(&e.kind, ExprKind::Ident(s) if s == "-");
    if standalone {
        // Keep the original column: junction lists are alignment sensitive.
        let padded = format!("{}{text}", " ".repeat(e.span.start.col - 1));
        let again = parse_expression(&padded).unwrap_or_else(|err| panic!("{err}\n{padded}"));
        assert_eq!(&again, e, "{padded}");
    }
    let mut n = 1;
    for c in children(e) {
        assert!(inside(c.span, e.span), "`{}` is outside `{text}`", c.span.text(src));
        n += check(src, c);
    }
    n
}

fn check_units(src: &str, units: &[Unit], outer: Span) -> usize {
    let mut n = 0;
    let mut last = outer.start;
    for u in units {
        assert!(inside(u.span, outer) && last <= u.span.start, "{}", u.span);
        last = u.span.end;
        if let UnitKind::Module(m) = &u.kind {
            n += check_units(src, &m.units, m.span);
        }
        for e in unit_exprs(u) {
            assert!(inside(e.span, u.span));
            n += check(src, e);
        }
    }
    n
}

const SPEC: &str = r#"prose before the module, with ünïcode
---- MODULE M ----
EXTENDS Naturals, Sequences
CONSTANTS N, Op(_, _), _ \prec _
VARIABLES hr, x
(* a (* nested *) é comment *)
vars == <<hr, x>>
Init == /\ hr \in (1 .. 12)   \* line comment
        /\ \/ x = "s\"é"
           \/ x ∈ {1, 2.5, 3 . 5, \hFF}
Next == \/ hr' = IF hr # 12 THEN hr + 1 ELSE -1
        \/ [x EXCEPT !.a[1, 2] = @ + 1, !["b"] = {}]' = x'[1].f
Spec == Init /\ [][Next]_vars /\ WF_vars(Next) /\ SF_Op(1, 2)(Next) /\ WF_<<hr>>(<<Next>>_hr)
a (+) b == a + b
-. a == 0 - a
f[i \in 1..3, j \in {1}] == i + j
LOCAL g(h(_), n) == LET RECURSIVE k(_) k(m) == m
                        LOCAL z == 1
                    IN  k(n) * h(z)
Sets == <<{y \in N : y > 1}, {y * 2 : y \in N}, [N -> N], [a : N, b : N], [a |-> 1], [y \in N |-> y]>>
Ap == Op(LAMBDA p, q : p + q, -) + I(3)!J!Op(1, 2)
Quants == \A p, q \in N, r \in N : \E s : CHOOSE t \in N : lab(p) :: t = CASE p -> 1 [] OTHER -> 2
Hide == \EE foo : I(foo)!Spec -+-> []<>~x^+
I(y) == INSTANCE Other WITH A <- 1, B <- y, + <- -
---- MODULE Inner ----
Q == 1
====
LOCAL INSTANCE Foo
ASSUME Pos == N \in Nat
THEOREM Thm == ASSUME NEW c \in N, c > 0 PROVE Spec => []Init
<1>1. Init => x = 1 BY DEF Init, I!Spec
<1> QED BY <1>1
====
trailing garbage
"#;

#[test]
fn every_span_reparses_to_its_node() {
    let m = parse_module(SPEC).unwrap();
    assert!(m.span.text(SPEC).starts_with("---- MODULE M"));
    assert!(m.span.text(SPEC).ends_with("<1>1\n===="));
    let n = check_units(SPEC, &m.units, m.span);
    assert!(n > 150, "only {n} nodes visited");
}

#[test]
fn positions_are_one_based_and_count_characters() {
    let e = parse_expression("é_\n").unwrap_err();
    assert_eq!((e.line, e.col), (1, 1));
    let e = parse_expression("x ∈\n  S \\cup T").unwrap();
    let ExprKind::Infix { rhs, .. } = &e.kind else { panic!("{e:?}") };
    assert_eq!(e.span.start, Pos { offset: 0, line: 1, col: 1 });
    assert_eq!(rhs.span.to_string(), "2:3-2:11");
    assert_eq!(rhs.span.start.offset, "x ∈\n  ".len());
}

#[test]
fn names_know_where_they_are() {
    let m = parse_module(SPEC).unwrap();
    assert_eq!(m.extends[1].span.text(SPEC), "Sequences");
    let named = |n: &str| {
        m.units.iter().find(|u| matches!(&u.kind,
            UnitKind::OpDef { def, .. } if def.name == *n)).unwrap()
    };
    let g = named("g");
    assert!(g.span.text(SPEC).starts_with("LOCAL g("));
    let UnitKind::OpDef { def, .. } = &g.kind else { unreachable!() };
    assert_eq!((def.name.span.text(SPEC), def.params[0].name.span.text(SPEC)), ("g", "h"));
    let UnitKind::OpDef { def, .. } = &named("(+)").kind else { unreachable!() };
    assert_eq!(def.name.span.text(SPEC), "(+)");
    let UnitKind::Theorem { proof: Some(Proof::Steps(steps)), .. } = &m.units.last().unwrap().kind else {
        panic!("no proof")
    };
    assert_eq!(steps[0].span.text(SPEC), "<1>1. Init => x = 1 BY DEF Init, I!Spec");
    let Some(Proof::By(by)) = &steps[0].proof else { panic!("no BY") };
    assert_eq!(by.defs[1].span.text(SPEC), "I!Spec");
}

#[test]
fn fairness_subscript_is_split_from_the_operator() {
    let src = "WF_vars(Next)";
    let e = parse_expression(src).unwrap();
    let ExprKind::FairCond { sub, action, .. } = &e.kind else { panic!("{e:?}") };
    assert_eq!((e.span.text(src), sub.span.text(src), action.span.text(src)), (src, "vars", "Next"));
}

#[test]
fn equality_ignores_positions() {
    assert_eq!(parse_expression("a+b").unwrap(), parse_expression("  a\n + b").unwrap());
    assert_ne!(parse_expression("a+b").unwrap(), parse_expression("a+c").unwrap());
}

#[test]
fn readme_example() {
    let src = "---- MODULE M ----\nNext == x' = x + 1\n====";
    let m = parse_module(src).unwrap();
    let UnitKind::OpDef { def, .. } = &m.units[0].kind else { panic!() };
    assert_eq!(def.name.span.to_string(), "2:1-2:5");
    assert_eq!(def.body.span.text(src), "x' = x + 1");
}
