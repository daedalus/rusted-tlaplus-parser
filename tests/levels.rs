//! Level checking. The expected results were checked against SANY, see `difftest/`.
use rusted_tlaplus_parser::*;
use Code::*;

fn load(text: &str) -> (Spec, Resolution, Levels) {
    let module = format!("---- MODULE M ----\nEXTENDS Naturals\nCONSTANTS C, D\nVARIABLES x, y\n{text}\n====");
    let spec = Loader::new().load_source(&module).unwrap();
    let names = resolve(&spec);
    assert!(!names.has_errors(), "{text}: {:?}", names.diagnostics);
    let levels = check_levels(&spec, &names);
    (spec, names, levels)
}

#[track_caller]
fn check(text: &str, expected: &[Code]) {
    let (_, _, levels) = load(text);
    let codes: Vec<Code> = levels.diagnostics.iter().map(|d| d.code).collect();
    assert_eq!(codes, expected, "{text}\n{:?}", levels.diagnostics);
}

#[test]
fn levels_of_definitions() {
    let (_, names, levels) = load(
        "c == C + 1\ns == x + C\na == x' = x\nt == [][a]_x\ne == ENABLED a\nf(p) == p'\n\
         q == \\A i \\in {1} : i = x\ng(p) == [][p]_x\nw == WF_x(a)\nu == a /\\ UNCHANGED y\n\
         p(op(_)) == op(x')\nr == p(LAMBDA z : 1)",
    );
    let level = |name: &str| {
        let id = names.symbol_ids().find(|id| names.symbol(*id).name == name && names.symbol(*id).kind == SymbolKind::Operator);
        levels.symbol(id.unwrap()).unwrap()
    };
    assert!(levels.diagnostics.is_empty(), "{:?}", levels.diagnostics);
    for (name, expected) in [
        ("c", Level::Constant), ("s", Level::State), ("a", Level::Action), ("t", Level::Temporal),
        ("e", Level::State), ("f", Level::Action), ("q", Level::State), ("g", Level::Temporal),
        ("w", Level::Temporal), ("u", Level::Action),
    ] {
        assert_eq!(level(name), expected, "{name}");
    }
}

#[test]
fn levels_of_expressions() {
    let (spec, _, levels) = load("a == x + y' = C");
    let UnitKind::OpDef { def, .. } = &spec.root().module.units[2].kind else { panic!() };
    let ExprKind::Infix { lhs, rhs, .. } = &def.body.kind else { panic!() };
    let file = spec.files.len() - 1;
    assert_eq!(levels.expr(file, lhs.span), Some(Level::Action));
    assert_eq!(levels.expr(file, rhs.span), Some(Level::Constant));
}

#[test]
fn arguments() {
    check("a == x'", &[]);
    check("a == (x')'", &[ArgumentLevel]);
    check("p(n) == n'\na == p(x)\nb == p(x')", &[ArgumentLevel]);
    check("p(n) == n'\nq(n) == p(n)\nb == q(x')", &[ArgumentLevel]); // the limit is passed on
    check("a == {[]TRUE}", &[ArgumentLevel]);
    check("a == [][x' = 1]_(x')", &[ArgumentLevel]);
    check("a == LET z == x' IN z'", &[ArgumentLevel]);
    check("a == [x' EXCEPT ![1] = @']", &[ArgumentLevel]);
    // only the first error of a chain is reported
    check("a == ((x')')'", &[ArgumentLevel]);
    check("ASSUME C = 1\nASSUME x = 1", &[AssumptionNotConstant]);
}

#[test]
fn operator_arguments() {
    check("p(op(_)) == op(x')\nf(n) == n\na == p(f)", &[]);
    check("p(op(_)) == op(x')\nf(n) == n'\na == p(f)", &[OperatorParameterLevel]);
    check("p(op(_)) == op(x')\na == p(LAMBDA n : n')", &[OperatorParameterLevel]);
    check("p(op(_), n) == op(n)\nf(n) == n'\na == p(f, x)", &[]);
    check("p(op(_), n) == op(n)\nf(n) == n'\na == p(f, x')", &[OperatorCoparameterLevel]);
}

#[test]
fn temporal_formulas() {
    check("a == [][x' = 1]_x /\\ <><<x' = 1>>_x /\\ [](x = 1)", &[]);
    check("a == [](x' = 1)", &[AlwaysAction]);
    check("a == <>(x' = 1)", &[EventuallyAction]);
    check("a == (x' = 1) ~> (x = 1)", &[LeadsToAction]);
    check("a == (x' = 1) /\\ [](x = 1)", &[MixedActionTemporal]);
    check("a ==\n  /\\ x' = 1\n  /\\ [](x = 1)", &[MixedActionTemporal]);
    check("a == \\A i \\in x' : [](x = i)", &[ActionBound]);
    check("a == \\A i \\in []TRUE : TRUE", &[TemporalBound]);
}

#[test]
fn recursive_definitions() {
    check("RECURSIVE f(_)\nf(n) == IF n = 0 THEN x' ELSE f(n - 1)\na == f(1)'", &[ArgumentLevel]);
    check("RECURSIVE f(_)\nf(n) == IF n = 0 THEN 1 ELSE f(n')", &[RecursivePrimesParameter, ArgumentLevel]);
    // f is an action because g is
    check("RECURSIVE f(_), g(_)\nf(n) == g(n)\ng(n) == x' = f(n)\na == f(1)'", &[ArgumentLevel]);
    // the parameters of a recursive operator may be operators
    check("RECURSIVE f(_, _)\nf(op(_), n) == op(x')\na == f(LAMBDA i : i', 1)", &[OperatorParameterLevel]);
    // unlike in SANY, h stays a state function
    check("RECURSIVE f(_)\nh == x\nf(n) == h' = f(n)", &[]);
    check("RECURSIVE f(_), g\nf(n) == g' = f(n)\ng == x", &[]);
    // it takes several rounds until f is known to be an action
    check("RECURSIVE f, g, h\nf == g\ng == h\nh == x' = f\na == f'", &[ArgumentLevel]);
}

#[test]
fn instances() {
    let module = |body: &str, unit: &str| format!("---- MODULE I ----\n{body}\n====\n{unit}");
    let variable = "VARIABLE v\nn == v'";
    check(&module(variable, "INSTANCE I WITH v <- x + C"), &[]);
    check(&module(variable, "INSTANCE I WITH v <- x'"), &[SubstitutionLevel]);
    // the constants of a module without variables may be replaced by anything
    check(&module("CONSTANT k\nn == {k}", "INSTANCE I WITH k <- x'"), &[]);
    check(&module("CONSTANT k\nn == {k}", "INSTANCE I WITH k <- []TRUE"), &[SubstitutionLevel]);
    check(&module("CONSTANT k\nVARIABLE v\nn == {k}", "INSTANCE I WITH k <- x, v <- y"), &[SubstitutionLevel]);
    // the level of an imported definition depends on the substitution
    check(&module("CONSTANT k\nn == {k}", "J == INSTANCE I WITH k <- x\na == J!n'"), &[]);
    check(&module("CONSTANT k\nn == {k}", "J == INSTANCE I WITH k <- x'\na == J!n'"), &[ArgumentLevel]);
    check(&module("CONSTANT k\nn == {k}", "J(k) == INSTANCE I\na == J(x)!n'\nb == J(x')!n'"), &[ArgumentLevel]);
    let op = "CONSTANT F(_)\nn == F(1)";
    check(&module(op, "INSTANCE I WITH F <- LAMBDA n1 : {n1}"), &[]);
    check(&module(op, "INSTANCE I WITH F <- LAMBDA n1 : n1'"), &[NonLeibnizSubstitution]);
    check(&module(op, "INSTANCE I WITH F <- []"), &[NonLeibnizSubstitution]);
    check(&module(op, "INSTANCE I WITH F <- ENABLED\nb(z) == 1"), &[NonLeibnizSubstitution]);
}

#[test]
fn proofs() {
    let goal = |goal: &str, step: &str| format!("THEOREM {goal}\n<1> {step}\n<1> QED");
    check(&goal("[](x = 1)", "TAKE i \\in C"), &[]);
    check(&goal("[](x = 1)", "TAKE i \\in x"), &[TemporalGoalStep]);
    check(&goal("x = 1", "TAKE i \\in x"), &[]);
    check(&goal("[](x = 1)", "CASE x = 1"), &[TemporalGoalCase]);
    check(&goal("TRUE", "PICK i \\in x : [](i = 1)"), &[TemporalPickBound]);
    check(&goal("TRUE", "x = y\n<1> @ = x'\n<1> @ = 1"), &[]);
    check("THEOREM ASSUME NEW i \\in []TRUE PROVE TRUE", &[TemporalNewBound]);
}

#[test]
fn selectors() {
    let a = "a(p) == \\E i \\in C : lab(i) :: <<x, x', p, i>>\n";
    let with = |unit: &str, expected: &[Code]| check(&format!("{a}{unit}"), expected);
    // the level is that of the picked part, not of the whole definition
    with("b == a(1)!lab(2)!1'", &[]);
    with("b == a(1)!lab(2)!2'", &[ArgumentLevel]);
    with("b == a(1)!lab(2)'", &[ArgumentLevel]);
    with("b == a(1)!1'", &[]);
    // arguments count where the picked part uses them
    with("b == a(x')!lab(2)!3'", &[ArgumentLevel]);
    with("b == a(x')!lab(2)!1'", &[]);
    with("b == a(1)!lab(x')!4'", &[ArgumentLevel]);
    with("b == a(1)!(x')!4'", &[ArgumentLevel]);
    // the picked part limits its arguments
    check("a(p) == <<p', p>>\nb == a(x')!1", &[ArgumentLevel]);
    check("a(p) == <<p', p>>\nb == a(x')!2", &[]);
    check("a == [][x' = 1]_x\nb == [](a!1)", &[AlwaysAction]);
    check("f == [i, j \\in C |-> i]\na == f[x', x]\nb == a!2'", &[ArgumentLevel]);
    check("a == LET g(z) == <<z, x>> IN g(1)\nb == a!:!g(x)'\nc1 == a!:!g(x')'", &[ArgumentLevel]);
    // through another selection
    check("a == <<x, <<x', 1>>>>\nb == a!2\nc1 == b!1!2'\nd == b!1!1'", &[ArgumentLevel]);
    check("RECURSIVE f(_)\nf(n) == <<n, f(n), x'>>\nb == f(1)!1'\nc1 == f(1)!3'", &[ArgumentLevel]);
}

#[test]
fn selectors_as_operators() {
    let on = "On(F(_), z) == F(z)\na == \\E i \\in C : lab(i) :: <<i', x>>\n";
    check(&format!("{on}b == On(a!lab, x)"), &[]);
    check(&format!("{on}b == On(a!lab, x')"), &[OperatorCoparameterLevel]);
    // the operator that `d` passes on
    check(&format!("{on}d == On(LAMBDA i : i', 1)\nb == d!1!(x)\nc1 == d!1!(x')"), &[ArgumentLevel]);
}

#[test]
fn selectors_through_instances() {
    let m = "---- MODULE I ----\nVARIABLE k\nn(p) == <<k, p, k'>>\nm == n(1)\n====\n";
    let with = |unit: &str, expected: &[Code]| check(&format!("{m}{unit}"), expected);
    with("J == INSTANCE I WITH k <- x\na == J!n(1)!1'", &[]);
    with("J == INSTANCE I WITH k <- x\na == J!n(1)!3'", &[ArgumentLevel]);
    with("J == INSTANCE I WITH k <- x\na == J!n(x')!2'", &[ArgumentLevel]);
    with("J(k) == INSTANCE I\na == J(x)!n(1)!1'\nb == J(x)!n(1)!2'", &[]);
}

/// What a definition binds itself must not be passed on to the definitions that use it: that made
/// the time and memory for a chain of definitions quadratic.
#[test]
fn long_chain_of_definitions() {
    let mut src = String::from("---- MODULE M ----\nVARIABLE x\nd0(a) == a\n");
    for i in 1..4000 {
        src += &format!("d{i}(a) == \\A c \\in a : c = d{}(a) /\\ x = c\n", i - 1);
    }
    src += "====\n";
    let spec = Loader::new().load_source(&src).unwrap();
    let names = resolve(&spec);
    let start = std::time::Instant::now();
    let levels = check_levels(&spec, &names);
    assert!(levels.diagnostics.is_empty());
    assert!(start.elapsed().as_secs() < 5, "took {:?}", start.elapsed());
}
