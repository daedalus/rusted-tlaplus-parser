use rusted_tlaplus_parser::*;

fn e(src: &str) -> Expr {
    parse_expression(src).unwrap_or_else(|err| panic!("{src}: {err}"))
}
fn show(src: &str) -> String {
    e(src).to_string()
}
fn fails(src: &str) -> String {
    parse_expression(src).expect_err(src).message
}

const HOUR_CLOCK: &str = r#"
Some prose before the module is ignored.
---------------------- MODULE HourClock ----------------------
EXTENDS Naturals, Sequences
CONSTANT N, Op(_, _), _ \prec _
VARIABLES hr, x
(* a (* nested *) comment *)
HCini == hr \in (1 .. 12)   \* line comment
HCnxt == hr' = IF hr # 12 THEN hr + 1 ELSE 1
HC == HCini /\ [][HCnxt]_hr
Spec == HC /\ WF_hr(HCnxt)
a (+) b == a + b
Inc(f(_), n) == f(n)
f[i \in 1..3, j \in {1}] == i + j
M == INSTANCE Other WITH A <- 1, B <- hr
LOCAL INSTANCE Foo
ASSUME N \in Nat
THEOREM Thm == HC => []HCini
-------------------------------------------------------------
====
trailing garbage (* unterminated
"#;

#[test]
fn full_module() {
    let m = parse_module(HOUR_CLOCK).unwrap();
    assert_eq!(m.name, "HourClock");
    assert_eq!(m.extends, ["Naturals", "Sequences"]);
    assert_eq!(m.units.len(), 13);
    // Display output must itself be parseable and stable.
    let printed = m.to_string();
    let again = parse_module(&printed).unwrap_or_else(|err| panic!("{err}\n{printed}"));
    assert_eq!(printed, again.to_string());
}

#[test]
fn precedence_ranges() {
    // `+` (10) is lower than `-` (11): a + (b - c)
    match e("a + b - c").kind {
        ExprKind::Infix { op, rhs, .. } => {
            assert_eq!(op, "+");
            assert!(matches!(rhs.kind, ExprKind::Infix { ref op, .. } if op == "-"));
        }
        other => panic!("{other:?}"),
    }
    // left associativity of /\ and *
    assert!(matches!(e("a /\\ b /\\ c").kind, ExprKind::Infix { lhs, .. } if matches!(lhs.kind, ExprKind::Infix { .. })));
    assert!(matches!(e("a * b * c").kind, ExprKind::Infix { lhs, .. } if matches!(lhs.kind, ExprKind::Infix { .. })));
    // `=` (5) binds tighter than `/\` (3) and `~` (4)
    assert_eq!(show("~a = b /\\ c"), "~a = b /\\ c");
    assert!(matches!(e("~a = b").kind, ExprKind::Prefix { .. }));
    assert!(matches!(e("a => b /\\ c").kind, ExprKind::Infix { op, .. } if op == "=>"));
}

#[test]
fn precedence_conflicts() {
    assert!(fails("a /\\ b \\/ c").contains("precedence conflict"));
    assert!(fails("a = b = c").contains("precedence conflict"));
    assert!(fails("a / b / c").contains("precedence conflict"));
    assert!(fails("a + b $ c").contains("precedence conflict"));
    assert!(fails("[]P = Q").contains("precedence conflict"));
    assert!(parse_expression("(a /\\ b) \\/ c").is_ok());
}

#[test]
fn junction_lists() {
    let src = "\\/ /\\ x = 1\n   /\\ y' = 2\n\\/ /\\ x = 3\n   /\\ y' = 4\n\\/ z";
    match e(src).kind {
        ExprKind::Junction { kind: Junction::Or, items } => {
            assert_eq!(items.len(), 3);
            assert!(matches!(&items[0].kind, ExprKind::Junction { kind: Junction::And, items } if items.len() == 2));
            assert!(matches!(&items[2].kind, ExprKind::Ident(_)));
        }
        other => panic!("{other:?}"),
    }
    // same-line bullets are plain infix operators
    assert!(matches!(e("a /\\ b").kind, ExprKind::Infix { .. }));
    // a bullet list nested in an item with extra-indented infix continuation
    assert!(matches!(e("/\\ a\n   /\\ b\n/\\ c").kind, ExprKind::Junction { ref items, .. } if items.len() == 2));
}

#[test]
fn definitions_split_by_alignment() {
    let m = parse_module("---- MODULE M ----\nInit == /\\ a = 1\n        /\\ b = 2\nNext == Init\n====").unwrap();
    assert_eq!(m.units.len(), 2);
}

#[test]
fn quantifiers_and_sets() {
    assert_eq!(show("\\A x \\in S, y \\in T : x = y"), "\\A x \\in S, y \\in T : x = y");
    assert_eq!(show("\\E x, y \\in S : P(x, y)"), "\\E x, y \\in S : P(x, y)");
    assert_eq!(show("\\E x : x > 1"), "\\E x : x > 1");
    assert_eq!(show("\\E <<a, b>> \\in S : a = b"), "\\E <<a, b>> \\in S : a = b");
    assert!(matches!(e("{x \\in S : x > 1}").kind, ExprKind::SetFilter { .. }));
    assert!(matches!(e("{x * 2 : x \\in S}").kind, ExprKind::SetMap { .. }));
    assert!(matches!(e("{x \\in S, y}").kind, ExprKind::SetEnum(ref v) if v.len() == 2));
    assert!(matches!(e("{}").kind, ExprKind::SetEnum(ref v) if v.is_empty()));
    assert!(matches!(e("CHOOSE x \\in S : TRUE").kind, ExprKind::Choose { .. }));
}

#[test]
fn brackets() {
    assert!(matches!(e("[a |-> 1, b |-> 2]").kind, ExprKind::Record(ref v) if v.len() == 2));
    assert!(matches!(e("[a : S, b : T]").kind, ExprKind::RecordSet(_)));
    assert!(matches!(e("[x \\in S |-> x + 1]").kind, ExprKind::FnCons { .. }));
    assert!(matches!(e("[S -> T]").kind, ExprKind::FnSet { .. }));
    assert!(matches!(e("[Next]_vars").kind, ExprKind::BoxAction { .. }));
    assert!(matches!(e("<<Next>>_<<x, y>>").kind, ExprKind::AngleAction { .. }));
    assert_eq!(show("[f EXCEPT ![1] = 2, !.a[3, 4] = @ + 1]"), "[f EXCEPT ![1] = 2, !.a[3, 4] = @ + 1]");
    assert_eq!(show("f[x][y].z"), "f[x][y].z");
    assert_eq!(show("<<1, 2>>"), "<<1, 2>>");
    assert_eq!(show("<<>>"), "<<>>");
    assert!(matches!(e("[x \\in S]_v").kind, ExprKind::BoxAction { .. }));
}

#[test]
fn control_and_temporal() {
    assert!(matches!(e("CASE x = 1 -> 2 [] x = 2 -> 3 [] OTHER -> 4").kind, ExprKind::Case { ref arms } if arms.len() == 3));
    assert!(matches!(e("LET a == 1 b(x) == x IN a + b(2)").kind, ExprKind::Let { ref defs, .. } if defs.len() == 2));
    assert_eq!(show("WF_vars(Next) /\\ SF_<<a, b>>(A)"), "WF_vars(Next) /\\ SF_<<a, b>>(A)");
    assert_eq!(show("[](P => <>Q)"), "[](P => <>Q)");
    assert_eq!(show("A!B(1)!C"), "A!B(1)!C");
    assert_eq!(show("P ~> Q"), "P ~> Q");
    assert_eq!(show("UNCHANGED <<x, y>>"), "UNCHANGED <<x, y>>");
    assert_eq!(show("x' = x + 1"), "x' = x + 1");
    assert_eq!(show("1..10"), "1 .. 10");
    assert_eq!(show("\"a\\\"b\""), "\"a\\\"b\"");
    assert_eq!(show("\\hFF + \\b101 + 3.14"), "\\hFF + \\b101 + 3.14");
}

#[test]
fn error_positions() {
    let err = parse_module("---- MODULE M ----\nFoo == 1 +\n====").unwrap_err();
    assert_eq!((err.line, err.col), (3, 1));
    let err = parse_module("---- MODULE M ----\nFoo == (1\n====").unwrap_err();
    assert!(err.message.contains("`)`"), "{err}");
    let err = parse_module("---- MODULE M ----\nFoo == 1").unwrap_err();
    assert!(err.message.contains("===="), "{err}");
    assert!(parse_module("no module here").is_err());
}

#[test]
fn submodules() {
    let m = parse_module("---- MODULE A ----\n---- MODULE B ----\nX == 1\n====\nY == 2\n====").unwrap();
    assert!(matches!(&m.units[0].kind, UnitKind::Module(b) if b.name == "B"));
    assert_eq!(m.units.len(), 2);
}

// Behaviours established by differential testing against SANY (tla2tools).
#[test]
fn sany_differential_regressions() {
    // `\leadsto` is not an operator in SANY; `!!` is not associative.
    assert!(parse_expression("a \\leadsto b").is_err());
    assert!(fails("a !! b !! c").contains("precedence conflict"));
    assert!(parse_expression("a $ b $ c").is_ok());
    // SUBSET/UNION/DOMAIN: SANY <= 2.19 behaves as precedence 10-13 ...
    let old = |src: &str| parse_expression_with(src, Dialect::Sany2024);
    assert!(old("SUBSET x \\cup y").is_ok());
    assert!(old("DOMAIN x .. y").is_ok());
    assert!(old("SUBSET x ^ y").is_ok());
    for src in ["SUBSET x + y", "UNION x * y", "DOMAIN x - y", "SUBSET x !! y"] {
        assert!(old(src).is_err(), "{src}");
    }
    // ... current SANY uses the documented ranges (SUBSET/UNION 8-8, DOMAIN 9-9).
    for src in ["SUBSET x + y", "UNION x * y", "DOMAIN x - y", "SUBSET x .. y", "SUBSET x = y"] {
        assert!(parse_expression(src).is_ok(), "{src}");
    }
    for src in ["SUBSET x \\cup y", "UNION x \\ y", "DOMAIN x .. y", "DOMAIN x ... y"] {
        assert!(fails(src).contains("precedence conflict"), "{src}");
    }
    // unary minus cannot be the right operand of a tighter infix operator
    assert!(fails("x * - y").contains("precedence conflict"));
    assert!(fails("x ^ - y").contains("precedence conflict"));
    assert!(parse_expression("x + - y").is_ok());
    assert!(parse_expression("x = ~ y").is_ok());
}

// Second differential round against SANY: structure, lexical and module-level rules.
#[test]
fn sany_round2_regressions() {
    // quantifier bounds: all bounded or all unbounded; temporal quantifiers unbounded only
    assert!(parse_expression("\\E x \\in S, y : TRUE").is_err());
    assert!(parse_expression("\\EE x \\in S : TRUE").is_err());
    assert!(parse_expression("\\E x, y \\in S, z \\in T : TRUE").is_ok());
    // subscripts: set/record/application accepted, literals rejected, `[A]` and multi-action `<<A,B>>_v` accepted
    for ok in ["[A]_{x}", "[A]_[a |-> 1]", "<<A>>_f(x)", "<<A, B>>_x", "[A]", "WF_f(x)(A)"] {
        assert!(parse_expression(ok).is_ok(), "{ok}");
    }
    for bad in ["[A]_1", "[A]_\"s\"", "WF_x.a(A)", "WF_x A"] {
        assert!(parse_expression(bad).is_err(), "{bad}");
    }
    // CASE / LET
    assert!(parse_expression("CASE OTHER -> c").is_err());
    assert!(parse_expression("LET IN 1").is_err());
    assert!(parse_expression("LET LOCAL a == 1 IN a").is_ok());
    // qualified operator names, `::`, decimals written with blanks, no numeric fields
    for ok in ["A!+", "A!:", "A!1", "x :: y", "1 . 2"] {
        assert!(parse_expression(ok).is_ok(), "{ok}");
    }
    for bad in ["x.3", "(1).3", "1.2.3"] {
        assert!(parse_expression(bad).is_err(), "{bad}");
    }
    // `%` is not associative, `%%` is
    assert!(parse_expression("a % b % c").is_err());
    assert!(parse_expression("a %% b %% c").is_ok());
    // an empty junction item (next token at/left of the bullet column) is an error
    assert!(parse_expression("/\\ x\n/\\\n/\\ y").is_err());
}

#[test]
fn sany_round2_units() {
    let ok = |body: &str| parse_module(&format!("---- MODULE M ----\n{body}\n====")).is_ok();
    // prefix operators: `-` must be written `-.`; keyword operators may be (re)defined
    assert!(!ok("-a == 1") && ok("-. a == 1") && ok("ENABLED a == 1") && ok("DOMAIN a == 1"));
    assert!(ok("CONSTANT ENABLED _") && !ok("CONSTANT - _"));
    assert!(ok("F(_ + _) == 1"));
    assert!(ok("THEOREM x PROOF OBVIOUS") && ok("THEOREM x BY DEF y") && ok("THEOREM x OMITTED"));
    assert!(ok("INSTANCE M WITH + <- -"));
}

#[test]
fn structured_proofs_match_sany() {
    let ok = |body: &str| parse_module(&format!("---- MODULE M ----\n{body}\n====")).is_ok();
    // accepted by SANY
    for good in [
        "THEOREM x <1>1. QED",
        "THEOREM x <1> QED",
        "THEOREM x <1>a. QED",
        "THEOREM x PROOF <1>1. QED",
        "THEOREM x <1>1. y OBVIOUS <1>2. QED BY <1>1",
        "THEOREM x <1>1. y <2>1. z OBVIOUS <2>2. QED OBVIOUS <1>2. QED",
        "THEOREM x <1>1. SUFFICES ASSUME NEW c \\in S, a PROVE b <1>2. QED",
        "THEOREM x <1>1. PICK a, b \\in S : y <1>2. QED",
        "THEOREM x <1>1. TAKE a \\in S <1>2. QED",
        "THEOREM x <1>1. DEFINE a == 1 b(p) == p <1>2. QED",
        "THEOREM x <1>1. USE ONLY y DEF z <1>2. QED",
        "THEOREM x <*>1. y <*>2. QED",
        "THEOREM x BY",
        "THEOREM x BY ONLY y DEF z, +",
        "THEOREM ASSUME NEW STATE c, NEW F(_), x PROVE y",
        "USE x DEF y",
        "HIDE DEF y",
        "USE",
    ] {
        assert!(ok(good), "{good}");
    }
    // rejected by SANY
    for bad in [
        "THEOREM x <1>1. y",                           // no QED
        "THEOREM x <1>1. QED <1>2. QED",               // step after QED
        "THEOREM x <1>1. y <2>1. z OBVIOUS <1>2. QED", // nested proof lacks QED
        "THEOREM x BY <1>1",                           // step reference outside a proof
        "THEOREM x BY DEF",
        "THEOREM x BY y,",
        "THEOREM x PROOF",
        "THEOREM x <1>1. HAVE y OMITTED <1>2. QED",    // HAVE cannot have a proof
        "THEOREM x <1>1. USE y BY z <1>2. QED",
        "USE ONLY x",
        "LOCAL USE x",
        "ASSUME x PROVE y",
        "THEOREM ASSUME x",
        "PROOF == 1",
        "QED == 1",
    ] {
        assert!(!ok(bad), "{bad}");
    }
    // LAMBDA only as an operator argument
    assert!(parse_expression("F(LAMBDA a, b : a + b, 2)").is_ok());
    assert!(parse_expression("LAMBDA a : a").is_err());
    assert!(parse_expression("(LAMBDA a : a)").is_err());
}

// ---- Behaviour verified against SANY built from the current tlaplus/tlaplus sources ----

#[test]
fn labels_follow_sany() {
    for ok in ["x :: y", "x :: y :: z", "a + b :: c * d", "f(a, b) :: x"] {
        assert!(parse_expression(ok).is_ok(), "{ok}");
    }
    // not an identifier / `Op(ids)`, or removing the label would change the parse
    for bad in ["2 :: x", "a * b :: c + d", "f(1) :: x", "(a) :: x", "a.b :: x", "x' :: y", "a \\X b :: c + d"] {
        assert!(parse_expression(bad).is_err(), "{bad}");
    }
}

#[test]
fn postfix_tails_operator_values_and_selectors() {
    for ok in [
        "x'[1]", "x'.f", "x'[1].g'",                                   // application/selection after a prime
        "F(R, Zero, +)", "F(-, *)", "F(~, 1)", "F(ENABLED, 1)", "F(DOMAIN, 1)", // operator symbols as arguments
        "A!(x)", "Op(p)!2!3!(q)'", "A!<<", "A!@", "A!+(a, b)!Bar(x)",     // sub-expression selectors
        "+", "x + +", "{+}", "IF + THEN 1 ELSE 2", "-.",                  // an infix/postfix operator as a value
    ] {
        assert!(parse_expression(ok).is_ok(), "{ok}");
    }
    for bad in ["-", "~", "[]", "ENABLED", "\\wr 1", "a \\wr b \\wr c", "a \\wr b ^^ c"] {
        assert!(parse_expression(bad).is_err(), "{bad}");
    }
    assert!(parse_expression("a $ b ^^ c").is_ok());
}

#[test]
fn proof_levels_follow_sany() {
    let ok = |body: &str| parse_module(&format!("---- MODULE M ----\n{body}\n====")).is_ok();
    for good in [
        "THEOREM x <1>1. y <*>2. QED",
        "THEOREM x <*>1. y <*>2. QED",
        "THEOREM x <+>1. y <*>2. QED",
        "THEOREM x <1>1. y <+>1. QED <1>2. QED",
        "THEOREM x <1>1. y <1>2. QED BY <1>1",
        "THEOREM x <1>1. y <1>2. QED BY <*>1",
        "THEOREM x <1>1. y <1>2. z <=> <1>1 <1>3. QED", // step number as an expression
        "THEOREM x <1>1. y <1>2. P(b) == 1 <1>3. QED",  // definition step without DEFINE
        "THEOREM x <1>1. INSTANCE M <1>2. QED",
        "THEOREM x <2>1. y <2>2. QED",
        "THEOREM x <1>1. y <3>1. QED <1>2. QED",
        "I == INSTANCE M WITH K <- LAMBDA s, l : TRUE, c <- 1",
    ] {
        assert!(ok(good), "{good}");
    }
    for bad in [
        "THEOREM x <*>1. y <1>2. QED",
        "THEOREM x <1>1. y <+>2. QED",
        "THEOREM x <+>1. y <+>2. QED",
        "THEOREM x <1>1. y <2>1. z OBVIOUS <*> QED",
        "THEOREM x <1>1. y <1>2. QED BY <+>1",
        "THEOREM x <1>1. y <2>2. QED",
    ] {
        assert!(!ok(bad), "{bad}");
    }
}

#[test]
fn unicode_operators_depend_on_dialect() {
    for ok in ["x ∧ y", "¬ x", "x ≤ y", "x ⊕ y ⊕ z", "□ x"] {
        assert!(parse_expression(ok).is_ok(), "{ok}");
        assert!(parse_expression_with(ok, Dialect::Sany2024).is_err(), "{ok} (2.19)");
    }
}

#[test]
fn junction_lists_use_eight_column_tab_stops() {
    let items = |body: &str| {
        let m = parse_module(&format!("---- MODULE M ----\nA ==\n{body}\n====")).unwrap();
        let UnitKind::OpDef { def, .. } = &m.units[0].kind else { panic!() };
        let ExprKind::Junction { items, .. } = &def.body.kind else { panic!("{:?}", def.body) };
        items.len()
    };
    // a tab and eight spaces are the same indentation
    assert_eq!(items("\t/\\ TRUE\n        /\\ TRUE"), 2);
    assert_eq!(items("  \t/\\ TRUE\n\t/\\ TRUE"), 2);
    // the continuation is one character in, but to the right of the bullet
    assert_eq!(items("    /\\ 1 =\n\t1\n    /\\ TRUE"), 2);
    // spans still count characters
    let m = parse_module("---- MODULE M ----\n\tA == 1\n====").unwrap();
    assert_eq!(m.units[0].span.start.col, 2);
}

#[test]
fn operators_as_instance_substitutions() {
    let value = |text: &str| {
        let m = parse_module(&format!("---- MODULE M ----\nINSTANCE I WITH F <- {text}\n====")).unwrap();
        let UnitKind::Instance { inst, .. } = &m.units[0].kind else { panic!() };
        (inst.subs[0].1.to_string(), m.units.len())
    };
    assert_eq!(value("[]"), ("[]".into(), 1));
    assert_eq!(value("UNCHANGED\nTHEOREM TRUE"), ("UNCHANGED".into(), 2));
    assert_eq!(value("SUBSET\nx(a) == 1"), ("SUBSET".into(), 2));
    assert_eq!(value("-\nx == 1"), ("-".into(), 2));
    assert_eq!(value("SUBSET S").1, 1);
    assert_eq!(value("SUBSET S").0, "SUBSET S");
}

/// A module with these units, which must survive printing and parsing again.
fn units(body: &str) -> Vec<Unit> {
    let parse = |src: &str| parse_module(src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    let m = parse(&format!("---- MODULE M ----\n{body}\n===="));
    assert_eq!(parse(&m.to_string()), m);
    m.units
}

fn rejects(body: &str) {
    assert!(parse_module(&format!("---- MODULE M ----\n{body}\n====")).is_err(), "{body}");
}

#[test]
fn quantifier_and_punctuation_synonyms() {
    assert_eq!(e("\\forall x \\in S : \\exists y : x = y"), e("\\A x \\in S : \\E y : x = y"));
    assert_eq!(e("∀ x ∈ S : ∃ y : x = y"), e("\\A x \\in S : \\E y : x = y"));
    assert_eq!(e("[x ∈ S ↦ ⟨x, 1⟩]"), e("[x \\in S |-> <<x, 1>>]"));
    assert_eq!(e("⟨x' = 1⟩_⟨x, y⟩"), e("<<x' = 1>>_<<x, y>>"));
    assert_eq!(units("A ≜ [S → T]\nI ≜ INSTANCE N WITH x ← 1"), units("A == [S -> T]\nI == INSTANCE N WITH x <- 1"));
    assert_eq!(e("ℕ \\cup S").to_string(), "ℕ \\cup S");
    assert!(parse_module_with("---- MODULE M ----\nA ≜ 1\n====", Dialect::Sany2024).is_err());
}

#[test]
fn operators_applied_like_names() {
    assert_eq!(show("+(4, 6)"), "+(4, 6)");
    assert_eq!(show("1 * -.(4)"), "1 * -.(4)");
    assert_eq!(show("I!+(1, 2) = I!-.(3)"), "I!+(1, 2) = I!-.(3)");
    assert_eq!(show("Op!+(1, 2)!<<!lab(3)!(4)!@"), "Op!+(1, 2)!<<!lab(3)!(4)!@");
    assert_eq!(show("- -.(4)"), "- -.(4)");
    fails("-(4, 6)");
    fails("F!1(2)"); // a position takes no arguments
    fails("F!1.2");
    fails("F(\\X)");
    fails("lab(+) :: 1");
}

#[test]
fn keywords_as_field_names() {
    assert_eq!(show("r.THEN.SF_"), "r.THEN.SF_");
    assert_eq!(show("[r EXCEPT !.NEW = 0]"), "[r EXCEPT !.NEW = 0]");
    assert_eq!(show("[THEN |-> 1, a |-> 2]"), "[THEN |-> 1, a |-> 2]");
    // like SANY, only in these places
    fails("[a |-> 1, THEN |-> 2]");
    fails("[THEN : S]");
}

#[test]
fn step_numbers_with_selectors() {
    units("THEOREM TRUE\n<1>1 TRUE\n<1>2 ASSUME <1>1!1!(x) PROVE <1>1!2 + 1\n<1>3 QED BY <1>1!2, <1>2!1!<< /\\ TRUE, <1>1");
}

#[test]
fn definitions_without_define() {
    let u = units("THEOREM TRUE\n<1> A == 1\n  f[x \\in S] == x\n  a \\prec b == a\n<1> QED");
    let UnitKind::Theorem { proof: Some(Proof::Steps(steps)), .. } = &u[0].kind else { panic!() };
    assert!(matches!(&steps[0].kind, StepKind::Define(defs) if defs.len() == 3));
}

#[test]
fn modules_in_by_and_use() {
    let u = units("USE MODULE N, TRUE DEF MODULE K, A\nTHEOREM TRUE BY MODULE N DEFS MODULE K");
    let UnitKind::Use { clause, .. } = &u[0].kind else { panic!() };
    let names = |v: &[Name]| v.iter().map(|n| n.text.clone()).collect::<Vec<_>>();
    assert_eq!((names(&clause.fact_modules), names(&clause.def_modules)), (vec!["N".to_string()], vec!["K".to_string()]));
    assert_eq!((clause.facts.len(), names(&clause.defs)), (1, vec!["A".to_string()]));
    rejects("USE MODULE NEW");
}

#[test]
fn operators_declared_in_assume() {
    units("THEOREM ASSUME NEW STATE _+_, ACTION -._, NEW _^#, NEW F(_, _), NEW x \\in S, VARIABLE v PROVE TRUE");
    rejects("THEOREM ASSUME NEW F(_) \\in S PROVE TRUE");
    rejects("THEOREM ASSUME NEW STATE x \\in S PROVE TRUE");
    rejects("THEOREM ASSUME VARIABLE F(_) PROVE TRUE");
}
