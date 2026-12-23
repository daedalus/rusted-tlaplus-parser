//! Labels and subexpression selectors. The expected codes are SANY's.
use rusted_tlaplus_parser::*;

fn load(body: &str) -> Spec {
    let src = format!("---- MODULE M ----\nEXTENDS Integers\n{body}\n====\n");
    Loader::new().load_source(&src).unwrap_or_else(|d| panic!("{d:?}\n{src}"))
}

fn codes(body: &str) -> Vec<Code> {
    resolve(&load(body)).diagnostics.iter().map(|d| d.code).collect()
}

/// Checks the name after `==` in the last definition: the text it selects, or the error.
fn select(body: &str) -> Result<String, Code> {
    let spec = load(body);
    let names = resolve(&spec);
    if let Some(d) = names.diagnostics.first() {
        return Err(d.code);
    }
    let UnitKind::OpDef { def, .. } = &spec.root().module.units.last().unwrap().kind else { panic!() };
    let at = names.selected_at(spec.files.len() - 1, def.body.span).expect("a selected expression");
    Ok(at.span.text(&spec.files[at.file].text).to_string())
}

#[test]
fn label_parameters() {
    assert_eq!(codes("A(p) == \\A x, y \\in {} : lab(y, x) :: x = p"), []);
    assert_eq!(codes("A == \\A x \\in {} : lab :: TRUE"), [Code::LabelMissingParameter]);
    assert_eq!(codes("A == \\A x \\in {} : lab(x, x) :: TRUE"), [Code::LabelRepeatedParameter]);
    // the operator's own parameters are given with the operator: `A(1)!lab`
    assert_eq!(codes("A(p) == lab(p) :: p"), [Code::LabelExtraParameter]);
    assert_eq!(codes("A == lab(q) :: 1"), [Code::LabelExtraParameter]);
    assert_eq!(codes("A == lab(q) :: 1\nB == A!lab(1)"), [Code::LabelExtraParameter]); // reported once
    // only variables bound since the enclosing label or definition count
    assert_eq!(codes("A == \\A x \\in {} : la(x) :: \\E y : lb(y) :: x = y"), []);
    assert_eq!(codes("A == \\A x \\in {} : LET g == lab :: x IN g"), []);
    assert_eq!(codes("f[x \\in {}] == lab(x) :: x"), []);
    assert_eq!(codes("A == {lab :: x : x \\in {}}"), [Code::LabelMissingParameter]);
    // a domain is outside the scope of the variable
    assert_eq!(codes("A == \\A x \\in {lab :: 1} : TRUE"), []);
}

#[test]
fn where_labels_may_be() {
    assert_eq!(codes("A == {lab :: 1, lab :: 2}"), [Code::DuplicateLabel]);
    assert_eq!(codes("A == la :: {lab :: 1, lb :: lab :: 2}"), []);
    assert_eq!(codes("ASSUME lab :: TRUE"), [Code::LabelOutsideDefinition]);
    assert_eq!(codes("ASSUME a == lab :: TRUE"), []);
    assert_eq!(codes("THEOREM lab :: TRUE"), [Code::LabelOutsideDefinition]);
    assert_eq!(codes("THEOREM T == TRUE\n<1>1 lab :: TRUE\n<1> QED"), []);
    assert_eq!(codes("THEOREM T == TRUE\n<1> lab :: TRUE\n<1> QED"), [Code::LabelOutsideDefinition]);
    assert_eq!(codes("A == [{} EXCEPT ![1] = lab :: 0]"), [Code::LabelInExcept]);
    assert_eq!(codes("THEOREM T == ASSUME NEW x, lab :: TRUE PROVE TRUE"), []);
    assert_eq!(
        codes("THEOREM T == ASSUME ASSUME NEW x, lab :: TRUE PROVE TRUE PROVE TRUE"),
        [Code::LabelUnderNestedNew]
    );
}

#[test]
fn selecting_labels() {
    let a = "A(p) == \\A x \\in {} : lab(x) ::\n  /\\ x = p\n  /\\ low :: p > 1\n";
    let b = |s: &str| select(&format!("{a}B == {s}"));
    assert_eq!(b("A(1)!lab(2)!low").unwrap(), "p > 1");
    assert_eq!(b("A(1)!lab(2)!1").unwrap(), "x = p");
    assert_eq!(b("A(1)!lab"), Err(Code::LabelArgumentCount));
    assert_eq!(b("A(1)!low"), Err(Code::NoSuchLabel));
    assert_eq!(b("A!lab(2)"), Err(Code::WrongArgumentCount));
    assert_eq!(b("A(1)!lab(z)"), Err(Code::UndefinedSymbol));
}

#[test]
fn selecting_operands() {
    let pick = |a: &str, s: &str| select(&format!("A == {a}\nB == A{s}"));
    assert_eq!(pick("1 + (2 * 3)", "!2!<<").unwrap(), "2");
    assert_eq!(pick("1 + 2", "!3"), Err(Code::InvalidSelector));
    assert_eq!(pick("<<1, 2, 3>>", "!>>"), Err(Code::InvalidSelector)); // only for two operands
    assert_eq!(pick("{1} \\X {2} \\X {3}", "!3").unwrap(), "{3}");
    assert_eq!(pick("\\A x \\in {4} : x = 1", "!1").unwrap(), "{4}");
    assert_eq!(pick("\\A x \\in {4} : x = 1", "!(5)").unwrap(), "x = 1");
    assert_eq!(pick("\\A x \\in {4} : x = 1", "!(5, 6)"), Err(Code::InvalidSelector));
    assert_eq!(pick("\\A x \\in {4} : x = 1", "!@"), Err(Code::SelectorArgumentCount));
    assert_eq!(pick("CASE TRUE -> 1 [] OTHER -> 2", "!2!2").unwrap(), "2");
    assert_eq!(pick("CASE TRUE -> 1 [] OTHER -> 2", "!2!1"), Err(Code::InvalidSelector));
    assert_eq!(pick("CASE TRUE -> 1 [] OTHER -> 2", "!2"), Err(Code::InvalidSelector));
    assert_eq!(pick("[a |-> 7, b |-> 8]", "!2").unwrap(), "8");
    assert_eq!(pick("LET g(x) == x + 1 IN g(2)", "!:!g(3)!1").unwrap(), "x");
    assert_eq!(pick("LET g(x) == x + 1 IN g(2)", "!1!1").unwrap(), "2");
    assert_eq!(pick("LET g(x) == x + 1 IN g(2)", "!g(3)"), Err(Code::NoSuchLabel));
    assert_eq!(pick("TRUE", "!:").unwrap(), "TRUE");
    // through another selection
    assert_eq!(select("A == 1 + 2\nB == A!2\nC == B!1").unwrap(), "2");
    assert_eq!(codes("RECURSIVE A(_)\nA(x) == A(x)!1"), [Code::InvalidSelector]);
}

#[test]
fn selecting_operators() {
    let f = "F(G(_)) == G(1)\nA == \\A x \\in {} : lab(x) :: x\n";
    assert_eq!(codes(&format!("{f}B == F(A!@) + F(A!lab)")), []);
    assert_eq!(codes(&format!("{f}B == F(A!1)")), [Code::OperatorArgumentArity]);
    assert_eq!(codes(&format!("{f}B == F(LAMBDA y : y)\nC == F(B!1) + B!1!(2)")), []);
    assert_eq!(codes(&format!("{f}B == F(LAMBDA y : y)\nC == B!1")), [Code::InvalidSelector]);
    assert_eq!(codes("A == LET g == 1 IN g\nUSE DEF A!:!g"), []);
    assert_eq!(codes("A == LET g == 1 IN g\nUSE DEF A!1"), [Code::UndefinedSymbol]);
}

#[test]
fn selecting_through_instances() {
    let n = "---- MODULE N ----\nCONSTANT c\nA(p) == lab :: p + c\n====\nI(k) == INSTANCE N WITH c <- k\n";
    assert_eq!(select(&format!("{n}B == I(1)!A(2)!lab!2")).unwrap(), "c");
    assert_eq!(select(&format!("{n}B == I(1)!A(2)!no")), Err(Code::NoSuchLabel));
}

#[test]
fn selecting_from_assume_prove() {
    let t = |rest: &str| codes(&format!("THEOREM T == ASSUME NEW x, lab :: x > 1 PROVE x > 0\n{rest}"));
    // the clauses that may mention `x` can be used only where `x` is visible
    assert_eq!(t("<1> QED BY T!2, T!lab, T!3"), []);
    assert_eq!(t("A == T!2"), [Code::InvalidSelector]);
    assert_eq!(t("A == T!lab"), [Code::InvalidSelector]);
    assert_eq!(t("A == T!1"), [Code::InvalidSelector]); // NEW is not an expression
    let s = |rest: &str| codes(&format!("THEOREM T == TRUE\n<1>1 SUFFICES ASSUME NEW x, x > 1 PROVE TRUE\n{rest}"));
    assert_eq!(s("OBVIOUS\n<1>2 <1>1!1!2\n<1> QED"), []);
    assert_eq!(s("  BY <1>1!1!2\n<1> QED"), [Code::InvalidSelector]);
    assert_eq!(codes("THEOREM T == ASSUME lab :: ASSUME TRUE PROVE TRUE PROVE TRUE\nUSE T!lab\nA == T!lab"), [
        Code::AssumeProveAsExpression
    ]);
}

#[test]
fn modules_as_facts() {
    assert_eq!(codes("USE MODULE Integers, MODULE M DEF MODULE Naturals"), []);
    assert_eq!(codes("USE MODULE Elsewhere"), [Code::ModuleNotImported]);
}
