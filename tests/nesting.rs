//! Deeply nested input must not overflow the stack. Tests run on threads with 2 MiB of it.
use rusted_tlaplus_parser::*;

fn shapes(n: usize) -> Vec<(&'static str, String)> {
    let around = |open: &str, close: &str| format!("A == {}TRUE{}", open.repeat(n), close.repeat(n));
    let numbered = |f: fn(usize) -> String| format!("A == {}TRUE", (0..n).map(f).collect::<String>());
    vec![
        ("parentheses", around("(", ")")),
        ("sets", around("{", "}")),
        ("tuples", around("<<", ">>")),
        ("arguments", around("F(", ")")),
        ("selectors", around("F!(", ")")),
        ("prefix", around("~", "")),
        ("sum", around("", " + 1")),
        ("product", around("", " \\X {}")),
        ("application", around("f", "[1]")),
        ("fields", around("f", ".a")),
        ("if", around("IF TRUE THEN 1 ELSE ", "")),
        ("case", around("CASE TRUE -> ", "")),
        ("except", around("[f EXCEPT ![1] = ", "]")),
        ("subscripts", around("WF_<<", ">>(TRUE)")),
        ("quantifiers", numbered(|i| format!("\\A x{i} \\in {{}} : "))),
        ("let", numbered(|i| format!("LET x{i} == 1 IN "))),
        ("junctions", numbered(|i| format!("\n{}/\\ ", " ".repeat(i)))),
        ("assumptions", format!("THEOREM {}TRUE{}", "ASSUME ".repeat(n), " PROVE TRUE".repeat(n))),
        ("modules", (0..n).map(|i| format!("---- MODULE N{i} ----\n")).collect::<String>() + &"====\n".repeat(n)),
    ]
}

fn module(text: &str) -> String {
    format!("---- MODULE M ----\nEXTENDS Integers\nF(a) == a\nf == 1\n{text}\n====")
}

fn every_pass(name: &str, text: &str) {
    let spec = Loader::new().load_source(&module(text)).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    let names = resolve(&spec);
    check_levels(&spec, &names);
    let tree = &spec.root().module;
    assert!(tree.clone() == *tree, "{name}");
    assert!(format!("{tree:?}").len() > MAX_NESTING, "{name}");
    // Printing adds parentheses around nested junction lists.
    if name != "junctions" {
        let printed = parse_module(&tree.to_string()).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert!(printed == *tree, "{name}");
    }
}

#[test]
fn every_pass_handles_deep_nesting() {
    std::thread::scope(|scope| {
        for (name, text) in shapes(MAX_NESTING - 20) {
            let thread = std::thread::Builder::new().stack_size(2 << 20);
            thread.spawn_scoped(scope, move || every_pass(name, &text)).unwrap();
        }
    });
}

#[test]
fn deeper_nesting_is_an_error() {
    for (name, text) in shapes(2 * MAX_NESTING).into_iter().filter(|(name, _)| *name != "junctions") {
        let error = parse_module(&module(&text)).expect_err(name);
        assert_eq!(error.message, format!("nested more than {MAX_NESTING} levels deep"), "{name}");
    }
    let error = parse_expression(&"(".repeat(MAX_NESTING + 1)).unwrap_err();
    assert_eq!((error.line, error.col), (1, MAX_NESTING + 1));
}

#[test]
fn long_lists_are_not_nested() {
    let n = 2 * MAX_NESTING;
    let list = "/\\ (1 + 1)\n".repeat(n);
    assert!(parse_expression(&list).is_ok());
    assert!(parse_expression(&format!("{{{}1}}", "f[1][1], ".repeat(n))).is_ok());
    let definitions: String = (1..n).map(|i| format!("d{i} == d{}\n", i - 1)).collect();
    let spec = Loader::new().load_source(&module(&format!("d0 == 1\n{definitions}"))).unwrap();
    let names = resolve(&spec);
    assert!(!names.has_errors() && check_levels(&spec, &names).diagnostics.is_empty());
}

#[test]
fn a_long_chain_of_imports() {
    let link = |i: usize| format!("---- MODULE C{i} ----\nEXTENDS C{}\n====", i + 1);
    let loader = (1..1000).fold(Loader::new(), |l, i| l.module_source(format!("C{i}"), link(i)));
    let spec = loader.module_source("C1000", "---- MODULE C1000 ----\n====").load_source(&link(0)).unwrap();
    assert_eq!(spec.files.len(), 1001);
}

#[test]
fn debug_output_is_as_derived() {
    let e = parse_expression("(a)").unwrap();
    assert_eq!(format!("{e:?}"), "Expr { kind: Paren(Expr { kind: Ident(\"a\"), span: 1:2-1:3 }), span: 1:1-1:4 }");
    assert_eq!(
        format!("{e:#?}"),
        "Expr {\n    kind: Paren(\n        Expr {\n            kind: Ident(\n                \"a\",\n            ),\n            \
         span: 1:2-1:3,\n        },\n    ),\n    span: 1:1-1:4,\n}"
    );
    // Also where the output is put together from several stacks.
    let deep = parse_expression(&format!("{}a{}", "(".repeat(100), ")".repeat(100))).unwrap();
    let text = format!("{deep:#?}");
    let innermost = text.lines().find(|l| l.contains("Ident(")).unwrap();
    assert_eq!(innermost.find("kind"), Some(4 + 100 * 8));
}

#[test]
fn indented_debug_output_is_fast() {
    let n = 1000;
    let deep = parse_expression(&format!("{}a{}", "(".repeat(n), ")".repeat(n))).unwrap();
    let text = format!("{deep:#?}");
    // Two opening lines and three closing ones for each pair of parentheses, and 6 for `a`.
    assert_eq!(text.lines().count(), 5 * n + 6);
}
