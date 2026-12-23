use rusted_tlaplus_parser::*;

fn load(src: &str) -> Spec {
    Loader::new().load_source(src).unwrap_or_else(|d| panic!("{d:?}\n{src}"))
}

fn module(body: &str) -> String {
    format!("---- MODULE M ----\n{body}\n====\n")
}

fn codes(body: &str) -> Vec<Code> {
    let errors = resolve(&load(&module(body))).diagnostics;
    errors.iter().filter(|d| d.is_error()).map(|d| d.code).collect()
}

/// Finds the `n`th occurrence of `text` in the root file and returns what it refers to.
fn target(spec: &Spec, r: &Resolution, text: &str, n: usize) -> Option<Symbol> {
    struct Find<'a>(&'a str, &'a str, Vec<Span>);
    impl visit::Visit for Find<'_> {
        fn visit_expr(&mut self, e: &Expr) {
            if e.span.text(self.0) == self.1 {
                self.2.push(e.span);
            }
            visit::walk_expr(self, e);
        }
    }
    let mut f = Find(&spec.root().text, text, vec![]);
    spec.root().module.units.iter().for_each(|u| visit::Visit::visit_unit(&mut f, u));
    r.symbol_at(spec.files.len() - 1, f.2[n]).map(|id| r.symbol(id).clone())
}

#[test]
fn links_uses_to_declarations() {
    let src = module("EXTENDS Naturals\nVARIABLE x\nF(y) == y + x\nG == F(x)\nH == \\E y \\in {1} : y = x");
    let spec = load(&src);
    let r = resolve(&spec);
    assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
    let line = |s: &Symbol| s.declared.unwrap().span.start.line;

    let x = target(&spec, &r, "x", 0).unwrap();
    assert_eq!((x.kind, line(&x)), (SymbolKind::Variable, 3));
    let param = target(&spec, &r, "y", 0).unwrap();
    assert_eq!((param.kind, line(&param)), (SymbolKind::Param, 4));
    let bound = target(&spec, &r, "y", 1).unwrap();
    assert_eq!((bound.kind, line(&bound)), (SymbolKind::Param, 6));
    let f = target(&spec, &r, "F(x)", 0).unwrap();
    assert_eq!((f.name.as_str(), f.kind, f.params.len()), ("F", SymbolKind::Operator, 1));
    let plus = target(&spec, &r, "y + x", 0).unwrap();
    assert_eq!(spec.files[plus.declared.unwrap().file].path, "<Naturals>");
    assert_eq!(target(&spec, &r, "y = x", 0).unwrap().kind, SymbolKind::Builtin);
}

#[test]
fn undefined_and_redefined() {
    assert_eq!(codes("a == b"), [Code::UndefinedSymbol]);
    assert_eq!(codes("a == b\nb == 1"), [Code::UndefinedSymbol]);
    assert_eq!(codes("a == 1 + 1"), [Code::UndefinedSymbol]);
    assert_eq!(codes("a == 1\na == 2"), [Code::SymbolRedefined]);
    assert_eq!(codes("a == 1\nb(a) == a"), [Code::SymbolRedefined]);
    assert_eq!(codes("a == \\A x \\in {} : \\E x \\in {} : TRUE"), [Code::SymbolRedefined]);
    assert_eq!(codes("x \\cup y == 1"), [Code::BuiltinRedefined]);
    assert_eq!(codes("a == \\A x \\in {}, y \\in x : TRUE"), [Code::UndefinedSymbol]);
    // spellings of one operator are one name
    assert_eq!(codes("EXTENDS Naturals\na == 1 =< 2 /\\ 1 \\leq 2 /\\ ~(1 <= 2)"), []);
    // names may start with a digit
    assert_eq!(codes("1aMessage == {}\nb == 1aMessage"), []);
}

#[test]
fn arity() {
    assert_eq!(codes("F(x) == x\na == F"), [Code::WrongArgumentCount]);
    assert_eq!(codes("F(x) == x\na == F(1, 2)"), [Code::WrongArgumentCount]);
    assert_eq!(codes("F(G(_)) == G(1)\nI(x) == x\na == F(I) \\/ F(LAMBDA y : y)"), []);
    assert_eq!(codes("F(G(_)) == G(1)\na == F(1)"), [Code::OperatorRequired]);
    assert_eq!(codes("F(G(_)) == G(1)\na == F(=)"), [Code::OperatorArgumentArity]);
    assert_eq!(codes("F(G(_)) == G(1)\na == F(F)"), [Code::OperatorArgumentArity]);
    assert_eq!(codes("F(G(_)) == G(1)\na == F(LAMBDA x, y : x)"), [Code::LambdaArity]);
    assert_eq!(codes("F(x) == x\na == F(LAMBDA y : y)"), [Code::LambdaAsExpression]);
    assert_eq!(codes("f[x \\in {}, y \\in {}] == x\na == f[1, 2, 3]"), [Code::FunctionArgumentCount]);
}

#[test]
fn recursion() {
    assert_eq!(codes("RECURSIVE F(_)\nF(x) == F(x)"), []);
    assert_eq!(codes("F(x) == F(x)"), [Code::UndefinedSymbol]);
    assert_eq!(codes("f[x \\in {}] == f[x]"), []);
    assert_eq!(codes("f[x \\in f] == x"), [Code::UndefinedSymbol]);
    assert_eq!(codes("RECURSIVE F(_)"), [Code::RecursiveUndefined]);
    assert_eq!(codes("RECURSIVE F(_)\nF == 1"), [Code::RecursiveArity]);
    assert_eq!(codes("RECURSIVE F\nVARIABLE x\nF == 1"), [Code::IllegalInRecursiveSection]);
    assert_eq!(codes("RECURSIVE F\na == LET F == 1 IN F\nF == 1"), [Code::RecursiveWrongLevel]);
}

const INNER: &str = "---- MODULE Inner ----\nCONSTANT c, G(_)\nVARIABLE v\nd == G(c) = v\nLOCAL e == 1\n====\n";

#[test]
fn instances() {
    let with = |s: &str| codes(&format!("{INNER}{s}"));
    assert_eq!(with("I == INSTANCE Inner WITH c <- 1, v <- 2, G <- LAMBDA x : x\na == I!d"), []);
    assert_eq!(with("I(c, v) == INSTANCE Inner WITH G <- LAMBDA x : x\na == I(1, 2)!d"), []);
    assert_eq!(with("I(c, v) == INSTANCE Inner WITH G <- LAMBDA x : x\na == I(1)!d"), [Code::WrongArgumentCount]);
    assert_eq!(with("INSTANCE Inner WITH c <- 1, v <- 2, G <- LAMBDA x : x\na == d"), []);
    assert_eq!(with("CONSTANT c, G(_)\nINSTANCE Inner"), [Code::MissingSubstitution]);
    assert_eq!(with("CONSTANT v, c, G(_, _)\nINSTANCE Inner"), [Code::SubstitutionArity]);
    assert_eq!(with("CONSTANT v, c, G(_)\nINSTANCE Inner WITH d <- 1"), [Code::IllegalSubstitutionTarget]);
    assert_eq!(with("CONSTANT v, c, G(_)\nINSTANCE Inner WITH v <- 1, v <- 1"), [Code::DuplicateSubstitution]);
    assert_eq!(with("CONSTANT v, c, G(_)\nI == INSTANCE Inner\na == I"), [Code::IncompleteName]);
    assert_eq!(with("CONSTANT v, c, G(_)\nI == INSTANCE Inner\na == I!e"), [Code::UndefinedSymbol]);
}

#[test]
fn instance_details_are_recorded() {
    let src = module(&format!("{INNER}CONSTANT v, G(_)\nI == INSTANCE Inner WITH c <- 1\na == I!d"));
    let spec = load(&src);
    let r = resolve(&spec);
    assert!(r.diagnostics.is_empty(), "{:?}", r.diagnostics);
    let d = target(&spec, &r, "I!d", 0).unwrap();
    assert_eq!(r.symbol(d.instance_of.unwrap()).declared.unwrap().span.start.line, 5);
    let subs = r.substitutions(0, d.declared.unwrap().span).unwrap();
    let shown: Vec<(&str, bool)> =
        subs.iter().map(|(s, how)| (r.symbol(*s).name.as_str(), matches!(how, Substitution::Explicit(0)))).collect();
    assert_eq!(shown, [("c", true), ("G", false), ("v", false)]);
}

#[test]
fn extends_conflicts() {
    let spec = |b: &str| {
        let l = Loader::new()
            .module_source("A", "---- MODULE A ----\nx == 1\nLOCAL z == 1\n====")
            .module_source("B", b);
        resolve(&l.load_source("---- MODULE M ----\nEXTENDS A, B\nz == x\n====").unwrap()).diagnostics
    };
    let codes = |d: Vec<Diagnostic>| d.into_iter().map(|d| d.code).collect::<Vec<_>>();
    assert_eq!(codes(spec("---- MODULE B ----\nEXTENDS A\n====")), []);
    assert_eq!(codes(spec("---- MODULE B ----\nx == 1\n====")), [Code::AmbiguousName]);
    assert_eq!(codes(spec("---- MODULE B ----\nVARIABLE x\n====")), [Code::ExtendsConflict]);
}

#[test]
fn proofs() {
    let thm = |steps: &str| codes(&format!("P(x) == x\nTHEOREM T == TRUE\n{steps}\n<1> QED BY <1>1"));
    assert_eq!(thm("<1>1 \\A x : P(x)\n<2>1 TAKE y\n<2>2 QED BY <2>1 DEF P"), []);
    assert_eq!(thm("<1>1 PICK z : P(z) OBVIOUS\n<1>2 P(z) BY <1>1"), []);
    assert_eq!(thm("<1>1 ASSUME NEW z PROVE P(z) BY P(z)"), []);
    assert_eq!(thm("<1>1 ASSUME NEW z PROVE P(z)\n<1>2 P(z)"), [Code::UndefinedSymbol]);
    assert_eq!(thm("<1>1 SUFFICES ASSUME NEW z PROVE P(z) OBVIOUS\n<1>2 P(z)"), []);
    assert_eq!(thm("<1>1 TRUE BY <1>2\n<1>2 TRUE"), [Code::UndefinedSymbol]);
    assert_eq!(thm("<1>1 HAVE TRUE\n<1>2 P(<1>1)"), [Code::StepAsExpression]);
    assert_eq!(thm("<1>0 DEFINE q == 1\n<1>1 q = 1 BY DEF <1>0, q\n<1>2 @ = 1"), []);
    assert_eq!(thm("<1>0 DEFINE q == 1\n<1>1 TRUE BY <1>0"), [Code::StepAsFact]);
    assert_eq!(thm("<1>1 P(@)"), [Code::AtOutsideExcept]);
    assert_eq!(codes("THEOREM T == ASSUME TRUE PROVE TRUE\na == T"), [Code::AssumeProveAsExpression]);
    assert_eq!(codes("a == TRUE\nHIDE a"), [Code::IllegalHideFact]);
}

#[test]
fn nested_assume_prove() {
    let body = "THEOREM T == ASSUME NEW P(_), VARIABLE v, ASSUME NEW n \\in {}, P(n) PROVE P(v), l :: ASSUME TRUE PROVE TRUE\nPROVE P(1)";
    assert_eq!(codes(body), []);
    let printed = load(&module(body)).root().module.to_string();
    assert_eq!(parse_module(&printed).unwrap().to_string(), printed);
}

#[test]
fn step_references_in_unusual_places() {
    assert_eq!(codes("---- MODULE I ----\nCONSTANT c\n====\nTHEOREM TRUE\n<1>1 TRUE\n<1>2 LET J == INSTANCE I WITH c <- <1>1 IN TRUE\n<1> QED"), []);
    // SANY has no RECURSIVE in DEFINE
    assert!(parse_module(&module("THEOREM TRUE\n<1> DEFINE RECURSIVE F(_)\nF(x) == x\n<1> QED")).is_err());
}

#[test]
fn standard_modules_resolve() {
    for m in ["Naturals", "Integers", "Reals", "Sequences", "FiniteSets", "Bags", "TLC", "RealTime", "Randomization", "Json", "Toolbox"] {
        assert!(!resolve(&load(&module(&format!("EXTENDS {m}")))).has_errors(), "{m}");
    }
}

#[test]
fn loading_problems() {
    let fail = |l: Loader, src: &str| {
        let d = l.load_source(src).unwrap_err();
        assert_eq!(d.len(), 1, "{d:?}");
        (d[0].code, d[0].to_string())
    };
    let (code, text) = fail(Loader::new(), &module("EXTENDS Nope"));
    assert_eq!((code, text.as_str()), (Code::ModuleNotFound, "<input>:2:9: error: cannot find module `Nope`"));

    let l = Loader::new().module_source("A", "---- MODULE A ----\nEXTENDS M\n====");
    let (code, text) = fail(l, &module("EXTENDS A"));
    assert_eq!((code, text.as_str()), (Code::CircularDependency, "<A>:2:9: error: circular dependency: M -> A -> M"));

    let l = Loader::new().module_source("A", "---- MODULE B ----\n====");
    assert_eq!(fail(l, &module("EXTENDS A")).0, Code::ModuleNameMismatch);

    let l = Loader::new().module_source("A", "---- MODULE A ----\nx == )\n====");
    let (code, text) = fail(l, &module("EXTENDS A"));
    assert_eq!(code, Code::Syntax);
    assert!(text.starts_with("<A>:2:6: error:"), "{text}");
}

#[test]
fn modules_after_the_root_module() {
    let src = "---- MODULE M ----\nEXTENDS Other\na == b\n====\n\n---- MODULE Other ----\nb == 1\n====\n";
    let spec = load(src);
    assert_eq!(spec.files.len(), 2);
    let r = resolve(&spec);
    assert!(r.diagnostics.is_empty());
    let b = target(&spec, &r, "b", 0).unwrap().declared.unwrap();
    assert_eq!((b.span.start.line, b.span.text(&spec.files[b.file].text)), (7, "b"));
}

#[test]
fn files_and_library_directories() {
    let dir = std::env::temp_dir().join(format!("tla-names-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("lib")).unwrap();
    std::fs::write(dir.join("Root.tla"), "---- MODULE Root ----\nEXTENDS Near, Far\na == near + far\n====").unwrap();
    std::fs::write(dir.join("Near.tla"), "---- MODULE Near ----\nEXTENDS Naturals\nnear == 1\n====").unwrap();
    std::fs::write(dir.join("lib/Far.tla"), "---- MODULE Far ----\nfar == 1\n====").unwrap();
    let without = Loader::new().load_file(dir.join("Root.tla")).unwrap_err();
    let with = Loader::new().library_dir(dir.join("lib")).load_file(dir.join("Root.tla"));
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(without[0].code, Code::ModuleNotFound);
    let spec = with.unwrap();
    let names: Vec<&str> = spec.files.iter().map(|f| f.module.name.text.as_str()).collect();
    assert_eq!(names, ["Naturals", "Near", "Far", "Root"]);
    assert!(resolve(&spec).diagnostics.is_empty());
}
