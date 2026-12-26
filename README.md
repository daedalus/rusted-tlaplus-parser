# rusted-tlaplus-parser

I, Darío Clavijo can only take credit for prompting several LLMs to make this piece of work.

A dependency-free TLA+ parser in Rust, following the grammar from Leslie Lamport's
*Specifying Systems*, chapter 15.

The crate exposes two entry points:

- `parse_module(src)` — parse a complete `.tla` source file, ignoring any text
  outside the `---- MODULE … ====` delimiters.
- `parse_expression(src)` — parse a single expression with no module wrapper.
- `parse_module_with(src, Dialect)` / `parse_expression_with(src, Dialect)` — choose which
  SANY behaviour to mirror (see [SANY compatibility](#sany-compatibility)).

The AST is defined in `src/ast.rs` and implements `Display`, so any parsed module
pretty-prints back to the same TLA+ text. `/\` and `\/` lists are printed
on several aligned lines, so to print an expression as part of other text, start it in the first column.

Input nested more than `MAX_NESTING` (3,000) levels deep is rejected with an error. Up to there,
the parser, the checks, and printing, cloning, comparing and dropping the AST work on a thread with
2 MiB of stack; they continue on extra threads when needed. Each operator of `a + b + c + ...`
counts as a level, the items of a list do not. Your own `Visit` implementations recurse on your stack.

## Features

- Full recursive-descent / Pratt parser for TLA+ expressions.
- Operator precedence modelled as *ranges* (as in *Specifying Systems*): mixing
  operators whose ranges overlap without parentheses is a syntax error, except
  when a left-associative operator is chained with itself.
- Alignment-sensitive `/\` and `\/` junction lists.
- Quantifiers, `CHOOSE`, `CASE`, `LET`, set/record/function constructors,
  `EXCEPT`, action subscripts (`[A]_v`, `<<A,B>>_v`), and fairness
  modalities (`WF_`, `SF_`).
- Module-level units: `CONSTANT`/`VARIABLE`, `ASSUME`, `THEOREM`, `INSTANCE`,
  `RECURSIVE`, `USE`/`HIDE`, `LOCAL`, nested modules, and structured TLAPS
  proofs (steps, `QED`, `SUFFICES`, `PICK`, `TAKE`, `WITNESS`, …).
- Labels (`Name :: expr`), `Op!2!3!(q)` sub-expression selectors, operator symbols as
  values/arguments (`F(R, +)`), `LAMBDA`, and Unicode operator synonyms (`∧`, `≤`, `⊕`, …).
- Source positions on every expression, unit, proof step and name (see [Source positions](#source-positions)).
- Module loading and name resolution (see [Modules and names](#modules-and-names)).
- Level checking (see [Levels](#levels)).
- Zero runtime dependencies.

## SANY compatibility

The parser is checked against the reference parser (SANY) by *differential testing*,
and its rules are taken from the SANY sources (`tla2sany/parser/*` in
[tlaplus/tlaplus](https://github.com/tlaplus/tlaplus)), not only from the printed grammar:

- the operator table (116 symbols) is diffed mechanically against `Operators.java`;
- precedence conflicts, the unary-minus rule (`x * -y`) and labels follow `OperatorStack`
  / `labelDoesNotChangeParse`;
- TLAPS proof levels (`<*>`, `<+>`, numbered steps, QED, which steps may carry proofs, where
  step numbers may be used) are a port of `beginsProof` / `correctLevel` / `Proof()`.

`Dialect` selects the SANY behaviour:

| Dialect | Mirrors | Differences |
|---------|---------|-------------|
| `Dialect::Current` (default) | SANY built from current `tlaplus/tlaplus` sources | `SUBSET`/`UNION` 8–8, `DOMAIN` 9–9 (documented precedence), Unicode operators accepted |
| `Dialect::Sany2024` (`--sany-2024`) | releases up to 2.19 (Aug 2024) | `SUBSET`/`UNION`/`DOMAIN` behave as 10–13 (fixed upstream in commit `417491e`), no Unicode |

See [`docs/SANY_NOTES.md`](docs/SANY_NOTES.md) and [`difftest/`](difftest/README.md).

## Source positions

`Expr` and `Unit` are `{ kind, span }` pairs; match on `kind` (`ExprKind`, `UnitKind`). `Module`,
`Step` and `Name` also have a `span`. A `Span` is half-open, with 1-based lines and columns (counted
in characters) and byte offsets, so `span.text(src)` is the exact source of a node:

```rust
use rusted_tlaplus_parser::{parse_module, UnitKind};

let src = "---- MODULE M ----\nNext == x' = x + 1\n====";
let m = parse_module(src).unwrap();
let UnitKind::OpDef { def, .. } = &m.units[0].kind else { panic!() };
assert_eq!(def.name.span.to_string(), "2:1-2:5");
assert_eq!(def.body.span.text(src), "x' = x + 1");
```

`==` on AST nodes compares structure and ignores positions.

## Modules and names

`Loader` finds and parses everything a specification imports with `EXTENDS` and `INSTANCE`, and
`resolve` links each name to its declaration, following the scoping rules of SANY:

```rust
use rusted_tlaplus_parser::{resolve, Loader, SymbolKind, UnitKind};

let src = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x\n====";
let spec = Loader::new().load_source(src).unwrap(); // or .load_file("M.tla")
let names = resolve(&spec);
assert!(names.diagnostics.is_empty());

let root = spec.files.len() - 1; // a file comes after the files it imports
let UnitKind::OpDef { def, .. } = &spec.root().module.units[1].kind else { panic!() };
let x = names.symbol(names.symbol_at(root, def.body.span).unwrap());
assert_eq!(x.kind, SymbolKind::Variable);
assert_eq!(x.declared.unwrap().span.to_string(), "3:10-3:11");
```

- Modules are searched for among nested modules, sources passed to `Loader::module_source`, the
  directory of the root file, directories passed to `Loader::library_dir`, the bundled standard
  modules, and modules written after the root module in the same file. The CommunityModules and
  TLAPS libraries are not bundled; pass their directories.
- `INSTANCE` creates a symbol for each imported definition (`I!Op`), linked to the original by
  `Symbol::instance_of`. `Resolution::substitutions` tells what replaces each constant and variable.
- Problems are reported as `Diagnostic`s with a position. `Code::sany` gives SANY's number for them.

- Labels are checked: `A == \A x \in S : lab(x) :: P` must list exactly the variables bound inside
  the definition. Selectors such as `A!lab(1)!2` are followed through the definition, and
  `Resolution::selected_at` gives the expression they pick.

## Levels

A TLA+ expression is a constant, a state function, an action or a temporal formula. `check_levels`
computes this level for each expression and reports the ones that are used where their level is not
allowed, such as `(x')'` or `[](x' = x + 1)`. Like SANY, it follows levels through definitions,
operator arguments, selectors such as `Op!1` and `INSTANCE ... WITH`.

```rust
use rusted_tlaplus_parser::{check_levels, resolve, Code, Level, Loader, UnitKind};

let src = "---- MODULE M ----\nVARIABLE x\nNext == x' = x\nBad == Next'\n====";
let spec = Loader::new().load_source(src).unwrap();
let names = resolve(&spec);
assert!(!names.has_errors()); // required
let levels = check_levels(&spec, &names);

let UnitKind::OpDef { def, .. } = &spec.root().module.units[1].kind else { panic!() };
assert_eq!(levels.expr(0, def.body.span), Some(Level::Action));
assert_eq!(levels.diagnostics[0].code, Code::ArgumentLevel);
assert_eq!(levels.diagnostics[0].to_string(),
    "<input>:4:8: error: argument 1 of `'` has the level of an action, but at most a state function is allowed");
```

## Command-line tool

The crate ships a small CLI (the default binary):

```
rusted-tlaplus-parser [--ast|--ast-compact|--fmt|--check] [--sany-2024] [-I dir]... <file.tla | ->
```

- `--ast` prints the parsed AST (Debug format), indented.
- `--ast-compact` prints the same on a single line, which is much smaller for deeply nested input.
- `--fmt` pretty-prints the parsed module.
- `--check` also loads the imported modules and checks names and levels; `-I` adds a library directory.
- `--sany-2024` mirrors SANY ≤ 2.19 instead of the current SANY (see below).
- no flag prints a one-line summary.

## Benchmark vs Java SANY

The parser was benchmarked against the reference Java SANY parser (`tla2tools.jar`)
across four TLA+ models (run 10× each, median wall time including JVM startup
for SANY):

| Model | Rust parser | Java SANY | Speedup |
|-------|------------:|----------:|--------:|
| Syscalls.tla | 22.4 ms | 247.9 ms | **11.1×** |
| KillChildren.tla | 14.5 ms | 227.2 ms | **15.7×** |
| CovRetry.tla | 6.3 ms | 203.7 ms | **32.6×** |
| CoredumpCrosscheck.tla | 7.2 ms | 182.1 ms | **25.3×** |

Both tools successfully parse all files. The Rust parser is 8–33× faster,
with the gap dominated by JVM startup overhead (~180–250 ms per invocation).

## Verification

All TLA+ model files are verified to parse correctly via:

- **TLC model checker**: `python tools/tla_extract.py <machine> --check` (built-in
  invariants + TLC).
- **Lean model checker**: `python tools/tla_extract.py <machine> --check --backend lean`.
- **`tlaplus-parser` crate** v0.1.0 (crates.io): tree-sitter-based parser that
  successfully parses every model's generated `.tla` output.
- **pytest** test suites: `test_coredump_module.py` + `test_tla_extract.py` pass
  (74/74 tests).

### Differential-test results

Parse-level accept/reject verdicts (and expression tree shapes, for 400+ cases) against SANY:

| Set | Cases | Mismatches |
|-----|------:|-----------:|
| curated syntax probes (expressions, units, modules, proofs, Unicode) | 3,810 | 0 |
| random expressions, junction layouts, TLAPS proof trees, standard-operator chains — vs current SANY | 32,000 (two fresh seeds) | 0 |
| same probes — vs SANY 2.19 with `--sany-2024` | 3,810 | 0 |
| random operator applications, selectors, field names, proof steps and `ASSUME` items (`difftest/gen_tokens.py`, current SANY) | 40,000 | 0 |
| real specs: [`tlaplus/Examples`](https://github.com/tlaplus/Examples) + this project's models | 436 | 0 |

(For real specs, modules that are not on SANY's path were replaced by empty stub modules, which
cannot change syntax.)

Name resolution, compared by verdict (accepted or rejected) with level checking turned off in SANY:

| Set | Cases | Different verdict |
|-----|------:|-----------:|
| `tlaplus/Examples`, with CommunityModules and the TLAPS library | 430 | 0 |
| random modules (`difftest/gen_names.py`, seed 4) | 14,000 | 19, all [known differences](docs/SANY_NOTES.md#deliberate-differences) |
| random modules with labels and selectors (`difftest/gen_labels.py`) | 28,000 | 38, all known differences |

The same with level checking turned on:

| Set | Cases | Mismatches |
|-----|------:|-----------:|
| real specs: `tlaplus/Examples` | 430 | 0 |
| random modules stressing levels | 18,000 | 95 |
| random modules using selectors where levels matter (`difftest/gen_labels.py --levels`) | 22,000 | 23, all known differences |
| `.tla` files of the `tlaplus` and `tlapm` repositories | 1,589 | 7 |

Of the 95, 83 are valid modules that SANY cannot parse, 9 are false alarms of SANY about `RECURSIVE`
definitions, and 3 are errors in recursive definitions that SANY misses (see "Deliberate differences"
in [`docs/SANY_NOTES.md`](docs/SANY_NOTES.md)). Of the 7, SANY cannot parse 4, does not find a nested
module in 1, and 2 import a module that is not bundled here (`_Possible`).

## Example

```rust
use rusted_tlaplus_parser::{parse_module, parse_expression};

let m = parse_module("---- MODULE M ----\nX == 1 + 2\n====").unwrap();
println!("{m}"); // pretty-prints the module back out

let e = parse_expression("a + b * c").unwrap();
println!("{e}");
```

## License

MIT. The standard modules in `src/std` come from the TLA+ tools, also under the MIT licence
(`src/std/LICENSE`).
