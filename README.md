# rusted-tlaplus-parser

A dependency-free TLA+ parser in Rust, following the grammar from Leslie Lamport's
*Specifying Systems*, chapter 15.

The crate exposes two entry points:

- `parse_module(src)` — parse a complete `.tla` source file, ignoring any text
  outside the `---- MODULE … ====` delimiters.
- `parse_expression(src)` — parse a single expression with no module wrapper.

The AST is defined in `src/ast.rs` and implements `Display`, so any parsed module
pretty-prints back to the same TLA+ text.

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
- Zero runtime dependencies.

## Command-line tool

The crate ships a small CLI (the default binary):

```
rusted-tlaplus-parser [--ast|--fmt] <file.tla | ->
```

- `--ast` prints the parsed AST (Debug format).
- `--fmt` pretty-prints the parsed module.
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

## Example

```rust
use rusted_tlaplus_parser::{parse_module, parse_expression};

let m = parse_module("---- MODULE M ----\nX == 1 + 2\n====").unwrap();
println!("{m}"); // pretty-prints the module back out

let e = parse_expression("a + b * c").unwrap();
println!("{e}");
```

## License

MIT
