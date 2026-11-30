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

## Example

```rust
use rusted_tlaplus_parser::{parse_module, parse_expression};

let m = parse_module("---- MODULE M ----\nX == 1 + 2\n====").unwrap();
println!("{m}"); // pretty-prints the module back out

let e = parse_expression("a + b * c").unwrap();
println!("{e}");
```

## Command-line tool

The crate ships a small CLI (the default binary):

```
rusted-tlaplus-parser [--ast|--fmt] <file.tla | ->
```

- `--ast` prints the parsed AST (Debug format).
- `--fmt` pretty-prints the parsed module.
- no flag prints a one-line summary.

## License

MIT
