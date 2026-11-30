# Differential test against SANY

Needs `java` and `tla2tools.jar` (path hard-coded in run.sh), plus `PrattParser.tla` from
`cargo run --bin emit_tla` (used by the scripts to read the operator table).

- `probe.py`  one file per operator (`x OP y`, `OP x`, `x'`)
- `pairs.py`  every pair of operator classes, prefix/infix/postfix combinations
- `gen.py N SEED`  N random expressions (chains, parens, IF, sets, quantifiers, records, ...)
- `run.sh f.tla`  prints `<file> accept|reject` using only SANY *parse-level* errors

Compare each verdict with `tlaplus-parser f.tla` (exit code 0 = accept).
Results: 1101 probe cases + 800 random cases (2 seeds), 0 disagreements after the fixes.

## Round 2 (structure, module level, junction layout)
- `curated.py`  ~500 hand-written expression / unit / module cases (writes `m/`, `mcases.json`)
- `genj.py N SEED DIR`  random junction-list layouts (random bullet columns, continuation lines)
- `geng.py SEED N`  precedence chains using only operators defined in the standard modules (`g/`)
- `shapecmp2.py g LO HI out.json`  runs SANY's XMLExporter on each case and compares accept/reject
  *and* the expression tree shape with `target/debug/shape` (src/bin/shape.rs)
- `cmp.py cases.json sany.txt dir`  accept/reject comparison for a directory of cases

## Round 3 (TLAPS proofs)
- `proofs.py`  ~150 hand-written proof cases (`pf/`, `pcases.json`)
- `genp.py SEED N DIR`  random step trees: levels, label styles, step kinds, missing/extra QED, nested proofs, LAMBDA
Status: every saved SANY verdict (3,523 cases across all rounds) agrees with `tlaplus-parser`.
