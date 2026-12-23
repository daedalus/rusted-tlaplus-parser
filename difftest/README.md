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


## Round 4 (SANY built from source, real specs)
Reading the SANY sources (see `../docs/SANY_NOTES.md`) showed that the release jar used in rounds 1-3
(TLC 2.19, Aug 2024) differs from the current sources (`SUBSET`/`UNION`/`DOMAIN` precedence, Unicode).
Both can be tested: the parser has `--sany-2024` for the old behaviour.

- `PV.java` reads file paths on stdin and prints `<path> accept|reject` (parse-level success) for many files in
  one JVM (~4,000 files in 9 s instead of ~0.5 s per file). `PVold.java` is the same for the 2.19 API.
- To get a current SANY, build `tla2tools.jar` from `tlaplus/tlaplus` (`ant -f tlatools/org.lamport.tlatools/customBuild.xml compile dist`)
  or compile `tla2sany` + `util` from source on top of a release jar, then:
  `javac -cp tla2tools.jar -d pv PV.java && java -cp pv:tla2tools.jar PV < files.txt`
- Parser binary and flags: `TLA_BIN=target/debug/rusted-tlaplus-parser TLA_FLAGS=--sany-2024`.
- `corpus_cmp.py ROOT...` compares both on a directory tree of real specs (e.g. `tlaplus/Examples`), stubbing unresolved modules.

## Round 5 (module loading and name resolution)
- `SemV.java` is `PV.java` for the semantic pass: it prints `ok`, `syntax` or SANY's error codes, without
  level checking. `src/bin/names.rs` prints the same for this crate.
- `gen_names.py DIR N SEED` writes random modules that stress scoping: parameters, `LET`, `RECURSIVE`,
  `INSTANCE`, nested modules, operator arguments and proofs.
- `names_cmp.py NAMES_BIN CLASSPATH DIR [LIBDIR...]` compares verdicts and codes (14,000 modules in ~30 s):

```
javac -cp tla2tools.jar -d pv SemV.java
python3 gen_names.py /tmp/names 14000 1
python3 names_cmp.py ../target/release/names pv:tla2tools.jar /tmp/names
```

The specs under `tlatools/org.lamport.tlatools/test/tla2sany/semantic/error_corpus` in `tlaplus/tlaplus`
have examples for each error code. For loading and names (42xx, 4350-4357) this crate reports the
expected code on all of them.

## Round 6 (levels)
- `SemV`, `names` and `names_cmp.py` take `--levels` as their first argument to check levels too.
- `gen_levels.py DIR N SEED` writes random modules in which all names resolve and expressions
  sometimes have the wrong level: temporal operators, operator arguments, `RECURSIVE`, `INSTANCE`
  with substitutions, and proofs.

```
python3 gen_levels.py /tmp/levels 6000 1
python3 names_cmp.py --levels ../target/release/names pv:tla2tools.jar /tmp/levels
```

This crate reports the expected code for all level errors in SANY's error corpus.

## Round 7 (labels and selectors)
- `gen_labels.py DIR N SEED` writes random modules with labels and with names such as `D(1)!lab(2)!3`,
  which follow the selected definitions and mostly stay valid. Compare them like those of round 5:

```
python3 gen_labels.py /tmp/labels 6000 1
python3 names_cmp.py ../target/release/names pv:tla2tools.jar /tmp/labels
```

  With `--levels` as its first argument, `gen_labels.py` adds variables, primes and temporal operators, and
  uses a selector where its level matters. Compare these with `names_cmp.py --levels`.

- `gen_tokens.py DIR N SEED` writes unusual uses of operators as names, selectors, keywords as fields,
  proof steps and `ASSUME` items. Compare parse-level verdicts with `PV.java`.
