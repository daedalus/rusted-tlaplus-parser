# TLA+ model of the expression core

`PrattRanges.tla` models `parse_bp` / `parse_operand` / `compare` (`src/parser.rs`) and the
operator tables (`src/ops.rs`, incl. `Dialect`) as a small-step machine with an explicit stack.
An independent declarative oracle (all parse trees over the tokens, filtered by tree-edge
conflict rules) is used to check the machine.

| Property | Kind | Meaning |
|---|---|---|
| `Conservation` | invariant | every token consumed exactly once, in order |
| `Sound` | invariant | success => the result is a conflict-free tree over the input |
| `Unique` | invariant | ... and it is the only conflict-free tree |
| `Complete` | invariant | error => no conflict-free tree exists |
| `Termination` | liveness | the machine always finishes |

`Sany2024` (constant) selects `Dialect::Sany2024` (SUBSET/UNION/DOMAIN 10-13) vs the current
dialect (8-8 / 8-8 / 9-9).

## Run

Needs `tla2tools.jar` (TLC >= 1.8). `-deadlock` is required because finished states stutter.

    cd tla
    java -cp tla2tools.jar tlc2.TLC -deadlock MCOpsD.tla   -config ops5_cur.cfg   # all ops, len<=5, ~3 min
    java -cp tla2tools.jar tlc2.TLC -deadlock MCParenD.tla -config par6_cur.cfg   # parens/prefix/postfix, len<=6
    java -cp tla2tools.jar tlc2.TLC -deadlock MCLive.tla   -config live.cfg       # Termination

`*_leg.cfg` = `Dialect::Sany2024`; `ops4_*.cfg` = quick length-4 versions.

## Differential test against the real parser

    cp tla/tlc_diff.rs examples/ && cargo build --release --example tlc_diff
    cd tla
    java -cp tla2tools.jar tlc2.TLC -deadlock MCOpsD.tla -config ops5_cur.cfg > ops5_cur.log
    python3 difftest.py ops 5 current        # exits 1 on any mismatch

`MC*D.tla` print every verdict (`PrintT`), so the log has the model's result for every input;
`difftest.py` runs the same inputs through the Rust parser and compares accept/reject and the
tree shape.

## Result at time of writing

Checked at upstream `4f1cac5`: all invariants hold and there are 0 mismatches vs the Rust parser
over 2,000,719 inputs (all operators, length <= 5) per dialect and 1,111,111 inputs (parentheses,
prefix, postfix, length <= 6) per dialect; `Termination` holds.

## Not modelled

Junction lists (`/\` `\/` bullets, `jstack` alignment), `::` labels, `x'[i]` / `x'.f` tails,
quantifiers, CASE, LET, proofs, module-level units.
