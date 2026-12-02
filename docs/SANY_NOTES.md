# Notes from reading the SANY sources

Where each non-obvious rule comes from (paths under `tlatools/org.lamport.tlatools/src/tla2sany/parser`).

## Operator precedence (`Operators.java`, `OperatorStack.java`, `Operator.java`)
- Table values are `precedence * 10`; this crate stores them divided by ten (`src/ops.rs`).
  A mechanical diff of the table found one disagreement with the printed Lamport table:
  `\wr` is 9–14, non-associative. `!!` and `%` are non-associative too.
- Expressions are parsed with a shift/reduce stack. `succ(L,R) = L.low > R.high`,
  `prec(L,R) = L.high < R.low`. An infix operator R after operator L: reduce if `succ(L,R)` or
  (same operator and left-assoc); error unless `prec(L,R)` or (same operator and right-assoc).
- Unary minus is the "mixfix" `-.` (12–12): `x * - y` is rejected because `succ(*, -.)`.
  Other prefix operators (`~`, `DOMAIN`, ...) are pushed without that check.
- `\X`/`\times` is an n-ary "nfix" operator, so `a \X b \X c` is one node in SANY's tree.
- Release ≤ 2.19 gave `SUBSET`/`UNION`/`DOMAIN` the range 10–13; commit `417491e` (2026-11-03)
  restored the documented 8–8 / 8–8 / 9–9. This crate supports both (`Dialect`).

## Labels (`TLAplusParser.java`, `labelDoesNotChangeParse`)
`Name :: expr` / `Op(a, b) :: expr`: the label must be an identifier (or `Op` applied to plain
identifiers); the body is a full expression. If the body is an infix/postfix expression, the operator
before the label must satisfy `prec(stackOp, lastOp)`, otherwise the label would change the parse.
`lastOp` is the last operator token consumed, wherever it occurred.

## TLAPS proofs (`beginsProof`, `correctLevel`, `Proof()`, `Step()`)
- A proof is a stack of levels (`-1` until the first step fixes it). `<*>` is always a sibling at the
  current level (as first step it takes parent level + 1); `<+>` is legal only as the first step.
  A numbered first step must be deeper than the parent.
- A step list is `Step* QEDStep`; the loop stops when the token after a step number is `QED`.
- Only assertion, `SUFFICES`, `CASE`, `PICK` and `QED` steps may carry a proof.
- Step numbers can be used as expressions only inside a proof (`getProofLevel() < 0 && proofDepth <= 0`
  is an error), and `<+>` may not be used that way.
- `<1> P(b) == ...` is a definition step without `DEFINE`.

## Misc
- Qualified names: `A!B`, `A!2`, `A!<<`, `A!@`, `A!:`, `A!+(a,b)`, `A!(args)`.
- An infix/postfix operator symbol (or `-.`) is a valid operand; a bare prefix operator is not,
  but prefix operators are accepted as operator *arguments* (`F(DOMAIN, 1)`).
- Unicode: only the operator synonyms in `Operators.java` (generated into `src/unicode.rs`).
- Proof keywords (`BY`, `QED`, `NEW`, `STATE`, `LAMBDA`, ...) are reserved.
