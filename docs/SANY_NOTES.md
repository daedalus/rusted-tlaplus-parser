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
- Nesting is limited to 3,000 levels. SANY has no fixed limit, but its stack overflows between 500
  and 3,000 levels with the default Java settings, depending on the construct.
- Proof keywords (`BY`, `QED`, `NEW`, `STATE`, `LAMBDA`, ...) are reserved.

## Names and modules (`semantic/Generator.java`, `SymbolTable.java`, `Context.java`, `modanalyzer/`)
- Units are processed in order; a name must be declared before use. Nothing can be shadowed, not
  even by a bound variable, so a clash with any enclosing scope is an error.
- Two *imported* definitions of one name are only a warning (the first is used), and nothing at all
  if both come from the same definition. Through `EXTENDS`, a clash between a declaration and a
  definition is an error (4224).
- A function is visible in its body but not in its domains. An operator is visible in its body only
  if declared `RECURSIVE`, and must then be defined at the same `LET` level.
- All domains of a quantifier are resolved before any of its variables are declared.
- `INSTANCE` replaces a parameter `X` not listed in `WITH` by whatever `X` means at that point,
  including the parameters of `I(X) == INSTANCE M`. An unnamed `INSTANCE` of a module without
  constants and variables imports the original definitions; otherwise it makes new ones.
- `NEW` names of a step's `ASSUME` are visible in its proof; those of `SUFFICES` in the steps after
  it instead. `PICK` names are visible in the steps after it, not in its own proof.
- A file may hold more modules after the root module. SANY looks there last, and cuts such a module
  off at the first line starting with `====`.
- The parameters of a label must be exactly the variables bound between the label and the enclosing
  definition, named theorem, named step or label. Parameters of the definition itself are not among
  them: for `A(p) == \E x : lab(x) :: x = p` one writes `A(1)!lab(2)`. Labels are not allowed in an
  `EXCEPT` value, or after a `NEW` in a nested `ASSUME`/`PROVE`.
- Selectors (`selectorToNode`): directly after a name, names are labels. After `!:` or a position
  they are names defined by the selected `LET`. `!1` and `!<<` pick the first operand, `!>>` the
  second of exactly two, `!(e)` and `!@` the body of a quantifier, `CHOOSE`, set or function
  constructor or `LAMBDA`, whose domains are `!1`, `!2`, .... `A \X B \X C` has three operands. Part of
  a `CASE` needs two positions.
- A clause of an `ASSUME`/`PROVE` after a `NEW` can be selected only in the proof of that theorem or
  step, or after the proof for `SUFFICES`.

### Deliberate differences
- `THEOREM T == ASSUME ... PROVE ...` in `M`: SANY rejects `T` as an expression (4355), but not `I!T`
  with `I == INSTANCE M`. This crate rejects both.
- SANY stops with an internal error when a selector goes through another selector into an
  instantiated definition (`A == I!B!1` and then `A!1!1`), or uses a label of a `LET`
  definition inside an `ASSUME`/`PROVE`. This crate resolves them.
- For `A == I!B!:!g`, where `g` has no parameters, SANY takes `A!1` to be `g`. This crate rejects it,
  as both do when `B` is not instantiated.
- `CONSTANT c` in `M`, and `c(_)` in scope: SANY rejects `INSTANCE M WITH c <- 1`, because it
  builds the default `c <- c` before looking at `WITH`. This crate accepts it.
- Without the `WITH`, SANY accepts it if that `c(_)` is an operator parameter; this crate always
  rejects it (4243).
- SANY does not see a nested module from an `INSTANCE` inside `LET`. It looks for a file instead and
  usually reports a missing or redefined module. This crate finds the nested module.
- For `RECURSIVE F(_, _)`, SANY means to reject a definition with operator parameters (4292), but
  only looks at the last one. This crate accepts the same definitions.
- SANY cannot parse `[A]_v` or `LET` in the head of a function definition, as in
  `f[x \in [A]_v] == ...`. This crate accepts both.
- SANY's parser rejects the sets `{a, e \in S}` and `{<<a, e>> \in S}`, a module header split
  over several lines, and a prefix operator as the last substitution before `IN`, as in
  `LET I == INSTANCE M WITH F <- ~ IN ...`. This crate accepts them.

## Levels (`levelCheck` in `semantic/*Node.java`)
- The level of an expression is computed with parameters taken as constants. Next to it SANY keeps
  the parameters that raise it (`levelParams`) and what may be substituted for them: a highest level
  per parameter (`levelConstraints`), and for operator parameters the level that each argument must
  accept (`argLevelConstraints`) and which parameters occur in it (`argLevelParams`).
- An error is not reported if the expressions involved already have errors.
- `[]A` is only an error (4310) if `A` is an action that applies an operator; `[](LET ... IN A)` is
  accepted. The same goes for `<>A` (4311).
- `/\`, `\/`, `=>` and `<=>` may not mix actions with temporal formulas (4313), but `~`, `IF` and
  `CASE` may.
- The constants of a module without variables, whose definitions are all constant, can be replaced
  by state functions or actions. In any other module they must be replaced by constants.
- `INSTANCE M WITH F <- Op` requires that `Op(e)` only depends on the value of `e` (4244), which
  excludes `'`, `ENABLED`, `UNCHANGED`, `[]` and operators that apply these to their parameter.
- What a selector such as `Op(1)!lab(2)!3` picks is checked like a `LAMBDA` applied to the arguments. Its
  parameters are those of the definitions and the bound variables on the way, its body is the picked
  part, after the substitutions of any `INSTANCE` it came through.
- The definitions from a `RECURSIVE` declaration to the last operator it declares are checked twice,
  first assuming that the declared operators are constant, then with the highest level found.

### Deliberate differences
- In the second pass SANY gives that highest level to *all* definitions in the section, including
  `LET` definitions. It rejects `h'` in `RECURSIVE f(_)  h == x  f(n) == h' = f(n)`, although `h` is a
  state function. This crate repeats the check until nothing changes, so each operator has its own
  level.
- SANY does not check the bodies of `LAMBDA`s in the second pass, so it can miss an error there.
- If the statement of a theorem has a label, as in `THEOREM T == lab :: []P`, SANY does not apply the rules
  for proofs of temporal formulas (4352 and similar). This crate does.
