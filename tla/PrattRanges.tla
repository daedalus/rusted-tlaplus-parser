---------------------------- MODULE PrattRanges ----------------------------
(***************************************************************************)
(* Model of the expression core of daedalus/rusted-tlaplus-parser          *)
(* (src/parser.rs: parse_bp / parse_operand / compare, src/ops.rs).        *)
(*                                                                         *)
(* PART 1  A small-step machine that mirrors the Rust code.  The Rust      *)
(*         recursion is made explicit as a stack of frames:                *)
(*           "bp"   = a parse_bp activation  (ctx, left, pending infix op) *)
(*           "pre"  = waiting for the argument of a prefix operator        *)
(*           "par"  = waiting for the expression inside ( ... )            *)
(*                                                                         *)
(* PART 2  An independent, declarative oracle: the set of ALL trees over   *)
(*         the token string (CYK-style), filtered by edge conditions       *)
(*         stated on the finished tree rather than incrementally.          *)
(*                                                                         *)
(* Checked: soundness, uniqueness, completeness w.r.t. the oracle, token   *)
(* conservation (flatten(tree) = input), and termination.                  *)
(*                                                                         *)
(* Out of scope here: junction-list alignment (jstack), quantifiers, CASE, *)
(* LET, proofs, module-level units.                                        *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS Alphabet,   \* tokens the input strings are drawn from
          MaxLen,     \* maximum input length
          Sany2024    \* TRUE = Dialect::Sany2024 (SUBSET/UNION/DOMAIN range 10-13)

(* ---- Operator tables: a subset of src/ops.rs (master 4f1cac5) ---------- *)
R(l, h, a) == [lo |-> l, hi |-> h, assoc |-> a]

Infix ==
     "=>"     :> R(1,  1,  FALSE)
  @@ "/\\"    :> R(3,  3,  TRUE)
  @@ "="      :> R(5,  5,  FALSE)
  @@ "\\cdot" :> R(5,  14, TRUE)
  @@ "\\cup"  :> R(8,  8,  TRUE)
  @@ ".."      :> R(9,  9,  FALSE)
  @@ "+"      :> R(10, 10, TRUE)
  @@ "%"      :> R(10, 11, FALSE)
  @@ "\\X"    :> R(10, 13, TRUE)
  @@ "-"      :> R(11, 11, TRUE)
  @@ "\\wr"    :> R(9,  14, FALSE)
  @@ "*"      :> R(13, 13, TRUE)
  @@ "^"      :> R(14, 14, FALSE)

Prefix ==
     "~"      :> R(4,  4,  FALSE)
  @@ "ENABLED" :> R(4, 15, FALSE)
  @@ "SUBSET" :> (IF Sany2024 THEN R(10, 13, FALSE) ELSE R(8, 8, FALSE))
  @@ "DOMAIN" :> (IF Sany2024 THEN R(10, 13, FALSE) ELSE R(9, 9, FALSE))
  @@ "-"      :> R(12, 12, FALSE)

Postfix == "'" :> R(15, 15, FALSE)

ASSUME Alphabet \subseteq ({"a", "(", ")"} \cup DOMAIN Infix
                           \cup DOMAIN Prefix \cup DOMAIN Postfix)

\* parse_atom: an infix/postfix operator symbol that is not also a prefix
\* operator is accepted as an operand (`Op == +`).  `-` is a prefix op, so no.
BareOps == (DOMAIN Infix \cup DOMAIN Postfix) \ DOMAIN Prefix

(***************************************************************************)
(* PART 1 : the machine                                                    *)
(***************************************************************************)
VARIABLES toks, pos, stack, mode, ret, status
vars == <<toks, pos, stack, mode, ret, status>>

Nil   == "nil"
NoCtx == [name |-> "", lo |-> 0, hi |-> 0, la |-> "none", none |-> TRUE]

Tok(i) == IF i <= Len(toks) THEN toks[i] ELSE "EOF"

\* Ctx { name, lo, hi, left_assoc } as built in parse_bp / parse_operand
InfixCtx(op)  == LET i == Infix[op]
                 IN [name |-> op, lo |-> i.lo, hi |-> i.hi,
                     la |-> IF i.assoc THEN op ELSE "none", none |-> FALSE]
PrefixCtx(op) == LET i == Prefix[op]
                 IN [name |-> op, lo |-> i.lo, hi |-> i.hi, la |-> "none",
                     none |-> FALSE]

\* Parser::compare
Cmp(ctx, op, info) ==
  IF      ctx.none                        THEN "consume"
  ELSE IF info.lo > ctx.hi                THEN "consume"
  ELSE IF info.hi < ctx.lo                THEN "stop"
  ELSE IF info.assoc /\ ctx.la = op       THEN "stop"
  ELSE                                         "err"

NewBP(c) == [k |-> "bp", ctx |-> c, left |-> Nil, pend |-> Nil]

N    == Len(stack)
Top  == stack[N]
Pop  == SubSeq(stack, 1, N - 1)
SetTop(f)  == [stack EXCEPT ![N] = f]
\* replace the top two frames by one frame
Pop2With(f) == Append(SubSeq(stack, 1, N - 2), f)


Init == /\ \E n \in 0..MaxLen : toks \in [1..n -> Alphabet]
        /\ pos = 1
        /\ stack = <<NewBP(NoCtx)>>
        /\ mode = "operand"
        /\ ret = Nil
        /\ status = "run"

Fail == /\ status' = "err"
        /\ mode' = "done"
        /\ UNCHANGED <<toks, pos, stack, ret>>

\* ---- parse_operand ----------------------------------------------------
OperandAtom ==
  /\ status = "run" /\ mode = "operand" /\ Tok(pos) = "a"
  /\ stack' = SetTop([Top EXCEPT !.left = <<"leaf">>])
  /\ pos' = pos + 1
  /\ mode' = "loop"
  /\ UNCHANGED <<toks, ret, status>>

OperandBareOp ==
  /\ status = "run" /\ mode = "operand" /\ Tok(pos) \in BareOps
  /\ stack' = SetTop([Top EXCEPT !.left = <<"opref", Tok(pos)>>])
  /\ pos' = pos + 1
  /\ mode' = "loop"
  /\ UNCHANGED <<toks, ret, status>>

OperandParen ==
  /\ status = "run" /\ mode = "operand" /\ Tok(pos) = "("
  /\ stack' = Append(Append(stack, [k |-> "par"]), NewBP(NoCtx))
  /\ pos' = pos + 1
  /\ mode' = "operand"
  /\ UNCHANGED <<toks, ret, status>>

OperandPrefix ==
  /\ status = "run" /\ mode = "operand" /\ Tok(pos) \in DOMAIN Prefix
  /\ LET op == Tok(pos)  info == Prefix[op]  c == Top.ctx
     IN IF ~c.none /\ op = "-" /\ c.lo > info.hi
        THEN Fail          \* "x * -y" rule (SANY: unary minus is `-.`, 12-12)
        ELSE /\ stack' = Append(Append(stack, [k |-> "pre", op |-> op]),
                                NewBP(PrefixCtx(op)))
             /\ pos' = pos + 1
             /\ mode' = "operand"
             /\ UNCHANGED <<toks, ret, status>>

OperandErr ==
  /\ status = "run" /\ mode = "operand"
  /\ Tok(pos) \notin ({"a", "("} \cup DOMAIN Prefix \cup BareOps)
  /\ Fail

\* ---- the loop in parse_bp ---------------------------------------------
Return ==  \* `break` : hand `left` to the caller
  /\ stack' = Pop
  /\ ret' = Top.left
  /\ mode' = "ret"
  /\ UNCHANGED <<toks, pos, status>>

Loop ==
  /\ status = "run" /\ mode = "loop"
  /\ LET t == Tok(pos)  f == Top
     IN IF t \in DOMAIN Postfix
        THEN CASE Cmp(f.ctx, t, Postfix[t]) = "consume" ->
                    /\ stack' = SetTop([f EXCEPT !.left = <<"post", t, f.left>>])
                    /\ pos' = pos + 1
                    /\ UNCHANGED <<toks, mode, ret, status>>
               [] Cmp(f.ctx, t, Postfix[t]) = "stop" -> Return
               [] OTHER -> Fail
        ELSE IF t \in DOMAIN Infix
        THEN CASE Cmp(f.ctx, t, Infix[t]) = "consume" ->
                    /\ stack' = Append(SetTop([f EXCEPT !.pend = t]),
                                       NewBP(InfixCtx(t)))
                    /\ pos' = pos + 1
                    /\ mode' = "operand"
                    /\ UNCHANGED <<toks, ret, status>>
               [] Cmp(f.ctx, t, Infix[t]) = "stop" -> Return
               [] OTHER -> Fail
        ELSE Return

\* ---- a callee returned `ret` to the frame on top ----------------------
Deliver ==
  /\ status = "run" /\ mode = "ret" /\ stack # <<>>
  /\ LET f == Top
     IN CASE f.k = "bp" ->
               /\ stack' = SetTop([f EXCEPT
                              !.left = <<"inf", f.pend, f.left, ret>>,
                              !.pend = Nil])
               /\ mode' = "loop"
               /\ UNCHANGED <<toks, pos, ret, status>>
          [] f.k = "pre" ->
               LET below == stack[N - 1]
               IN /\ stack' = Pop2With([below EXCEPT
                                !.left = <<"pre", f.op, ret>>])
                  /\ mode' = "loop"
                  /\ UNCHANGED <<toks, pos, ret, status>>
          [] f.k = "par" ->
               IF Tok(pos) = ")"
               THEN LET below == stack[N - 1]
                    IN /\ stack' = Pop2With([below EXCEPT
                                     !.left = <<"par", ret>>])
                       /\ pos' = pos + 1
                       /\ mode' = "loop"
                       /\ UNCHANGED <<toks, ret, status>>
               ELSE Fail

\* ---- parse_expression: whole input must be consumed -------------------
Finish ==
  /\ status = "run" /\ mode = "ret" /\ stack = <<>>
  /\ status' = IF Tok(pos) = "EOF" THEN "ok" ELSE "err"
  /\ mode' = "done"
  /\ UNCHANGED <<toks, pos, stack, ret>>

Done == status # "run" /\ UNCHANGED vars

Next == OperandAtom \/ OperandBareOp \/ OperandParen \/ OperandPrefix \/ OperandErr
        \/ Loop \/ Deliver \/ Finish \/ Done

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

(***************************************************************************)
(* PART 2 : the declarative oracle                                         *)
(***************************************************************************)
\* All trees over s[i..j].  Node shapes:
\*   <<"leaf">>  <<"par",e>>  <<"pre",op,a>>  <<"post",op,a>>  <<"inf",op,l,r>>
RECURSIVE Trees(_, _, _)
Trees(s, i, j) ==
  IF i > j THEN {}
  ELSE
       (IF i = j /\ s[i] = "a" THEN {<<"leaf">>} ELSE {})
    \cup (IF i = j /\ s[i] \in BareOps THEN {<<"opref", s[i]>>} ELSE {})
    \cup (IF j - i >= 2 /\ s[i] = "(" /\ s[j] = ")"
          THEN { <<"par", e>> : e \in Trees(s, i + 1, j - 1) } ELSE {})
    \cup (IF s[i] \in DOMAIN Prefix
          THEN { <<"pre", s[i], a>> : a \in Trees(s, i + 1, j) } ELSE {})
    \cup (IF j > i /\ s[j] \in DOMAIN Postfix
          THEN { <<"post", s[j], a>> : a \in Trees(s, i, j - 1) } ELSE {})
    \cup UNION { { <<"inf", s[k], l, r>> : l \in Trees(s, i, k - 1),
                                           r \in Trees(s, k + 1, j) }
                 : k \in { m \in (i + 1)..(j - 1) : s[m] \in DOMAIN Infix } }

IsOpNode(t) == t[1] \in {"inf", "pre", "post"}
Rng(t) == IF t[1] = "inf" THEN Infix[t[2]]
          ELSE IF t[1] = "pre" THEN Prefix[t[2]]
          ELSE Postfix[t[2]]

\* c is the right operand of an infix op, or the argument of a prefix op,
\* whose range is p.
RightOK(p, c) ==
  CASE c[1] \in {"inf", "post"} -> Rng(c).lo > p.hi
    [] c[1] = "pre"             -> ~(c[2] = "-" /\ p.lo > Rng(c).hi)
    [] OTHER                    -> TRUE

\* c is the left operand of the infix op `op`.  `op` was compared (innermost
\* first) against the context of EVERY operator on c's right spine -- through
\* right operands and prefix arguments, not through postfix -- and had to
\* answer "stop" each time.
RECURSIVE LeftOK(_, _)
LeftOK(op, c) ==
  LET p == Infix[op]
  IN CASE c[1] = "inf" -> /\ (p.hi < Rng(c).lo \/ (p.assoc /\ c[2] = op))
                          /\ LeftOK(op, c[4])
       [] c[1] = "pre" -> /\ p.hi < Rng(c).lo
                          /\ LeftOK(op, c[3])
       [] OTHER        -> TRUE            \* leaf, par, post

RECURSIVE Ok(_)
Ok(t) ==
  CASE t[1] \in {"leaf", "opref"} -> TRUE
    [] t[1] = "par"  -> Ok(t[2])
    [] t[1] = "post" -> Ok(t[3]) /\ t[3][1] \notin {"inf", "pre"}
    [] t[1] = "pre"  -> Ok(t[3]) /\ RightOK(Prefix[t[2]], t[3])
    [] t[1] = "inf"  -> /\ Ok(t[3]) /\ Ok(t[4])
                        /\ LeftOK(t[2], t[3])
                        /\ RightOK(Infix[t[2]], t[4])

RECURSIVE Flat(_)
Flat(t) ==
  CASE t[1] = "leaf" -> <<"a">>
    [] t[1] = "opref" -> <<t[2]>>
    [] t[1] = "par"  -> <<"(">> \o Flat(t[2]) \o <<")">>
    [] t[1] = "pre"  -> <<t[2]>> \o Flat(t[3])
    [] t[1] = "post" -> Flat(t[3]) \o <<t[2]>>
    [] t[1] = "inf"  -> Flat(t[3]) \o <<t[2]>> \o Flat(t[4])

(***************************************************************************)
(* Properties                                                              *)
(***************************************************************************)
AllTrees == Trees(toks, 1, Len(toks))
OkTrees  == { t \in AllTrees : Ok(t) }

TypeOK == /\ status \in {"run", "ok", "err"}
          /\ mode \in {"operand", "loop", "ret", "done"}
          /\ pos \in 1..(Len(toks) + 1)

\* every token is consumed exactly once and in order
Conservation == status = "ok" => Flat(ret) = toks

\* a successful parse is a conflict-free tree over exactly the input ...
Sound  == status = "ok" => (ret \in AllTrees /\ Ok(ret))

\* ... and it is the only conflict-free tree
Unique == status = "ok" => OkTrees = {ret}

\* an error means no conflict-free tree exists
Complete == status = "err" => OkTrees = {}

Termination == <>(status # "run")

=============================================================================
