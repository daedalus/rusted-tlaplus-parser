import json
E=[]  # expressions
U=[]  # module-body units
M=[]  # full modules ({N} = module name)
E += r"""\A x, y \in S, z \in T : P
\A <<a, b>> \in S : TRUE
\E x \in S, y : TRUE
\E x, y : TRUE
\E x : \E y \in S : TRUE
\EE x : TRUE
\AA x, y : TRUE
\EE x \in S : TRUE
\A x \in S : \E y \in T : x = y
\A : TRUE
\A x \in : TRUE
\A x \in S TRUE
{x \in S : TRUE}
{<<a, b>> \in S : TRUE}
{x, y \in S : TRUE}
{f(x) : x \in S, y \in T}
{x : <<a, b>> \in S}
{x : x, y \in S}
{x \in S, y \in T : TRUE}
{x \in S : y \in T : TRUE}
{1, 2,}
{,}
{x \in S}
{x : TRUE}
[x, y \in S |-> 1]
[<<a, b>> \in S |-> 1]
[x \in S, y \in T |-> x]
[x |-> 1]
[x \in S |-> ]
[a |-> 1, b |-> 2]
[a |-> 1, ]
[a : S, b : T]
[a |-> 1, b : S]
[S -> T]
[S -> T -> U]
[S -> ]
[f EXCEPT ![1] = 2]
[f EXCEPT ![1][2] = 3]
[f EXCEPT !.a.b = 3]
[f EXCEPT ![1, 2] = 3]
[f EXCEPT !.a[1] = 3, ![2] = 4]
[f EXCEPT !.a = @ + 1]
[f EXCEPT ![1] = 2,]
[f EXCEPT = 2]
[f EXCEPT !a = 2]
[f EXCEPT ! [1] = 2]
[f EXCEPT ![1]]
[f EXCEPT]
f[1, 2]
f[1][2]
f[]
r.a.b
r.a[1]
<<1>>[1]
"s".a
f[1].a'
1.a
(1).a
[A]_<<x, y>>
[A]_x
[A]_(x + 1)
[A]_x.a
[A]_f[1]
[A]_x'
[A]_1
[A]_"s"
[A]_{x}
[A]_[a |-> 1]
[A]
[A]_
<<A>>_x
<<A>>_<<x, y>>
<<A, B>>_x
<<A>>_f(x)
<<A>> _x
[A] _x
WF_x(A)
WF_<<x, y>>(A)
SF_(x)(A)
WF_x.a(A)
WF_x'(A)
WF_x A
WF_x
WF_ x(A)
WF_f(x)(A)
WF_x(A)'
CASE a -> b
CASE a -> b [] OTHER -> c
CASE OTHER -> c
CASE a -> b [] c -> d [] OTHER -> e
CASE OTHER -> a [] b -> c
CASE a -> b [] 
CASE -> b
CASE a [] b
CASE a -> b OTHER -> c
IF a THEN b ELSE c
IF a THEN b
IF a THEN IF b THEN c ELSE d ELSE e
IF a THEN b ELSE c ELSE d
LET a == 1 IN a
LET a(x) == x IN a(1)
LET f[x \in S] == 1 IN f[1]
LET RECURSIVE R(_) R(n) == n IN R(1)
LET a == 1 b == 2 IN a
LET INSTANCE M IN 1
LET a + b == 1 IN 1
LET LOCAL a == 1 IN a
LET IN 1
LET a == 1
LET THEOREM a IN 1
LET ASSUME a IN 1
LET VARIABLE x IN 1
LET CONSTANT x IN 1
CHOOSE x : TRUE
CHOOSE x \in S : TRUE
CHOOSE <<a, b>> \in S : TRUE
CHOOSE x, y : TRUE
CHOOSE x, y \in S : TRUE
CHOOSE : TRUE
A!B
A!B(1)
A(1)!B
A!B!C
A!+
A!:
A!B(1)!C(2)
A!1
A !B
A! B
x!
!x
<<>>
<<1,>>
@
"a\"b"
"a\nb"
"\q"
""
"a
1.5
.5
1.
\b101
\B101
\o17
\O17
\hFF
\H1f
\b2
\o8
0x10
1e5
1.2.3
1..2
1 . 2
\h
~~x
- - x
--x
x'''
x''
x^+
x^*
x^#
x^+'
x^
a_b
_a
1a
a1
_
__
x_
(x)
()
(x,)
x, y
x'
'x
x ' y
UNCHANGED x
UNCHANGED x, y
ENABLED x'
[]x
[][]x
<><>x
[]<>x
x ~> y ~> z
x \equiv y
x <=> y
x -+-> y
x |-> y
x -> y
x <- y
x == y
x := y
x ::= y
x :: y
x ::: y
x => => y
x /\ /\ y
x ' ' y
x ## y
x ??? y
x \ y
x \\ y
x \ / y
x \foo y
x \E y
\in x
x \in
x \in y \in z
x \notin y
x \subseteq y
x \lnot y
\lnot x
\neg x
x \land y
x \lor y
x \div y
x \times y
x \o y
x \O y
x \bigcirc y
x \cdot y
x \sqsubseteq y
x \prec y
x \succeq y
x \ll y
x \gg y
x \approx y
x |- y
x |= y
x -| y
x =| y
x =< y
x <= y
x >= y
x # y
x /= y
x < y
x > y
x <: y
x :> y
x @@ y
x .. y
x ... y
x ^^ y
x // y
x ** y
x ++ y
x -- y
x %% y
x && y
x || y
x $$ y
x !! y
x ?? y
x (+) y
x (-) y
x (.) y
x (/) y
x (\X) y
x \oplus y
x \ominus y
x \odot y
x \oslash y
x \otimes y
x \uplus y
x \sqcap y
x \sqcup y
x \wr y
x \star y
x \bullet y
x \simeq y
x \cong y
x \asymp y
x \doteq y
x \propto y
x \sim y
x \supset y
x \supseteq y
x \sqsupset y
x \sqsupseteq y
x \succ y
x \preceq y
x \leq y
x \geq y
x \cup y
x \cap y
x \union y
x \intersect y
x \circ y
x \leadsto y
x \implies y
x \iff y
x \equiv y
x \cdots y
""".split('\n')
E=[e for e in E if e.strip()]
U += r"""CONSTANT a, b(_), _ + _, - _
CONSTANTS a, b
CONSTANT a(_, _)
CONSTANT _ \prec _
CONSTANT a(x)
CONSTANT a(_,)
CONSTANT
CONSTANT a b
CONSTANT _ ^+
CONSTANT ~ _
CONSTANT [] _
CONSTANT ENABLED _
VARIABLE x, y
VARIABLES x
VARIABLE
VARIABLE x,
VARIABLE x(_)
VARIABLE _ + _
ASSUME x
ASSUME N == x
ASSUMPTION x
AXIOM x
ASSUME
THEOREM x
THEOREM N == x
LEMMA N == x
PROPOSITION x
COROLLARY x
THEOREM x PROOF OBVIOUS
THEOREM x PROOF OMITTED
THEOREM x BY DEF y
THEOREM x OBVIOUS
THEOREM x <1>1. QED
RECURSIVE R(_)
RECURSIVE R(_), Q(_, _)
RECURSIVE R
RECURSIVE R(_) R(n) == n
LOCAL a == 1
LOCAL INSTANCE M
LOCAL CONSTANT a
LOCAL THEOREM x
LOCAL VARIABLE x
LOCAL LOCAL a == 1
INSTANCE M
INSTANCE M WITH a <- 1
INSTANCE M WITH a <- 1, b <- 2
INSTANCE M WITH
INSTANCE M WITH a = 1
INSTANCE M WITH a <- 1,
INSTANCE
INSTANCE M, N
INSTANCE M WITH + <- -
INSTANCE M WITH a <- b WITH c <- d
N == INSTANCE M
N(x) == INSTANCE M WITH a <- x
LOCAL N == INSTANCE M
N(x) == INSTANCE M WITH a <- x, b <- x
N[x \in S] == INSTANCE M
a + b == 1
a \prec b == 1
a ## b == 1
- a == 1
-. a == 1
~ a == 1
a^+ == 1
a' == 1
a ^* == 1
a == b == c
f[x \in S] == 1
f[x \in S, y \in T] == 1
f[x, y \in S] == 1
f[<<a, b>> \in S] == 1
f[x] == 1
f[x \in S] = 1
F(f(_)) == 1
F(_ + _) == 1
F(a, a) == 1
F() == 1
F(1) == 1
F(a,) == 1
a(x, y) == x
a(x)(y) == x
a == 1 a == 2
a == 1
b == 1 + 
a ==
== 1
a = 1
a == IF x THEN y
a == /\ x /\ y
a == \/ x
a == /\
a == INSTANCE M
a == LET b == 1 IN b
x \in S == 1
1 == 1
"s" == 1
TRUE == 1
x.y == 1
a ! b == 1
a \o b == 1
a \in b == 1
a => b == 1
a /\ b == 1
a . b == 1
a ' b == 1
a [] b == 1
a <> == 1
[] a == 1
<> a == 1
ENABLED a == 1
UNCHANGED a == 1
SUBSET a == 1
UNION a == 1
DOMAIN a == 1
\lnot a == 1
-a == 1
a - b == 1
a -- b == 1
a $ b == 1
a (+) b == 1
a (\X) b == 1
a \X b == 1
a .. b == 1
a ... b == 1
a / b == 1
a ^ b == 1
a ^^ b == 1
a @@ b == 1
a :> b == 1
a <: b == 1
a := b == 1
a ::= b == 1
a |- b == 1
a -+-> b == 1
a ~> b == 1
a <=> b == 1
a % b == 1
a | b == 1
a & b == 1
a ?? b == 1
a !! b == 1
a ** b == 1
a ++ b == 1
a || b == 1
a && b == 1
a // b == 1
a %% b == 1
a $$ b == 1
a < b == 1
a > b == 1
a <= b == 1
a >= b == 1
a =< b == 1
a # b == 1
a /= b == 1
a = b == 1
EXTENDS A
EXTENDS A, B
------------
----------------------------------
x
a == 1 ----
==== 
(* c *) a == 1
a == 1 \* c
a == (* c *) 1
a == (* (* n *) *) 1
a == (* unterminated 1
a == 1 *)
a == \* c
 1
""".split('\n')
U=[u for u in U if u.strip()]
M += [
 "---- MODULE {N} ----\n====",
 "--- MODULE {N} ---\n====",
 "----- MODULE {N} -----\n====",
 "---- MODULE {N} ----\n===",
 "---- MODULE {N} ----\n======",
 "---- MODULE {N} ----\nx == 1",
 "---- MODULE {N} ----\nEXTENDS A\n====",
 "---- MODULE {N} ----\nEXTENDS A\nEXTENDS B\n====",
 "---- MODULE {N} ----\nx == 1\nEXTENDS A\n====",
 "---- MODULE {N} ----\nEXTENDS\n====",
 "---- MODULE {N} ----\nEXTENDS A,\n====",
 "---- MODULE {N} ----\n====\ngarbage ((( here",
 "garbage\n---- MODULE {N} ----\n====",
 "---- MODULE {N} ----\n---- MODULE I ----\nx == 1\n====\n====",
 "---- MODULE {N} ----\n---- MODULE I ----\n====\ny == 2\n====",
 "---- MODULE {N} ----\n---- MODULE I ----\n====",
 "---- MODULE {N} ----\nx == 1\n----\ny == 2\n----------\n====",
 "---- MODULE {N} ---- x == 1\n====",
 "---- MODULE {N} ----EXTENDS A\n====",
 "---- MODULE {N} ----\nx == 1 ==== y",
 "---- MODULE ----\n====",
 "---- MODULE {N} \n====",
 "MODULE {N}\n====",
 "---- module {N} ----\n====",
 "---- MODULE {N} ----\n==== \n",
 "(* c *)\n---- MODULE {N} ----\n====",
 "\\* c\n---- MODULE {N} ----\n====",
 "---- MODULE {N} ----\n(* unterminated\n====",
 "---- MODULE {N} ----\nx == \"unterminated\n====",
 "---- MODULE {N} ----\nx == 1 ¬\n====",
 "---- MODULE {N} ----\nx == 1 \u2227 2\n====",
 "---- MODULE {N} ----\nx == 1\t+\t2\n====",
 "---- MODULE {N} ----\r\nx == 1\r\n====\r\n",
 "---- MODULE {N} ----\nx==1\n====",
 "---- MODULE {N} ----\nx  ==  1\n====",
 "---- MODULE {N} ----\nx\n==\n1\n====",
 "---- MODULE {N} ----\nEXTENDS Naturals\nx == 1\n====",
 "---- MODULE {N} ----\nEXTENDS Naturals, Naturals\n====",
]
cases=[]
for e in E: cases.append(('expr',e))
for u in U: cases.append(('unit',u))
for m in M: cases.append(('mod',m))
for i,(k,t) in enumerate(cases):
    if k=='expr': body=f'---- MODULE M{i} ----\nVARIABLES x, y, z, S, T, f, r\nDef == {t}\n====\n'
    elif k=='unit': body=f'---- MODULE M{i} ----\n{t}\n====\n'
    else: body=t.replace('{N}',f'M{i}')+'\n'
    open(f'm/M{i}.tla','w',newline='').write(body)
json.dump(cases,open('mcases.json','w'))
print(len(cases))
