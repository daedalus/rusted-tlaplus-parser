"""gen_levels.py OUT N [SEED]: random modules exercising level checking, for names_cmp.py --levels.

All names resolve, so the only errors are about levels. Expressions aim for a given level and miss
it now and then, so that most modules have few errors.
"""
import os
import random
import sys

LEVELS = range(4)  # constant, state, action, temporal


class Gen:
    def __init__(self, rng, prefix="", others=()):
        self.r = rng
        self.prefix = prefix
        self.others = others  # modules that can be instantiated: (name, constants, variables, exports)
        # name -> (parameter arities, rough level)
        self.scope = {}
        self.count = 0

    def p(self, prob):
        return self.r.random() < prob

    def fresh(self, kind="n"):
        self.count += 1
        return "%s%s%d" % (self.prefix, kind, self.count)

    def with_vars(self, names, make):
        saved = dict(self.scope)
        for n in names:
            self.scope[n] = ((), 0)
        out = make()
        self.scope = saved
        return out

    def operator(self, arity, level):
        ops = [n for n, (ps, l) in self.scope.items() if len(ps) == arity and not any(ps)]
        k = self.r.random()
        if ops and k < 0.55:
            return self.r.choice(ops)
        if k < 0.88:
            names = [self.fresh("l") for _ in range(arity)]
            return "LAMBDA %s : %s" % (", ".join(names), self.with_vars(names, lambda: self.expr(2, level)))
        return self.r.choice(["'", "ENABLED", "UNCHANGED", "SUBSET", "\\neg"] if arity == 1 else ["+", "=", "\\cup", "=>", "~>", "\\cdot"])

    def ref(self, d, level):
        fits = [(n, ps) for n, (ps, l) in self.scope.items() if l <= level and (d > 0 or not ps)]
        if not fits:
            return self.r.choice(["1", "TRUE"])
        n, ps = self.r.choice(fits)
        if not ps:
            return n
        args = [self.operator(a, level) if a else self.expr(d - 1, level) for a in ps]
        return "%s(%s)" % (n, ", ".join(args))

    def expr(self, d, level):
        if self.p(0.04):
            level = self.r.choice(LEVELS)
        if d <= 0 or self.p(0.25):
            return self.ref(d, level)
        e = lambda l=None: self.expr(d - 1, level if l is None else l)
        low = min(level, 2)
        k = self.r.randrange(100)
        if k < 30:
            special = [
                [lambda: e(0)],
                [lambda: "(ENABLED %s)" % e(2), lambda: e(1)],
                [lambda: "(%s)'" % e(1), lambda: "(UNCHANGED %s)" % e(1), lambda: "((%s) \\cdot (%s))" % (e(2), e(2)),
                 lambda: "[%s]_(%s)" % (e(2), e(1)), lambda: "<<%s>>_(%s)" % (e(2), e(1))],
                [lambda: "[](%s)" % e(self.r.choice([1, 3])), lambda: "<>(%s)" % e(self.r.choice([1, 3])),
                 lambda: "[][%s]_(%s)" % (e(2), e(1)), lambda: "<><<%s>>_(%s)" % (e(2), e(1)),
                 lambda: "((%s) ~> (%s))" % (e(self.r.choice([1, 3])), e(1)),
                 lambda: "((%s) -+-> (%s))" % (e(3), e(self.r.choice([1, 3]))),
                 lambda: "WF_(%s)(%s)" % (e(1), e(2)), lambda: "SF_(%s)(%s)" % (e(1), e(2))],
            ][level]
            return self.r.choice(special)()
        if k < 60:
            return self.ref(d, level)
        v = self.fresh("b")
        w = self.fresh("b")
        body = lambda l, *names: self.with_vars(names, lambda: self.expr(d - 1, l))
        other = level if level < 3 else self.r.choice([0, 1, 1, 3])
        return self.r.choice([
            lambda: "((%s) %s (%s))" % (e(), self.r.choice(["/\\", "\\/", "=>", "<=>"]), e(other)),
            lambda: "((%s) %s (%s))" % (e(low), self.r.choice(["=", "+", "\\in", "\\cup"]), e(low)),
            lambda: "(~(%s))" % e(),
            lambda: "(\\%s %s \\in %s : %s)" % (self.r.choice("AE"), v, e(low if level < 3 else other), body(level, v)),
            lambda: "(\\A %s : %s)" % (v, body(level, v)),
            lambda: "(\\EE %s : %s)" % (v, body(level, v)),
            lambda: "(CHOOSE %s \\in %s : %s)" % (v, e(low), body(low, v)),
            lambda: "{%s \\in %s : %s}" % (v, e(low), body(low, v)),
            lambda: "{%s : %s \\in %s}" % (body(low, v), v, e(low)),
            lambda: "[%s, %s \\in %s |-> %s]" % (v, w, e(low), body(level, v, w)),
            lambda: "[%s -> %s]" % (e(low), e(low)),
            lambda: "(%s)[%s]" % (e(low), e(low)),
            lambda: "[a |-> %s, b |-> %s]" % (e(), e()),
            lambda: "[a : %s]" % e(low),
            lambda: "[(%s) EXCEPT ![%s] = %s, !.a = @ + %s]" % (e(low), e(low), e(low), e(low)),
            lambda: "<<%s, %s>>" % (e(low), e(low)),
            lambda: "(IF %s THEN %s ELSE %s)" % (e(low), e(), e()),
            lambda: "(CASE %s -> %s [] OTHER -> %s)" % (e(low), e(), e()),
            lambda: "(%s).a" % e(low),
            lambda: self.let(d, level),
        ])()

    def let(self, d, level):
        saved = dict(self.scope)
        defs = [self.definition(d - 1) for _ in range(self.r.choice([1, 1, 2]))]
        if self.others and self.p(0.2):
            defs.append(self.instance(1))
        out = "(LET %s IN %s)" % (" ".join(defs), self.expr(d - 1, level))
        self.scope = saved
        return out

    def params(self):
        ps = []
        for _ in range(self.r.choice([0, 0, 1, 1, 2, 3])):
            arity = self.r.choice([0, 0, 0, 1, 1, 2])
            ps.append((self.fresh("p"), arity))
        return ps

    def head(self, name, ps):
        return "%s%s" % (name, "(%s)" % ", ".join(p + ("(%s)" % ", ".join("_" * a) if a else "") for p, a in ps) if ps else "")

    def body(self, ps, d, level, extra=()):
        saved = dict(self.scope)
        self.scope.update({p: ((0,) * a, 0) for p, a in ps})
        self.scope.update(extra)
        out = self.expr(d, level)
        # use operator parameters, preferably on other parameters
        for p, a in ps:
            if a and self.p(0.7):
                args = [self.expr(1, level) for _ in range(a)]
                plain = [q for q, b in ps if not b]
                if plain and self.p(0.6):
                    args[0] = self.r.choice(plain)
                out = "<<%s, %s(%s)>>" % (out, p, ", ".join(args))
        self.scope = saved
        return out

    def definition(self, d):
        name, level = self.fresh("d"), self.r.choice([0, 1, 1, 2, 2, 3])
        k = self.r.random()
        if k < 0.1:
            v = self.fresh("b")
            body = self.body([(v, 0)], d, min(level, 2), {name: ((), 0)})
            out = "%s[%s \\in %s] == %s" % (name, v, self.expr(1, min(level, 2)), body)
            self.scope[name] = ((), level)
            return out
        ps = self.params()
        if k < 0.25:
            other = self.fresh("d")
            qs = self.params()
            both = {name: (tuple(a for _, a in ps), 0), other: (tuple(a for _, a in qs), 0)}
            two = self.p(0.4)
            if not two:
                del both[other]
            decl = "RECURSIVE " + ", ".join(self.decl(n, x[0]) for n, x in both.items())
            out = [decl, "%s == %s" % (self.head(name, ps), self.body(ps, d, level, both))]
            if two:
                out.append("%s == %s" % (self.head(other, qs), self.body(qs, d, level, both)))
            self.scope.update({n: (x[0], level) for n, x in both.items()})
            return "\n".join(out)
        out = "%s == %s" % (self.head(name, ps), self.body(ps, d, level))
        self.scope[name] = (tuple(a for _, a in ps), level)
        return out

    @staticmethod
    def decl(name, arities):
        return name + ("(%s)" % ", ".join("_" for _ in arities) if arities else "")

    def instance(self, d):
        module, constants, variables, exports = self.r.choice(self.others)
        ps = self.params() if self.p(0.4) else []
        saved = dict(self.scope)
        self.scope.update({p: ((0,) * a, 0) for p, a in ps})
        subs = []
        for c, a in constants:
            level = self.r.choice([0, 0, 0, 0, 1, 2])
            subs.append("%s <- %s" % (c, self.operator(a, level) if a else self.expr(d, level)))
        subs += ["%s <- %s" % (v, self.expr(d, 1)) for v in variables]
        self.scope = saved
        name = self.fresh("I")
        arities = tuple(a for _, a in ps)
        for e, (qs, level) in exports.items():
            if not ps:
                self.scope["%s!%s" % (name, e)] = (qs, level)
        return "%s == INSTANCE %s%s" % (self.head(name, ps), module, " WITH " + ", ".join(subs) if subs else "")

    def proof(self, d, n=1):
        steps = []
        for _ in range(self.r.choice([1, 2, 3])):
            level = self.r.choice(LEVELS)
            v = self.fresh("b")
            e = lambda l=None: self.expr(1, level if l is None else l)
            sub = "\n" + self.proof(d - 1, n + 1) if d > 0 and self.p(0.4) else ""
            low = min(level, 2)
            body = lambda: self.with_vars([v], lambda: self.expr(1, level))
            text, provable = self.r.choice([
                (lambda: e(), True), (lambda: "SUFFICES " + e(), True), (lambda: "CASE " + e(), True),
                (lambda: "HAVE " + e(), False), (lambda: "TAKE %s \\in %s" % (v, e(low)), False),
                (lambda: "WITNESS " + e(low), False),
                (lambda: "PICK %s \\in %s : %s" % (v, e(low), body()), True),
                (lambda: "USE " + e(), False), (lambda: "(%s) = (%s)\n<%d> @ = %s" % (e(low), e(low), n, e(low)), True),
                (lambda: "ASSUME NEW %s \\in %s, %s PROVE %s" % (v, e(low), e(), body()), True),
            ])
            steps.append("<%d> %s%s" % (n, text(), sub if provable else ""))
        sub = "\n" + self.proof(d - 1, n + 1) if d > 0 and self.p(0.5) else ""
        steps.append("<%d> QED%s" % (n, sub))
        return "\n".join(steps)

    def module(self, name, size, with_variables, d=3):
        constants = [(self.fresh("C"), a) for a in self.r.choices([0, 0, 1, 2], k=self.r.choice([1, 2, 3]))]
        variables = [self.fresh("v") for _ in range(self.r.choice([1, 2]))] if with_variables else []
        self.scope.update({c: ((0,) * a, 0) for c, a in constants})
        self.scope.update({v: ((), 1) for v in variables})
        out = ["---- MODULE %s ----" % name, "EXTENDS Naturals"]
        out.append("CONSTANTS " + ", ".join(self.decl(c, (0,) * a) for c, a in constants))
        if variables:
            out.append("VARIABLES " + ", ".join(variables))
        before = set(self.scope)
        for _ in range(size):
            k = self.r.random()
            if k < 0.6:
                out.append(self.definition(d))
            elif k < 0.75 and self.others:
                out.append(self.instance(2))
            elif k < 0.8:
                out.append("ASSUME " + self.expr(d, 0))
            elif k < 0.92:
                level = self.r.choice(LEVELS)
                goal = self.expr(d, level)
                if self.p(0.3):
                    v = self.fresh("b")
                    kind = self.r.choice(["NEW", "NEW STATE", "NEW ACTION", "NEW TEMPORAL"])
                    bound = " \\in " + self.expr(1, min(level, 2)) if kind == "NEW" else ""
                    goal = "ASSUME %s %s%s, %s PROVE %s" % (kind, v, bound, self.expr(1, level),
                                                             self.with_vars([v], lambda: self.expr(1, level)))
                out.append("THEOREM %s%s" % (goal, "\n" + self.proof(1) if self.p(0.5) else ""))
        out.append("====")
        exports = {n: s for n, s in self.scope.items() if n not in before and "!" not in n}
        return "\n".join(out) + "\n", (name, constants, variables, exports)


def main():
    out, n = sys.argv[1], int(sys.argv[2])
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 0)
    os.makedirs(out, exist_ok=True)

    def write(name, text):
        with open(os.path.join(out, name + ".tla"), "w") as f:
            f.write(text)

    libs = []
    for i in range(max(4, n // 25)):
        text, info = Gen(rng, "L").module("Lib%d" % i, rng.randint(1, 4), rng.random() < 0.4, 2)
        write("Lib%d" % i, text)
        libs.append(info)
    for i in range(n):
        text, _ = Gen(rng, "", rng.sample(libs, 2)).module("M%d" % i, rng.randint(2, 6), rng.random() < 0.8)
        write("M%d" % i, text)


main()
