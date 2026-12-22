"""gen_names.py OUT N [SEED]: random modules exercising scoping rules, for names_cmp.py.

Most references are to names in scope with the right number of arguments, so that a module has
few errors and each rule is seen on its own.
"""
import os
import random
import sys

NAMES = ["a", "b", "c", "d", "x", "y", "F", "G"]


class Gen:
    def __init__(self, rng, libs):
        self.r = rng
        self.libs = libs            # name -> (params, exported {name: arity})
        self.scope = [{}]

    def p(self, prob):
        return self.r.random() < prob

    def visible(self):
        return {k: v for s in self.scope for k, v in s.items()}

    def fresh(self, strict=0.93):
        seen = self.visible()
        free = [n for n in NAMES + ["n%d" % i for i in range(9)] if n not in seen]
        return self.r.choice(free if free and self.p(strict) else NAMES)

    def declare(self, name, params=()):
        self.scope[-1][name] = tuple(params)

    def lam(self, n):
        self.scope.append({})
        ps = []
        for _ in range(n):
            ps.append(self.fresh())
            self.declare(ps[-1])
        s = "LAMBDA %s : %s" % (", ".join(ps), self.expr(0))
        self.scope.pop()
        return s

    def arg(self, arity, d):
        if arity == 0 and self.p(0.98):
            return self.expr(d)
        arity = arity or 1
        ops = [n for n, ps in self.visible().items() if len(ps) == arity and not any(ps)]
        k = self.r.random()
        if ops and k < 0.6:
            return self.r.choice(ops)
        if k < 0.9:
            return self.lam(arity if self.p(0.93) else arity + 1)
        return self.r.choice(["+", "-", "=", "a", "F", "1", "\\cup"])

    def ref(self, d):
        if self.p(0.04):
            return self.r.choice(NAMES)
        vis = [(n, ps) for n, ps in self.visible().items() if d > 0 or not ps]
        if not vis:
            return "1"
        n, ps = self.r.choice(vis)
        if ps and self.p(0.97):
            ps = ps if self.p(0.96) else ps[1:]
            return "%s(%s)" % (n, ", ".join(self.arg(a, d - 1) for a in ps)) if ps else n
        return n

    def bounds(self, n):
        doms = [self.expr(0) for _ in range(n)]
        out = []
        for dom in doms:
            if self.p(0.2):
                u, v = self.fresh(), None
                self.declare(u)
                v = self.fresh()
                self.declare(v)
                out.append("<<%s, %s>> \\in %s" % (u, v, dom))
            else:
                u = self.fresh()
                self.declare(u)
                out.append("%s \\in %s" % (u, dom))
        return ", ".join(out)

    def expr(self, d=2):
        if d <= 0 or self.p(0.3):
            return self.ref(d) if self.p(0.8) else self.r.choice(["1", '"s"', "TRUE", "{}"])
        k = self.r.randrange(14)
        self.scope.append({})
        try:
            if k == 0:
                return "(%s %s %s)" % (self.expr(d - 1), self.r.choice(["=", "\\in", "+", "\\cup", "/\\", "\\o"]), self.expr(d - 1))
            if k == 1:
                b = self.bounds(self.r.randint(1, 2))
                return "(\\A %s : %s)" % (b, self.expr(d - 1))
            if k == 2:
                b = self.bounds(self.r.randint(1, 2))
                return "[%s |-> %s]" % (b, self.expr(d - 1))
            if k == 3:
                b = self.bounds(1)
                return "{%s : %s}" % (b, self.expr(d - 1))
            if k == 4:
                b = self.bounds(1)
                return "{%s : %s}" % (self.expr(d - 1), b)
            if k == 5:
                b = self.bounds(1)
                return "(CHOOSE %s : %s)" % (b, self.expr(d - 1))
            if k in (6, 7, 8):
                ds = "\n    ".join(self.definition(d - 1) for _ in range(self.r.randint(1, 3)))
                return "(LET %s\n  IN %s)" % (ds, self.expr(d - 1))
            if k == 9:
                at = "@" if self.p(0.6) else self.expr(d - 1)
                return "[%s EXCEPT ![%s] = %s]" % (self.ref(d), self.expr(d - 1), at)
            if k == 10:
                return "[%s |-> 1, %s |-> %s]" % (self.r.choice("pq"), self.r.choice("rstuvq"), self.expr(d - 1))
            if k == 11:
                return "(IF %s THEN %s ELSE %s)" % (self.expr(d - 1), self.expr(d - 1), "@" if self.p(0.03) else self.expr(d - 1))
            if k == 12:
                v = self.fresh()
                self.declare(v)
                return "(\\E %s : %s)" % (v, self.expr(d - 1))
            return "%s[%s]" % (self.ref(0), ", ".join(self.expr(0) for _ in range(self.r.randint(1, 2))))
        finally:
            self.scope.pop()

    def params(self):
        ps, ar = [], []
        for _ in range(self.r.choice([0, 0, 1, 1, 2])):
            n, a = self.fresh(), self.r.choice([0, 0, 0, 1])
            self.declare(n, (0,) * a)
            ps.append(n + "(_)" * a)
            ar.append(a)
        return "(%s)" % ", ".join(ps) if ps else "", ar

    def definition(self, d, top=False):
        local = "LOCAL " if top and self.p(0.1) else ""
        k = self.r.random()
        if k < 0.12 and self.libs:
            return self.instance(local, d)
        if k < 0.2:
            n, a = self.fresh(), self.r.randint(0, 2)
            self.declare(n, (0,) * a)
            ps = ["p%d" % i for i in range(a if self.p(0.9) else 1)]
            decl = "RECURSIVE %s%s" % (n, "(%s)" % ", ".join("_" * a) if a else "")
            if self.p(0.08):
                return decl
            other = "\n" + self.definition(d - 1) if self.p(0.2) else ""
            self.scope.append({p: () for p in ps})
            body = self.expr(d)
            self.scope.pop()
            return "%s%s\n%s%s == %s" % (decl, other, n, "(%s)" % ", ".join(ps) if ps else "", body)
        n = self.fresh()
        self.scope.append({})
        if k < 0.35:
            b = self.bounds(self.r.randint(1, 2))
            if self.p(0.6):
                self.declare(n)
            s = "%s%s[%s] == %s" % (local, n, b, self.expr(d))
            ar = []
        else:
            ps, ar = self.params()
            s = "%s%s%s == %s" % (local, n, ps, self.expr(d))
        self.scope.pop()
        self.declare(n, ar)
        return s

    def instance(self, local, d):
        m = self.r.choice(list(self.libs))
        params, exports = self.libs[m]
        named = self.p(0.6)
        self.scope.append({})
        ps, ar = self.params() if named and self.p(0.4) else ("", [])
        subs = []
        for q, a in params.items():
            if q not in self.visible() and self.p(0.97) or self.p(0.4):
                subs.append("%s <- %s" % (q, self.arg(a, d - 1) if a else self.expr(d - 1)))
        if self.p(0.04):
            subs.append("%s <- 1" % self.r.choice(NAMES))
        self.scope.pop()
        with_ = " WITH " + ", ".join(subs) if subs else ""
        if not named:
            for e, sig in exports.items():
                self.scope[-1].setdefault(e, sig)
            return "%sINSTANCE %s%s" % (local, m, with_)
        n = self.fresh()
        if not ar:
            for e, sig in exports.items():
                self.declare("%s!%s" % (n, e), sig)
        extra = ""
        if ar and self.p(0.8) and exports:
            e, sig = self.r.choice(list(exports.items()))
            if "!" not in e:
                u = self.fresh()
                args = lambda sig: "(%s)" % ", ".join(self.arg(a, 0) for a in sig) if sig else ""
                extra = "\n%s == %s%s!%s%s" % (u, n, args(ar), e, args(sig))
                self.declare(u)
        if self.p(0.95):
            self.scope[-1].setdefault(n, ())
            del self.scope[-1][n]
        return "%s%s%s == INSTANCE %s%s%s" % (local, n, ps, m, with_, extra)

    def assertion(self):
        if self.p(0.6):
            return self.expr(1), {}
        self.scope.append({})
        items = []
        for _ in range(self.r.randint(1, 2)):
            if self.p(0.6):
                dom = " \\in " + self.expr(0) if self.p(0.5) else ""
                n = self.fresh()
                self.declare(n)
                items.append("NEW " + n + dom)
            else:
                items.append(self.expr(0))
        s = "ASSUME %s PROVE %s" % (", ".join(items), self.expr(1))
        return s, self.scope.pop()

    def leaf(self):
        facts = [self.fact() for _ in range(self.r.randint(0, 2))]
        defs = [n for n, ps in self.visible().items()]
        d = " DEF " + self.r.choice(defs) if defs and self.p(0.3) else ""
        return "BY %s%s" % (", ".join(facts), d) if facts or d else "OBVIOUS"

    def fact(self):
        steps = [n for n in self.visible() if n.startswith("<")]
        return self.r.choice(steps) if steps and self.p(0.6) else self.expr(0)

    def proof(self, level=1):
        self.scope.append({})
        lines = []
        for i in range(self.r.randint(1, 3)):
            lab = "<%d>%d" % (level, i if self.p(0.95) else 0)
            k, new, after = self.r.randrange(8), {}, {}
            takes_proof = True
            if k <= 2:
                s, new = self.assertion()
            elif k == 3:
                s, after = self.assertion()
                s = "SUFFICES " + s
            elif k == 4:
                self.scope.append({})
                b = self.bounds(1)
                s = "PICK %s : %s" % (b, self.expr(0))
                after = self.scope.pop()
            elif k == 5:
                s, takes_proof = "TAKE " + self.bounds(1), False
            elif k == 6:
                s, takes_proof = "DEFINE " + self.definition(1), False
                lab = "<%d>" % level if self.p(0.7) else lab
            else:
                s, takes_proof = self.r.choice(["HAVE ", "WITNESS ", "USE ", "HIDE "]) + self.fact(), False
                lab = "<%d>" % level if self.p(0.7) else lab
            line = "%s %s" % (lab, s)
            if not lab.endswith(">"):
                self.declare(lab)
            if takes_proof:
                self.scope.append(new)
                line += "\n" + (self.proof(level + 1) if level < 2 and self.p(0.3) else self.leaf())
                self.scope.pop()
            self.scope[-1].update(after)
            lines.append(line)
        lines.append("<%d> QED %s" % (level, self.leaf()))
        self.scope.pop()
        return "\n".join(lines)

    def unit(self):
        k = self.r.random()
        if k < 0.12:
            n, a = self.fresh(), self.r.choice([0, 0, 1, 2])
            self.declare(n, (0,) * a)
            return "CONSTANT %s%s" % (n, "(%s)" % ", ".join("_" * a) if a else "")
        if k < 0.2:
            n = self.fresh()
            self.declare(n)
            return "VARIABLE " + n
        if k < 0.25:
            s = self.expr(1)
            n = self.fresh()
            self.declare(n)
            return "ASSUME %s == %s" % (n, s)
        if k < 0.42:
            s, new = self.assertion()
            n = self.fresh()
            self.declare(n)
            self.scope.append(new)
            pf = self.proof() if self.p(0.7) else self.leaf()
            self.scope.pop()
            return "THEOREM %s == %s\n%s" % (n, s, pf)
        if k < 0.47:
            inner = Gen(self.r, dict(self.libs))
            inner.scope = self.scope + [{}]
            name = self.r.choice(["Inner", "Inner2", "Sequences"])
            body = "\n".join(inner.unit() for _ in range(self.r.randint(1, 2)))
            decls = {n: ps for n, ps in inner.scope[-1].items()}
            if "RECURSIVE" not in body and "LOCAL" not in body:
                consts = {n: 0 for n in decls if "VARIABLE " + n in body.split("\n")}
                self.libs[name] = (consts, {n: p for n, p in decls.items() if n not in consts and "CONSTANT " + n not in body})
            return "---- MODULE %s ----\n%s\n====" % (name, body)
        return self.definition(2, top=True)


LIBS = {
    "LibA": ("CONSTANT a, F(_)\nVARIABLE x\nb == a\nG(p, Q(_)) == Q(F(p)) = x\nLOCAL y == 1\n"
             "THEOREM thA == b = x",
             ({"a": 0, "F": 1, "x": 0}, {"b": (), "G": (0, 1)})),
    "LibB": ("EXTENDS Naturals\nCONSTANT c\nd == c + 1\nk(z) == z", ({"c": 0}, {"d": (), "k": (0,)})),
    "LibC": ("I(c) == INSTANCE LibB\nJ == INSTANCE LibB WITH c <- 1\ne == I(1)!d", ({}, {"e": (), "J!d": (), "J!k": (0,)})),
    "LibD": ("EXTENDS LibB\ny == d", ({"c": 0}, {"d": (), "k": (0,), "y": ()})),
}


def main():
    out, n = sys.argv[1], int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    os.makedirs(out, exist_ok=True)
    for name, (body, _) in LIBS.items():
        with open(f"{out}/{name}.tla", "w") as f:
            f.write(f"---- MODULE {name} ----\n{body}\n====\n")
    for i in range(n):
        g = Gen(random.Random(seed * 1000003 + i), {k: v[1] for k, v in LIBS.items()})
        extends = g.r.sample(["Naturals", "Integers", "Sequences", "LibB", "LibC", "LibD"], g.r.randint(0, 3))
        for e in extends:
            if e in LIBS:
                params, exports = LIBS[e][1]
                g.scope[0].update({p: (0,) * a for p, a in params.items()})
                g.scope[0].update(exports)
        units = [g.unit() for _ in range(g.r.randint(2, 6))]
        head = "EXTENDS %s\n" % ", ".join(extends) if extends else ""
        with open(f"{out}/N{i:05}.tla", "w") as f:
            f.write(f"---- MODULE N{i:05} ----\n{head}" + "\n".join(units) + "\n====\n")


main()
