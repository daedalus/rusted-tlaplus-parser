"""gen_labels.py [--levels] OUT N [SEED]: random modules with labels and subexpression selectors, for
names_cmp.py.

Expressions are built together with a tree of their selectable parts. References such as `D1(2)!lab(3)!1`
follow that tree and mostly stay valid; now and then a step, an argument or a label is wrong. With --levels all names and selectors are valid, but
expressions contain variables, primes and temporal operators; for names_cmp.py --levels.
"""
import os
import random
import sys


class Node:
    """An expression. `kids` are its operands, `bound` the number of variables around `body`."""

    def __init__(self, text, kids=(), bound=0, body=None, lets=None, label=None, case=False, lam=None, ap=False):
        self.text, self.kids, self.bound, self.body = text, list(kids), bound, body
        self.lets, self.label, self.case, self.lam, self.ap = lets or {}, label, case, lam, ap


class Def:
    def __init__(self, name, arity, body):
        self.name, self.arity, self.body = name, arity, body


class Gen:
    def __init__(self, rng, levels=False):
        self.r = rng
        self.levels = levels
        self.n = 0
        self.defs = []
        self.vars = []          # variables that expressions may use
        self.open = None        # variables a label must list, or None outside definitions
        self.wrong = 0 if levels else rng.choice([0, 0, 0.02, 0.05])

    def p(self, x):
        return self.r.random() < x

    def fresh(self, prefix):
        self.n += 1
        return prefix + str(self.n)

    # ---------- expressions ----------
    def bind(self, names, make):
        self.vars += names
        if self.open is not None:
            self.open += names
        out = make()
        for _ in names:
            self.vars.pop()
            if self.open is not None:
                self.open.pop()
        return out

    def label(self, d, make=None):
        names = list(self.open or [])
        self.r.shuffle(names)
        if self.p(self.wrong * 2):
            k = self.r.randrange(4)
            if k == 0 and names:
                names.pop()
            elif k == 1 and names:
                names.append(names[0])
            else:
                names.append(self.r.choice(self.vars + ["c", "undefined"]))
        saved, self.open = self.open, None if self.open is None else []
        body = (make or self.expr)(d - 1)
        self.open = saved
        lab = self.r.choice(["la", "lb"]) if self.p(self.wrong * 2) else self.fresh("lab")
        head = lab + ("(%s)" % ", ".join(names) if names else "")
        return Node("%s :: %s" % (head, body.text), label=(lab, len(names)), body=body)

    def atom(self):
        if self.vars and self.p(0.6):
            return Node(self.r.choice(self.vars))
        if self.levels and self.p(0.4):
            if self.p(0.75):
                return Node("v")
            return Node("v'", [Node("v")])
        return Node(self.r.choice(["1", "2", "c", "TRUE", '"s"']))

    def paren(self, n):
        return Node("(%s)" % n.text, **{k: v for k, v in n.__dict__.items() if k != "text"})

    def expr(self, d):
        if d <= 0:
            return self.atom()
        if self.open is not None and self.p(0.3) or self.p(self.wrong / 2):
            return self.paren(self.label(d))
        e = lambda: self.expr(d - 1)
        if self.levels and self.p(0.12):
            return self.leveled(e)
        k = self.r.randrange(21)
        if k == 0:
            a, b = e(), e()
            return Node("(%s %s %s)" % (a.text, self.r.choice(["+", "=", "\\cup", "/\\", "=>", "\\in"]), b.text), [a, b])
        if k == 1:
            v = [e() for _ in range(self.r.randint(1, 3))]
            return Node(self.r.choice(["<<%s>>", "{%s}"]) % ", ".join("(%s)" % x.text for x in v), v)
        if k in (2, 3, 4):
            return self.binder(d)
        if k == 5:
            v = [e() for _ in range(3)]
            return Node("(IF %s THEN %s ELSE %s)" % tuple(x.text for x in v), v)
        if k == 6:
            arms = [Node("", [e(), e()]) for _ in range(self.r.randint(1, 3))]
            text = " [] ".join("%s -> %s" % (a.kids[0].text, a.kids[1].text) for a in arms)
            if self.p(0.4):
                arms.append(Node("", [None, e()]))
                text += " [] OTHER -> " + arms[-1].kids[1].text
            return Node("(CASE %s)" % text, arms, case=True)
        if k in (7, 8):
            return self.let(d)
        if k == 9:
            v = [e() for _ in range(self.r.randint(1, 2))]
            text = ", ".join("%s %s %s" % (f, "%s", x.text) for f, x in zip("ab", v))
            sep = self.r.choice(["|->", ":"])
            return Node("[" + text.replace("%s", sep) + "]", v)
        if k == 10:
            a, b = e(), e()
            return Node("[%s EXCEPT ![%s] = %s]" % (a.text, self.atom().text, self.plain(b)), [a])
        if k == 11:
            a, v = e(), [e() for _ in range(self.r.randint(1, 2))]
            arg = v[0] if len(v) == 1 else Node("", v)
            return Node("%s[%s]" % (self.wrap(a), ", ".join(x.text for x in v)), [a, arg])
        if k == 12:
            a = e()
            return Node("%s.f" % self.wrap(a), [a, Node("")])
        if k == 13:
            v = [e() for _ in range(self.r.randint(2, 3))]
            if self.p(0.5):
                return Node("(%s)" % " \\X ".join("(%s)" % x.text for x in v), v)
            return Node("[%s -> %s]" % (v[0].text, v[1].text), v[:2])
        if k == 14:
            v = [e() for _ in range(2)]
            return Node("[(%s)]_(%s)" % (v[0].text, v[1].text), v)
        if k == 15:
            a = e()
            return Node("(%s %s)" % (self.r.choice(["~", "SUBSET", "-", "DOMAIN"]), self.wrap(a)), [a])
        if k == 16:
            names = [self.fresh("x") for _ in range(2)]
            body = self.bind(names, e)
            lam = Node("LAMBDA %s : %s" % (", ".join(names), body.text), bound=2, body=body, lam=2)
            other = e()
            return Node("Apply(%s, %s)" % (lam.text, other.text), [lam, other])
        if k == 17 and self.p(0.3):
            other = e()
            return Node("Apply(%s, %s)" % (self.r.choice(["+", "Pair"]), other.text), [Node(""), other])
        if self.defs:
            return self.reference(d - 1)
        return e()

    def leveled(self, e):
        k = self.r.randrange(8)
        if k == 0:
            a, b = e(), e()
            return Node("(%s ~> %s)" % (self.wrap(a), self.wrap(b)), [a, b])
        if k == 1:
            a, b = e(), e()
            return Node("WF_(%s)(%s)" % (a.text, b.text), [a, b])
        if k == 2:
            names = [self.fresh("x")]
            body = self.bind(names, e)
            other = e()
            lam = Node("LAMBDA %s : %s" % (names[0], body.text), bound=1, body=body, lam=1)
            return Node("On(%s, %s)" % (lam.text, other.text), [lam, other])
        if k == 3:
            other = e()
            return Node("On(%s, %s)" % (self.r.choice(["ENABLED", "'", "Id", "Next", "UNCHANGED"]), other.text), [Node(""), other])
        a = e()
        if k in (4, 5):
            return Node("%s'" % self.wrap(a), [a])
        return Node("(%s %s)" % (self.r.choice(["[]", "<>", "ENABLED", "UNCHANGED"]), self.wrap(a)), [a])

    def plain(self, n):
        """Labels are not allowed inside EXCEPT."""
        return "1" if "::" in n.text and not self.p(self.wrong * 2) else n.text

    def wrap(self, n):
        return "(%s)" % n.text

    def binder(self, d):
        kind = self.r.randrange(6)
        names = [self.fresh("x") for _ in range(self.r.randint(1, 2))]
        doms = [self.expr(d - 2) for _ in names]
        one = kind in (3, 4)
        if one:
            doms = doms[:1]
            pattern = "<<%s>>" % ", ".join(names) if len(names) > 1 else names[0]
        elif len(names) > 1 and self.p(0.3):
            doms = doms[:1]
            pattern = None
            bounds = "%s \\in %s" % (", ".join(names), doms[0].text)
        else:
            pattern = None
            bounds = ", ".join("%s \\in %s" % (n, x.text) for n, x in zip(names, doms))
        body = self.bind(names, lambda: self.expr(d - 1))
        if kind == 5:
            text = "(\\E %s : %s)" % (", ".join(names), body.text)
            doms = []
        elif one:
            text = ["{%s \\in %s : %s}", "(CHOOSE %s \\in %s : %s)"][kind - 3] % (pattern, doms[0].text, body.text)
        else:
            text = ["(\\A %s : %s)", "[%s |-> %s]"][kind % 2] % (bounds, body.text)
            if kind == 2:
                text = "{%s : %s}" % (body.text, bounds)
        return Node(text, doms, bound=len(names), body=body)

    def let(self, d):
        lets, text = {}, ""
        saved = list(self.defs)
        for _ in range(self.r.randint(1, 2)):
            x = self.definition(self.fresh("g"), d - 1)
            text += x[1] + "\n"
            lets[x[0].name] = x[0]
            self.defs.append(x[0])
        body = self.expr(d - 1)
        self.defs = saved
        return Node("(LET %s IN %s)" % (text, body.text), [body], lets=lets)

    # ---------- references ----------
    def labels_in(self, n, out=None):
        """The labels that can follow the name of a definition or label with this body."""
        out = {} if out is None else out
        if n is None:
            return out
        if n.label:
            out[n.label[0]] = n
            return out
        for k in n.kids + [n.body]:
            self.labels_in(k, out)
        return out

    def args(self, count, d):
        if self.p(self.wrong):
            count += self.r.choice([-1, 1])
        return "(%s)" % ", ".join(self.expr(min(d, 1)).text for _ in range(count)) if count > 0 else ""

    def step(self, n, d):
        """One selector into `n`: (text, part) or None."""
        while n.label:
            n = n.body
        pick = []
        if n.case:
            arm = self.r.randrange(len(n.kids))
            j = self.r.randrange(2)
            if n.kids[arm].kids[j] or self.p(self.wrong):
                pick.append(("!%d!%d" % (arm + 1, j + 1), n.kids[arm].kids[j] or Node("")))
        elif n.kids:
            i = self.r.randrange(len(n.kids))
            names = [str(i + 1)] + ["<<"] * (i == 0) + [">>"] * (i == 1 and len(n.kids) == 2)
            pick.append(("!" + self.r.choice(names), n.kids[i]))
        if n.bound:
            pick += [("!" + self.args(n.bound, d) if self.p(1 - self.wrong) else "!@", n.body)] * 2
        return self.r.choice(pick) if pick else None

    def reference(self, d, prefix="", chosen=None):
        x = chosen or self.r.choice(self.defs)
        text, n = prefix + x.name + self.args(x.arity, d), x.body
        bare, arity = prefix.replace("(1)", "") + x.name.replace("(1)", ""), x.arity + ("(1)" in x.name)  # as an operator argument, without arguments
        if n is None:
            return Node(text)
        after_name = True
        for _ in range(self.r.randint(0, 5)):
            if self.p(self.wrong):
                junk = self.r.choice(["!1", "!2", "!3", "!<<", "!>>", "!@", "!(1)", "!:", "!la", "!lab%d" % self.r.randint(1, 9), "!0"])
                return Node(text + junk)
            labels = self.labels_in(n) if after_name else {}
            if labels and self.p(0.6):
                name = self.r.choice(sorted(labels))
                n = labels[name]
                text += "!" + name + self.args(n.label[1], d)
                bare, arity = bare + "!" + name, arity + n.label[1]
                n = n.body
                continue
            inner = n
            while inner.label:
                inner = inner.body
            if inner.lets and (not after_name or labels is not None) and self.p(0.7):
                g = self.r.choice(sorted(inner.lets))
                text += ("!:" if after_name else "") + "!" + g + self.args(inner.lets[g].arity, d)
                bare += ("!:" if after_name else "") + "!" + g
                arity += inner.lets[g].arity
                n, after_name = inner.lets[g].body, True
                continue
            s = self.step(n, d)
            if not s:
                break
            into = s[0][:2] in ("!(", "!@")
            bare, arity = bare + ("!@" if into else s[0]), arity + (n if not n.label else inner).bound * into
            text, n, after_name = text + s[0], s[1], False
        if after_name and self.p(0.1):
            text += "!:"
            bare += "!:"
        if n.lam:
            text += "!" + self.args(n.lam, d)
            bare, arity = bare + "!@", arity + n.lam
            n = n.body
        node = Node(text, [n])
        node.bare, node.arity = bare, arity
        return node

    # ---------- units ----------
    def definition(self, name, d):
        saved_vars, saved_open = self.vars, self.open
        function = self.p(0.2)
        params = [] if function else [self.fresh("p") for _ in range(self.r.choice([0, 0, 1, 2]))]
        self.vars = self.vars + params
        self.open = []
        if function:
            v = self.fresh("x")
            dom = self.atom()
            body = self.bind([v], lambda: self.expr(d))
            text = "%s[%s \\in %s] == %s" % (name, v, dom.text, body.text)
            node = Node("", [dom], bound=1, body=body)
        else:
            node = self.label(d) if self.p(0.2) else self.expr(d)
            text = "%s%s == %s" % (name, "(%s)" % ", ".join(params) if params else "", node.text)
        self.vars, self.open = saved_vars, saved_open
        return Def(name, len(params), node), text

    def assume_prove(self, d, depth=1):
        """ASSUME ... PROVE ...; returns the node and the names it declares."""
        items, kids, new, scope = [], [], [], len(self.vars)
        blocked = self.open
        for _ in range(self.r.randint(1, 3)):
            k = self.r.random()
            if k < 0.35:
                n = self.fresh("n")
                items.append("NEW " + n)
                kids.append(Node(""))
                self.vars.append(n)
                new.append(n)
                if depth > 1 and not self.p(self.wrong):
                    self.open = None
            elif k < 0.5 and depth < 3:
                inner, _ = self.assume_prove(d, depth + 1)
                if self.open is not None and self.p(0.5):
                    lab = self.fresh("lab")
                    items.append("%s :: %s" % (lab, inner.text))
                    kids.append(Node("", label=(lab, 0), body=inner))
                else:
                    items.append(inner.text)
                    kids.append(inner)
            else:
                kids.append(self.expr(d))
                items.append(kids[-1].text)
        kids.append(self.expr(d))
        self.open = blocked
        self.vars = self.vars[:scope]
        return Node("ASSUME %s PROVE %s" % (", ".join(items), kids[-1].text), kids, ap=True), new

    def fact(self):
        steps = [x for x in self.defs if x.name[0] in "<T"] or self.defs
        if not steps:
            return "TRUE"
        return self.reference(1, chosen=self.r.choice(steps)).text

    def proof(self, level, d):
        lines, before = [], list(self.defs)
        scope = list(self.vars)
        for i in range(1, self.r.randint(2, 4)):
            name = "<%d>%d" % (level, i)
            named = self.p(0.85)
            self.open = [] if named else None
            head = name if named else "<%d>" % level
            k = self.r.randrange(7)
            new, after = [], []
            if k in (0, 1):
                n, new = self.assume_prove(d)
                suffices = k == 1
                text = ("SUFFICES " if suffices else "") + n.text
                n = Node("", [n]) if suffices else n
                if suffices:
                    new, after = [], new
            elif k == 2:
                n = self.expr(d)
                text = self.r.choice(["CASE ", "HAVE ", "SUFFICES "]) + n.text
                n = Node("", [n])
            elif k == 3:
                v = self.fresh("x")
                dom = self.atom()
                body = self.bind([v], lambda: self.expr(d))
                text, after = "PICK %s \\in %s : %s" % (v, dom.text, body.text), [v]
                n = Node("", [dom], bound=1, body=body)
            elif k == 4:
                text, n = "WITNESS %s" % (self.atom().text), Node("")
            else:
                n = self.expr(d)
                text = n.text
            self.open = None
            line = "%s %s" % (head, text)
            step = Def(name, 0, n) if named else None
            if "HAVE" not in text and k != 4 and self.p(0.6):
                saved_vars, saved_defs = list(self.vars), list(self.defs)
                self.vars += new
                if step:
                    self.defs.append(step)
                if level < 3 and self.p(0.3):
                    line += "\n" + self.proof(level + 1, d)
                else:
                    line += " BY " + ", ".join(self.fact() for _ in range(self.r.randint(1, 2)))
                self.vars, self.defs = saved_vars, saved_defs
            self.vars += after
            if step:
                self.defs.append(step)
            lines.append(line)
        lines.append("<%d> QED BY %s" % (level, self.fact()))
        self.defs, self.vars = before, scope
        return "\n".join(lines)

    def theorem(self, d):
        name = self.fresh("T") if self.p(0.8) else None
        self.open = [] if name else None
        n, new = self.assume_prove(d) if self.p(0.5) else (self.expr(d), [])
        self.open = None
        text = "THEOREM %s%s" % (name + " == " if name else "", n.text)
        saved = list(self.vars)
        self.vars += new
        if name:
            self.defs.append(Def(name, 0, n))
        if self.p(0.7):
            text += "\nPROOF\n" + self.proof(1, d)
        self.vars = saved
        return text

    def units(self, count):
        out = []
        for _ in range(count):
            if self.p(0.75):
                x, text = self.definition(self.fresh("D"), self.r.randint(1, 3))
                self.defs.append(x)
                out.append(text)
            else:
                out.append(self.theorem(self.r.randint(1, 2)))
        return out

    def instantiated(self):
        return ", G <- " + self.r.choice(["Id", "SUBSET", "LAMBDA z : <<z, v>>", "LAMBDA z : z = c"])

    def probe(self):
        """Uses a selector where its level matters."""
        for _ in range(20 if self.defs else 0):
            n = self.reference(1)
            if "!" in n.text.replace("I!", "").replace("I(1)!", "") and hasattr(n, "bare"):
                break
        else:
            return "Probe == 1"
        if n.arity == 1 and self.p(0.7) or n.arity == 2 and self.p(0.4):
            args = [self.r.choice(["v", "v'", "c", "<>v"]) for _ in range(n.arity)]
            return "Probe == %s(%s, %s)" % ("On" if n.arity == 1 else "On2", n.bare, ", ".join(args))
        return "Probe == " + self.r.choice(["(%s)'", "(%s)'", "ENABLED (%s)", "[](%s)", "<>(%s)", "WF_(%s)(v')", "WF_v(%s)", "{%s}",
                                            "(%s) /\\ <>v", "Next(%s)"]) % n.text

    def module(self, name):
        out = ["---- MODULE %s ----" % name, "EXTENDS Integers", "CONSTANT c", "Pair(a, b) == {a, b}", "Apply(F(_, _), a) == F(a, a)"]
        if self.levels:
            out += ["VARIABLE v", "On(F(_), a) == F(a)", "Id(a) == a", "Next(a) == a'", "On2(F(_, _), a, b) == F(a, b)"]
        if self.p(0.3):
            constant = self.levels and self.p(0.3)
            out.append("---- MODULE Inner ----\n%s" % ("VARIABLE k" if self.levels and not constant else "CONSTANT k"))
            if self.levels and self.p(0.4):
                out.append("CONSTANT G(_)\nDG(p) == G(<<p, k>>)")
                self.defs = [Def("DG", 1, Node("", [Node("", [Node("p"), Node("k")])]))]
            self.vars = ["k"]
            saved, self.levels = self.levels, self.levels and not constant
            out += self.units(3)
            out.append("====")
            self.vars, self.levels = [], saved
            param = self.p(0.5)
            out.append("I%s == INSTANCE Inner WITH k <- %s%s" % ((("(i)", "i") if param else ("", self.r.choice(["c", "v"]) if self.levels else "c")) + (
                self.instantiated() if "CONSTANT G(_)" in "\n".join(out) else "",)))
            prefix = "I(1)!" if param else "I!"
            self.defs = [Def(prefix + x.name, x.arity, x.body) for x in self.defs]
        out += self.units(self.r.randint(2, 4))
        if self.levels:
            out.append(self.probe())
        return "\n".join(out + ["===="]) + "\n"


def main():
    levels = "--levels" in sys.argv
    sys.argv = [a for a in sys.argv if a != "--levels"]
    out, n = sys.argv[1], int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    os.makedirs(out, exist_ok=True)
    for i in range(n):
        name = "L%05d" % i
        with open(os.path.join(out, name + ".tla"), "w") as f:
            f.write(Gen(random.Random(seed * 1000003 + i), levels).module(name))


main()
