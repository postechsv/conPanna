#!/usr/bin/env python3
"""Extract a UDF derivation (documentation/derivation-format.md) from Maude's unification footprint.

  python3 producer/tools/footprint_to_udf.py request.json footprint.txt [k]
      # rebuilds unify.py's certificate of problem k from its footprint (no unification)

The derivation follows the calculus of the format. Its states and free steps (delete,
decomp, elim, clash, occurs) are recomputed here, which is syntactic; the arithmetic of
each acu-solve (basis and selections) is read from the matching ACU subproblem of Maude's
search tree (footprint_tree.py). Maude's subproblems differ from the calculus's in three ways,
all undone here:
  - Maude names subterms by fresh variables (purification, p = s) and re-solves variables
    it bound earlier (X = t). Such a variable has a row defining it as a sum of the other
    unknowns; substituting the row away maps the solutions, and so the minimal ones, one
    to one. Columns left with no coefficient (an alien cancelled on both sides) are
    dropped with their unit vectors.
  - Maude renames: fresh variables of a selection, and reused variables. The map `ren`
    sends each Maude name to its term in the derivation.
  - Maude also takes non-maximal selections, which are skipped.
  - Maude's bindings are lazy: it does not substitute inside aliens, so one alien term may
    label several unknowns (each with its share of the occurrences).
Maude also leaves out basis vectors that merge aliens with different top symbols, and
decides ground equations directly (rule `ground`). The leaves form a complete set of
unifiers, possibly with instances of one another. Maude runs filtered unification
(metaVariantUnify ... filter): its answers are the unifiers its filter keeps, and each leaf
is closed by `cover` with the answer that kept it, the witness being the filter's matcher
(composed along evictions; footprint events vunifier, vmatch, vevicted, vsurvivor, vfree).
Given answers instead (a user's unifier set) are matched against the leaves (metaMatch).
Untrusted: the derivation is checked by Lean.
"""
import re, sys
from fractions import Fraction
from itertools import product
from dataclasses import dataclass, field

import footprint_tree

INF = 2147483647

# ----------------------------------------------------------------------------- terms


@dataclass(frozen=True)
class V:
    name: str
    sort: str


@dataclass(frozen=True)
class A:
    op: str
    args: tuple = ()


def unescape(s):
    return re.sub(r"`(.)", r"\1", s)


def parse_prefix(text):
    """A term printed by Maude with  mixfix off :  f(t, ...), X:S, c."""
    toks = re.findall(r"(?:`.|[^(),\s`])+|[(),]", text)
    pos = 0

    def term():
        nonlocal pos
        name = unescape(toks[pos]); pos += 1
        if pos < len(toks) and toks[pos] == "(":
            pos += 1
            args = [term()]
            while toks[pos] == ",":
                pos += 1
                args.append(term())
            pos += 1
            return A(name, tuple(args))
        if ":" in name and not name.startswith("'"):
            n, s = name.rsplit(":", 1)
            return V(n, s)
        return A(name)
    t = term()
    return t, toks[pos:]


def parse_meta(text):
    """A meta-term:  'f[t, ...], 'X:S, 'c.S ."""
    toks = re.findall(r"'(?:`.|[^\[\],\s`])+|[\[\],]", text)
    pos = 0

    def term():
        nonlocal pos
        q = unescape(toks[pos][1:]); pos += 1
        if pos < len(toks) and toks[pos] == "[":
            pos += 1
            args = [term()]
            while toks[pos] == ",":
                pos += 1
                args.append(term())
            pos += 1
            return A(q, tuple(args))
        if ":" in q:
            return V(*q.rsplit(":", 1))
        return A(q.rsplit(".", 1)[0])
    return term()


class Sig:
    """The module's operators, from  upModule  (prefix form)."""

    def __init__(self, model, module, out=None):
        """From Maude's output `out` holding  upModule('M, true) , or a run of its own."""
        if out is None:
            out, _ = footprint_tree.maude(f"load {model}\n{Sig.command(module)}")
        m, _ = parse_prefix(re.split(r"\n={5,}|\nBye", out.split("result FModule:", 1)[1])[0])
        self.acu, self.ops, self.subsorts = {}, [], []    # acu: op -> (sort, identity)
        q = lambda a: a.op.lstrip("'")
        seq = lambda a: [x for x in (a.args if a.op in ("__", "_;_") else (a,)) if a.op != "nil"]
        for node in walk(m):
            if node.op == "op_:_->_[_]." :
                name, dom, cod, attrs = node.args
                attrs = seq(attrs)
                ids = [x for x in attrs if x.op == "id"]
                if {"assoc", "comm"} <= {x.op for x in attrs} and ids:
                    self.acu[q(name)] = (q(cod), q(ids[0].args[0]).rsplit(".", 1)[0])
                else:
                    self.ops.append((q(name), [q(x) for x in seq(dom)], q(cod)))
            elif node.op == "subsort_<_.":
                self.subsorts.append(tuple(q(x) for x in node.args))
        self.sort_op = {s: op for op, (s, _) in self.acu.items()}
        self.ident = {i: op for op, (_, i) in self.acu.items()}

    @staticmethod
    def command(module):
        return f"red in META-LEVEL : upModule('{module}, true) ."

    def var_op(self, v):
        return self.sort_op.get(v.sort.strip("[]"))

    def acu_op(self, t):
        """The ACU operator whose sort t has at the top, if t is a sum, an identity or a bag variable."""
        if isinstance(t, V):
            return self.var_op(t)
        return t.op if t.op in self.acu else self.ident.get(t.op) if not t.args else None

    def norm(self, t):
        """Flatten, drop identities, order arguments (the ACU normal form)."""
        if isinstance(t, V):
            return t
        args = [self.norm(a) for a in t.args]
        if t.op not in self.acu:
            return A(t.op, tuple(args))
        ident, flat = self.acu[t.op][1], []
        for a in args:
            if isinstance(a, A) and a.op == t.op:
                flat += a.args
            elif a != A(ident):
                flat.append(a)
        flat.sort(key=repr)
        return A(ident) if not flat else flat[0] if len(flat) == 1 else A(t.op, tuple(flat))

    def elems(self, t, op):
        """The summands of t as a sum of op."""
        if isinstance(t, A) and t.op == op:
            return list(t.args)
        return [] if t == A(self.acu[op][1]) else [t]


def walk(t):
    yield t
    if isinstance(t, A):
        for a in t.args:
            yield from walk(a)


def subst(t, s):
    if isinstance(t, V):
        return s.get(t, t)
    return A(t.op, tuple(subst(a, s) for a in t.args)) if t.args else t


def occurs(v, t):
    return any(x == v for x in walk(t))


def sexp(t):
    if isinstance(t, V):
        return t.name
    return t.op if not t.args else "(" + " ".join([t.op] + [sexp(a) for a in t.args]) + ")"


# ----------------------------------------------------------------------------- Maude subproblems


@dataclass
class System:
    op: str
    cols: list            # unknowns as Maude terms
    bounds: list
    rows: list
    basis: list           # (Maude index, vector)


def read_frame(frame):
    op, rest = frame.system.split(" ", 1)
    cols, bounds = [], []
    for m in re.finditer(r"\[\d+: (.*?) bound (\d+)( cover)?\]", rest):
        cols.append(parse_prefix(m.group(1))[0])
        bounds.append(int(m.group(2)))
    eqs = rest.split(" equations ", 1)[1]
    rows = [[int(x) for x in r.split(",")] for r in re.findall(r"\(([-\d,]+)\)", eqs)]
    rows = [r + [0] * (len(cols) - len(r)) for r in rows]      # Maude omits trailing zeros
    basis = [(int(i), [int(x) for x in v.split(",")]) for i, v in re.findall(r"#(\d+)\(([\d,]+)\)", frame.basis)]
    return System(unescape(op), cols, bounds, rows, basis)


def legal(vectors, bounds):
    """Selections covering each bound-1 unknown exactly once and holding every vector without one."""
    alien = [j for j, b in enumerate(bounds) if b == 1]
    free = [k for k, v in enumerate(vectors) if not any(v[j] for j in alien)]
    out = []

    def cover(sel, covered):
        todo = [j for j in alien if j not in covered]
        if not todo:
            out.append(sorted(sel + free))
            return
        for k, v in enumerate(vectors):
            hit = {j for j in alien if v[j]}
            if v[todo[0]] and not hit & covered:
                cover(sel + [k], covered | hit)
    cover([], set())
    return out


def split(count, U, bounds, basis):
    """The row of an equation (count: term -> occurrences, left minus right). The occurrences
    of an alien that labels several unknowns are split among them so that the basis solves
    the row."""
    row = [0] * len(U)
    labels = {}
    for j, u in enumerate(U):
        labels.setdefault(u, []).append(j)
    for u, js in labels.items():
        row[js[0]] = count.get(u, 0)
    shared = [(js, count.get(u, 0)) for u, js in labels.items() if len(js) > 1]
    choices = [[cs for cs in product(range(-abs(n) - 1, abs(n) + 2), repeat=len(js)) if sum(cs) == n]
               for js, n in shared]
    for pick in product(*choices):
        for (js, _), cs in zip(shared, pick):
            for j, c in zip(js, cs):
                row[j] = c
        if all(sum(a * b for a, b in zip(row, v)) == 0 for v in basis):
            return row
    raise ValueError("a vector of Maude's basis does not solve the calculus's row")


def rank(rows):
    m = [[Fraction(x) for x in r] for r in rows]
    r = 0
    for c in range(len(m[0]) if m else 0):
        p = next((i for i in range(r, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        for i in range(len(m)):
            if i != r and m[i][c]:
                f = m[i][c] / m[r][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        r += 1
    return r


# ----------------------------------------------------------------------------- derivation


class Deriv:
    def __init__(self, sig, variables):
        self.sig, self.steps, self.leaves = sig, [], []
        self.used = {v.name for v in variables}
        self.originals = set(variables)
        self.nr_fresh = {}
        self.own_steps = 0

    def fresh(self, op, prefix="Z"):
        while True:
            self.nr_fresh[prefix] = self.nr_fresh.get(prefix, 0) + 1
            name = f"{prefix}{self.nr_fresh[prefix]}"
            if name not in self.used:
                self.used.add(name)
                return V(name, self.sig.acu[op][0])

    def fresh_rows(self, op, n):
        """Fresh variables for an ACU step's basis rows: row k gets Z<k> in every case (the
        cases are separate branches, and the checker wants them fresh only in each case's
        state). A later ACU step whose names are taken uses Za<k>, Zb<k>, ..."""
        for prefix in ["Z"] + [f"Z{c}" for c in "abcdefghijklmnopqrstuvwxy"]:
            names = [f"{prefix}{k}" for k in range(n)]
            if not any(x in self.used for x in names):
                self.used.update(names)
                return [V(x, self.sig.acu[op][0]) for x in names]
        raise ValueError("out of names for fresh variables")

    def purify(self, op, i, E, atoms):
        """PURIFY on equation i: each atom becomes a fresh variable, and the naming equation
        atom = variable goes to the end of the state (DeepCalculus.lean: purifyEqs)."""
        sig = self.sig
        Vs = {u: self.fresh(op, "V") for u in atoms}
        side = lambda t: sig.norm(A(op, tuple(Vs.get(x, x) for x in sig.elems(t, op))))
        l, r = E[i]
        E2 = E[:i] + [(side(l), side(r))] + E[i + 1:] + [(u, Vs[u]) for u in atoms]
        st = self.step("purify", f":op {op} :eq {i} :atoms ({' '.join(map(sexp, atoms))})"
                                 f" :fresh ({' '.join(Vs[u].name for u in atoms)})")
        return st, Vs, E2

    def step(self, rule, args=""):
        sid = f"s{len(self.steps)}"
        self.steps.append([sid, rule, args, []])
        return self.steps[-1]

    def resolve(self, t, alpha, ren):
        """A Maude term in the current state's names."""
        s = {v: ren.get(v, alpha.get(v, v)) for v in walk(t) if isinstance(v, V)}
        return self.sig.norm(subst(t, s))

    def classify(self, l, r):
        sig = self.sig
        if l == r:
            return "delete", None
        if isinstance(l, V) and isinstance(r, V) and sig.var_op(r) and not sig.var_op(l):
            l, r = r, l                      # bind the bag variable (a vector's Z := its alien)
        # a ground equation is decomposed like any other (the checker's GROUND refutes only
        # two free terms, not ACU ones)
        for v, t in ((l, r), (r, l)):
            if isinstance(v, V):
                if not occurs(v, t) and (sig.var_op(v) or sig.acu_op(t) is None):
                    return "elim", v           # (an element variable is no sum)
                if sig.acu_op(t) and not occurs(v, t):
                    return "acu", sig.acu_op(t)
                op = sig.acu_op(t)
                if op is None or any(a != v and occurs(v, a) for a in sig.elems(t, op)):
                    return "clash", None             # an occurs check: sizes cannot balance
                return "acu", op
        op = sig.acu_op(l) or sig.acu_op(r)
        if op:
            return "acu", op
        return ("decomp" if l.op == r.op and len(l.args) == len(r.args) else "clash"), None

    def derive(self, E, alpha, branch, pos, ren):
        """The step proving state ⟨alpha ; E⟩, following Maude's branch from event pos."""
        sig = self.sig
        if not E:
            st = self.step("leaf")
            self.leaves.append((alpha, st, self.leaf_id(branch, pos), ren))
            return st[0]
        # an equation whose sizes cannot balance has no solution: CLASH (as Check.lean's
        # sizeClash; this is also the occurs check)
        for i, (l, r) in enumerate(E):
            if self.size_clash(l, r):
                return self.step("clash", f":eq {i}")[0]
        kinds = [self.classify(l, r) for l, r in E]
        free = [i for i, (k, _) in enumerate(kinds) if k != "acu"]
        if free:
            i = free[0]
            k, v = kinds[i]
            l, r = E[i]
            rest = E[:i] + E[i + 1:]
            if k == "clash":
                return self.step(k, f":eq {i}")[0]
            if k == "delete":
                st = self.step(k, f":eq {i}")
                st[3] = [self.derive(rest, alpha, branch, pos, ren)]
                return st[0]
            if k == "decomp":
                st = self.step(k, f":eq {i}")
                st[3] = [self.derive(list(zip(l.args, r.args)) + rest, alpha, branch, pos, ren)]
                return st[0]
            th = {v: r if v == l else l}
            st = self.step("elim", f":eq {i} :var {v.name}")
            E2, alpha2, ren2 = self.apply(th, rest, alpha, ren)
            st[3] = [self.derive(E2, alpha2, branch, pos, ren2)]
            return st[0]
        # ACU equations remain: the next Maude subproblem solves some of them, or, where
        # Maude's footprint does not fit the calculus, our own step does
        if branch is None:
            return self.own_acu(E, kinds, alpha, ren)
        while pos < len(branch.events) and not isinstance(branch.events[pos], footprint_tree.Frame):
            kind, text = branch.events[pos]
            if kind == "bind":                       # p := t, t an alien: p labels t
                p, t = (parse_prefix(x)[0] for x in text.split(" := ", 1))
                if p not in self.originals and isinstance(t, A) and sig.acu_op(t) is None:
                    ren = {**ren, p: self.resolve(t, alpha, ren)}
            if kind == "acu-eq":                     # purification  s =? p
                lhs, rhs = (parse_prefix(x)[0] for x in text.split(" =? ", 1))
                for p, s in ((rhs, lhs), (lhs, rhs)):
                    if isinstance(p, V) and p not in self.originals and p not in ren:
                        ren = {**ren, p: self.resolve(s, alpha, ren)}
                        break
            pos += 1
        if pos == len(branch.events):
            return self.own_acu(E, kinds, alpha, ren)
        frame = branch.events[pos]
        mark = (len(self.steps), len(self.leaves))
        try:
            return self.solve(frame, E, kinds, alpha, ren)
        except ValueError:
            # Maude's subproblem does not map to the calculus: drop the partial steps
            del self.steps[mark[0]:], self.leaves[mark[1]:]
            return self.own_acu(E, kinds, alpha, ren)

    def weight(self, t):
        """The weights of t's constructors, summed (as Check.lean's wsum): an ACU operator or
        identity weighs nothing, Nat's zero nothing, any other constructor 1."""
        if isinstance(t, V):
            return 0
        own = 0 if t.op in self.sig.acu or t.op in self.sig.ident or t.op == "0" else 1
        return own + sum(self.weight(a) for a in t.args)

    def size_clash(self, l, r):
        a = [x for x in walk(l) if isinstance(x, V)]
        b = [x for x in walk(r) if isinstance(x, V)]
        wl, wr = self.weight(l), self.weight(r)
        return (wl > wr and all(b.count(x) <= a.count(x) for x in b)) or \
               (wl < wr and all(a.count(x) <= b.count(x) for x in a))

    # ------------------------------------------------------------------ our own ACU step

    def sort_of(self, t):
        """The sort of a constructor term (an alien)."""
        return next(c for n, _, c in self.sig.ops if n == t.op)

    def own_acu(self, E, kinds, alpha, ren):
        """The ACU step on the first ACU equation, computed as the checker computes it
        (DeepCalculus.lean: argumentsOk, Dio.basis, Dio.selections, theta, pendingOf); below it
        the derivation is ours (no Maude branch)."""
        sig = self.sig
        self.own_steps += 1
        if self.own_steps > 2000:
            raise ValueError("our own derivation does not terminate within its budget")
        i = next(j for j, (k, _) in enumerate(kinds) if k == "acu")
        op = kinds[i][1]
        l, r = E[i]
        net = {}
        for side, sgn in ((l, 1), (r, -1)):
            for t in sig.elems(side, op):
                net[t] = net.get(t, 0) + sgn
        unk = [t for t in net if net[t]]
        bag = sig.acu[op][0]
        ms = [net[t] for t in unk]
        bounds = [INF if isinstance(t, V) else 1 for t in unk]
        head = lambda t: t.op if isinstance(t, A) and t.op not in sig.acu else None
        clash = lambda a, b: head(a) is not None and head(b) is not None and head(a) != head(b)
        M = max(abs(m) for m in ms)
        n = len(unk)
        def vectors(k, b):
            if k == 0:
                yield []
                return
            for x in range(b + 1):
                for rest in vectors(k - 1, b - x):
                    yield [x] + rest
        def admissible(v):
            if sum(m * x for m, x in zip(ms, v)) != 0:
                return False
            marked = [j for j in range(n) if bounds[j] == 1 and v[j]]
            return all(v[j] == 1 for j in marked) and \
                not any(clash(unk[a], unk[b]) for a in marked for b in marked)
        adm = [v for v in vectors(n, 2 * M) if any(v) and admissible(v)]
        basis = [v for v in adm if not any(w != v and all(a <= b for a, b in zip(w, v)) for w in adm)]
        sels = legal(basis, bounds)
        # the atoms first become variables (PURIFY), named by equations of the state
        atoms = [u for j, u in enumerate(unk) if bounds[j] == 1]
        pst = None
        if atoms:
            pst, Vs, E = self.purify(op, i, E, atoms)
            unk = [Vs.get(u, u) for u in unk]
        st = self.step("acu-solve")
        if pst:
            pst[3] = [st[0]]
        sel_text, premises = [], []
        Zs = self.fresh_rows(op, len(basis))
        for S in sels:
            Z = {k: Zs[k] for k in S}
            th = {u: A(op, tuple(Z[k] for k in S for _ in range(basis[k][j])))
                  for j, u in enumerate(unk)}
            E2, alpha2, ren2 = self.apply(th, E[:i] + E[i + 1:], alpha, ren)
            premises.append(self.derive(E2, alpha2, None, 0, ren2))
            fresh = [Z[k].name for k in S]
            sel_text.append(f"(sel ({' '.join(map(str, S))}) :fresh ({' '.join(fresh)}))")
        st[2] = (f":op {op} :eqs ({i})\n   :unknowns ({' '.join(map(sexp, unk))})"
                 f"\n   :rows (({' '.join(map(str, ms))}))"
                 f"\n   :basis ({' '.join('(' + ' '.join(map(str, v)) + ')' for v in basis)})"
                 f"\n   :selections ({' '.join(sel_text)})")
        st[3] = premises
        return pst[0] if pst else st[0]

    def leaf_id(self, branch, pos):
        """The number of the unifier Maude finds at the end of this branch (filtered mode):
        after the steps already followed, through its own subproblems' maximal selections."""
        if branch is None:
            return None
        if branch.ids:
            return branch.ids[0]
        for f in branch.events[pos:]:
            if isinstance(f, footprint_tree.Frame):
                sy = read_frame(f)
                by_sel = {tuple(sorted(int(x[1:]) for x in b.selection)): b for b in f.branches}
                for sel in sorted(legal([v for _, v in sy.basis], sy.bounds), key=len, reverse=True):
                    b = by_sel.get(tuple(sorted(sy.basis[k][0] for k in sel)))
                    if b is not None and (k := self.leaf_id(b, 0)) is not None:
                        return k
        return None

    def apply(self, th, E, alpha, ren):
        """The state and renaming after the substitution th."""
        n = lambda t: self.sig.norm(subst(t, th))
        return ([(n(l), n(r)) for l, r in E], {x: n(t) for x, t in alpha.items()},
                {x: n(t) for x, t in ren.items()})

    def solve(self, frame, E, kinds, alpha, ren):
        sig, sy = self.sig, read_frame(frame)
        cols = [self.resolve(c, alpha, ren) for c in sy.cols]
        # the ACU equations of this operator, and the bindings Maude re-solves with them
        eqs = [i for i, (k, x) in enumerate(kinds) if k == "acu" and x == sy.op
               or k == "elim" and sig.var_op(x) == sy.op
               and all(y in cols for side in E[i] for y in sig.elems(side, sy.op))]
        # our system: unknowns and rows of the equations of this operator
        counts = []
        for i in eqs:
            c = {}
            for side, sgn in ((E[i][0], 1), (E[i][1], -1)):
                for x in sig.elems(side, sy.op):
                    c[x] = c.get(x, 0) + sgn
            counts.append(c)
        ours = {x for c in counts for x, n in c.items() if n}
        # an alien cancelled here may still label two of Maude's unknowns (from two
        # equations, Maude's bindings being lazy): then it keeps them
        seen = {x for c in counts for x in c}
        # Maude's system in our names; eliminate its defined variables, drop empty columns
        shared = {c for c in seen if cols.count(c) > 1}
        keep = [j for j, c in enumerate(cols) if (c in ours or c in shared) and (not isinstance(sy.cols[j], V) or isinstance(c, V) or sy.bounds[j] == 1)]
        rows = [list(r) for r in sy.rows]
        gone, changed = set(), True
        while changed:
            changed = False
            for j in range(len(cols)):
                if j in keep or j in gone or sy.bounds[j] != INF:
                    continue
                for r in rows:
                    s = r[j]
                    if abs(s) == 1 and all(-s * r[x] >= 0 for x in range(len(r)) if x != j):
                        rows = [[a - q[j] * s * b for a, b in zip(q, r)] for q in rows if q is not r]
                        gone.add(j)
                        changed = True
                        break
        rows = [r for r in rows if any(r)]
        dropped = [j for j in range(len(cols)) if j not in keep and j not in gone]
        if any(r[j] for r in rows for j in dropped):
            raise ValueError(f"cannot reduce Maude's {sy.op} system to the calculus's")
        # an alien may label several unknowns (Maude's bindings are lazy); a bag variable not
        bags = [cols[j] for j in keep if sy.bounds[j] != 1]
        if len(set(bags)) != len(bags) or not ours <= {cols[j] for j in keep}:
            raise ValueError(f"Maude's {sy.op} system has other unknowns than the calculus's")
        vecs = [v for _, v in sy.basis]
        maude_sel = legal(vecs, sy.bounds)
        branches = {tuple(sorted(int(x[1:]) for x in b.selection)): b for b in frame.branches}

        def follow(k_sel, extra, r):
            """The Maude branch of a legal selection (positions in sy.basis), and the renaming r
            extended by its fresh variables: the k-th one stands for extra(k)."""
            b = branches.get(tuple(sorted(sy.basis[k][0] for k in k_sel)))
            r = dict(r)
            if b is not None:
                fresh = dict(re.match(r"#(\d+) := (.*)", e[1].split(" ", 1)[1]).groups()
                             for e in b.events if not isinstance(e, footprint_tree.Frame) and e[0] == "acu-fresh")
                for k in k_sel:
                    if str(sy.basis[k][0]) in fresh:
                        r[parse_prefix(fresh[str(sy.basis[k][0])])[0]] = extra(k)
            return b, r

        def unit(k):
            v = vecs[k]
            nz = [j for j in range(len(cols)) if j not in gone and v[j]]
            if len(nz) != 1 or v[nz[0]] != 1:
                raise ValueError("a vector of Maude's basis does not reduce to a unit")
            return cols[nz[0]]

        if not keep:                                 # a subproblem of Maude's own making
            if rows or len(maude_sel) != 1:
                raise ValueError(f"Maude's {sy.op} subproblem has no counterpart in the calculus")
            b, r = follow(maude_sel[0], unit, ren)
            return self.derive(E, alpha, b, 0, r)
        # the acu-solve step, in Maude's column order
        U = [cols[j] for j in keep]
        # the calculus's bounds: a variable of the bag sort is unbounded (Maude may bound
        # one by 1); one of an element sort (a subsort) is an atom
        bounds = [INF if isinstance(U[j], V) and sig.var_op(U[j]) == sy.op else 1
                  for j in range(len(U))]
        if bounds != [sy.bounds[j] for j in keep]:
            raise ValueError(f"Maude's {sy.op} system bounds a bag variable")
        atomsU = [u for u, b in zip(U, bounds) if b == 1]
        if len(set(atomsU)) != len(atomsU):
            # Maude's lazy bindings: one atom labels several unknowns; PURIFY names an atom
            # once (where it cancels, the calculus drops it), so our own step solves it
            raise ValueError("an atom labels several of Maude's unknowns")
        bagvars = {u for u, b in zip(U, bounds) if b == INF}
        if any(occurs(x, u) for u, b in zip(U, bounds) if b == 1 for x in bagvars):
            raise ValueError("an alien contains a bag variable of its system (outside UDF 1)")
        mine = [k for k, v in enumerate(vecs) if any(v[j] for j in keep)]
        if any(vecs[k][j] for k in mine for j in dropped):
            raise ValueError("a vector of Maude's basis mixes kept and dropped unknowns")
        basis = [[vecs[k][j] for j in keep] for k in mine]
        rows_ours = [split(c, U, bounds, basis) for c in counts]
        reduced = [[r[j] for j in keep] for r in rows]
        if rank(rows_ours) != rank(rows_ours + reduced):
            raise ValueError(f"Maude's {sy.op} system is weaker than the calculus's")
        sels = [[mine.index(k) for k in s if k in mine] for s in maude_sel]
        if sorted(map(sorted, sels)) != sorted(legal(basis, bounds)):
            raise ValueError("Maude's selections differ from the calculus's")
        # Maude solves the equations of one operator together. Equations with disjoint
        # unknowns (blocks) are independent: their solutions are products, and they are
        # solved one after the other, one acu-solve step per block (the calculus's steps
        # solve one equation).
        comp = list(range(len(rows_ours)))
        def find(r):
            while comp[r] != r:
                r = comp[r]
            return r
        for j in range(len(U)):
            rs = [r for r, row in enumerate(rows_ours) if row[j]]
            for r in rs[1:]:
                comp[find(r)] = find(rs[0])
        groups = {}
        for r in range(len(rows_ours)):
            groups.setdefault(find(r), []).append(r)
        blocks = []
        for rs in groups.values():
            cs = [j for j in range(len(U)) if any(rows_ours[r][j] for r in rs)]
            ps = [q for q, v in enumerate(basis) if any(v[j] for j in cs)]
            blocks.append((rs, cs, ps))
        if any(len(rs) > 1 for rs, _, _ in blocks):
            # coupled equations: the calculus solves one at a time (our own derivation)
            raise ValueError(f"Maude's {sy.op} system couples its equations")
        if sorted(j for _, cs, _ in blocks for j in cs) != list(range(len(U))) or \
                sorted(q for _, _, ps in blocks for q in ps) != list(range(len(basis))):
            raise ValueError(f"Maude's {sy.op} system does not split into its equations")

        def emit(bi, E, pos, alpha, ren, th_acc, chosen, Zg):
            """The acu-solve step of block bi; pos: Maude-side equation index -> its index
            in E; th_acc: the substitution so far; chosen, Zg: the selected vectors of the
            blocks before (positions in sy.basis) and their terms."""
            rs, cs, ps = blocks[bi]
            UB = [U[j] for j in cs]
            boundsB = [bounds[j] for j in cs]
            basisB = [[basis[q][j] for j in cs] for q in ps]
            rowsB = [[rows_ours[r][j] for j in cs] for r in rs]
            here = [pos[eqs[r]] for r in rs]
            # the atoms first become variables (PURIFY), named by equations of the state
            atoms = [u for u, b in zip(UB, boundsB) if b == 1]
            pst = None
            if atoms:
                pst, Vs, E = self.purify(sy.op, here[0], E, atoms)
            VB = [Vs.get(u, u) for u in UB] if atoms else UB
            st = self.step("acu-solve")
            if pst:
                pst[3] = [st[0]]
            sel_text, premises = [], []
            Zs = self.fresh_rows(sy.op, len(basisB))
            for sB in legal(basisB, boundsB):
                Z = {p: Zs[p] for p in sB}
                th = {u: A(sy.op, tuple(Z[p] for p in sB for _ in range(basisB[p][j])))
                      for j, u in enumerate(VB)}
                rest = [i for i in range(len(E)) if i not in here]
                E2, alpha2, ren2 = self.apply(th, [E[i] for i in rest], alpha, ren)
                pos2 = {q: rest.index(i) for q, i in pos.items() if i in rest}
                th2 = {x: self.sig.norm(subst(t, th)) for x, t in th_acc.items()}
                th2.update(th)
                chosen2 = chosen + [mine[ps[p]] for p in sB]
                Zg2 = dict(Zg)
                Zg2.update({mine[ps[p]]: Z[p] for p in sB})
                if bi + 1 < len(blocks):
                    premises.append(emit(bi + 1, E2, pos2, alpha2, ren2, th2, chosen2, Zg2))
                else:
                    extra = lambda k: sig.norm(subst(Zg2[k] if k in Zg2 else unit(k), th2))
                    # Maude's selection with these vectors of the system
                    s_maude = next((sm for sm in maude_sel
                                    if sorted(k for k in sm if k in mine) == sorted(chosen2)), chosen2)
                    b, ren3 = follow(s_maude, extra, ren2)
                    premises.append(self.derive(E2, alpha2, b, 0, ren3))
                fresh = [Z[p].name for p in sB]
                sel_text.append(f"(sel ({' '.join(map(str, sB))}) :fresh ({' '.join(fresh)}))")
            st[2] = (f":op {sy.op} :eqs ({' '.join(map(str, here))})\n   :unknowns ({' '.join(map(sexp, VB))})"
                     f"\n   :rows ({' '.join('(' + ' '.join(map(str, r)) + ')' for r in rowsB)})"
                     f"\n   :basis ({' '.join('(' + ' '.join(map(str, v)) + ')' for v in basisB)})"
                     f"\n   :selections ({' '.join(sel_text)})")
            st[3] = premises
            return pst[0] if pst else st[0]

        return emit(0, E, {i: i for i in eqs}, alpha, ren, {}, [], {})


# ----------------------------------------------------------------------------- driver


FILTERED = footprint_tree.ALL_UNIFIERS.replace("metaUnify(M, P, 0, N)", "metaVariantUnify(M, P, empty, '#, filter, N)")


def from_meta(t):
    """A meta-term as printed in prefix form ( _[_]('f, _,_(...)), 'X:S, 'c.S ) as a term."""
    if t.op == "_[_]":
        args = t.args[1].args if t.args[1].op == "_,_" else (t.args[1],)
        return A(t.args[0].op[1:], tuple(from_meta(a) for a in args))
    q = t.op[1:]
    return V(*q.rsplit(":", 1)) if ":" in q else A(q.rsplit(".", 1)[0])


def substitution(t):
    """A meta-level substitution ( _;_(_<-_(...), ...), or none ) as a dict."""
    binds = [] if "none" in t.op else t.args if t.op == "_;_" else (t,)
    return {from_meta(b.args[0]): from_meta(b.args[1]) for b in binds}


def results(out, sort):
    """Maude's results of the given sort; constants like (none).Substitution as atoms."""
    return [A(r) if r.startswith("(") else parse_prefix(r)[0] for r in re.findall(rf"result {sort}: (.*)", out)]


def filter_events(footprint):
    """Maude's unifier filter (filtered mode): for each unifier it dropped, the unifier that
    subsumed it and the matcher (its variable names to terms over the dropped one's), and the
    survivors in answer order, and the answers: the survivors' bindings of the problem's
    variables, in Maude's own names (its printed output renames them)."""
    covers, survivors, matcher, answers, order, first = {}, [], {}, {}, [], None
    free, freed = {}, {}       # per unifier: its variables' names in the search
    for kind, rest in footprint_tree.events(footprint):
        if kind == "vfree":
            old, _, new = rest.split(" ", 2)
            freed[new.rsplit(":", 1)[0]] = old.rsplit(":", 1)[0] if ":" in old else old
        if kind == "vrename":
            ptr, orig, _ = rest.split(" ", 2)
            first = first or ptr
            if ptr == first:
                order.append(parse_prefix(orig)[0])
        elif kind == "vanswerbind":
            a, j, _, t = rest.split(" ", 3)
            answers.setdefault(int(a), {})[order[int(j)]] = parse_prefix(t)[0]
        if kind == "vmatch" and not rest.startswith("0x"):
            x, t = rest.split(" := ", 1)
            matcher[x.rsplit(":", 1)[0]] = parse_prefix(t)[0]
        elif kind in ("vsubsumed", "vevicted"):
            a, _, b = rest.split()
            covers[int(a)] = (int(b), matcher)
            matcher = {}
        elif kind == "vsurvivor":
            survivors.append(int(rest))
        elif kind == "vunifier":
            matcher = {}
            free[int(rest)], freed = freed, {}
    return covers, survivors, [answers[a] for a in sorted(answers)], free


def chain(covers, k):
    """The survivor covering unifier k, and the composed matcher from its variable names to
    terms over k's variables (None: k survived)."""
    beta = None
    while k in covers:
        k, mu = covers[k]
        if beta is not None:
            mu = {x: subst(t, {v: beta[v.name] for v in walk(t) if isinstance(v, V) and v.name in beta})
                  for x, t in mu.items()}
        beta = mu
    return k, beta


def unify(model, module, eqs):
    """The single run of the instrumented Maude on  eqs  (filtered unification): its
    footprint, and its printed output (the module's signature, for `Sig`)."""
    footprint, _, out = footprint_tree.run(model, module, eqs, filtered=True, before=Sig.command(module))
    return footprint, out


def extract(model, module, eqs, answers=None, context=(), canonical=False):
    """`unify`, then `translate` its footprint."""
    footprint, out = unify(model, module, eqs)
    return translate(model, module, eqs, footprint, out, answers, context, canonical)


def translate(model, module, eqs, footprint, out=None, answers=None, context=(), canonical=False):
    """The UDF text, from Maude's footprint of unifying  eqs  (no unification is run here),
    and statistics: leaves, leaves that are unifiers, answers, leaves covered by an answer.
    The answers are the given ones (substitutions, dicts from variables to terms) or else
    Maude's filtered unifiers. `out`: Maude's output of the same run, for the signature
    (None: read the signature from the model by a run of its own).
    `context` adds variables that occur in no equation (a leaf keeps them as they are).
    `canonical`: each answer's variables are named #1, #2, ... in the order of their names,
    as Lean's decoding of the answers binds them (maudeUnify.lean), so that the derivation
    is stated in the obligation's own names (Reflect/Tactic.lean)."""
    sig = Sig(model, module, out)
    problem = [(sig.norm(parse_meta(l)), sig.norm(parse_meta(r))) for l, r in eqs]
    variables = sorted({x for e in problem for t in e for x in walk(t) if isinstance(x, V)}
                       | set(context), key=repr)
    d = Deriv(sig, variables)
    d.derive(problem, {v: v for v in variables}, footprint_tree.build(footprint), 0, {})
    sound = sum(all(sig.norm(subst(l, a)) == sig.norm(subst(r, a)) for l, r in problem)
                for a, *_ in d.leaves)
    # the answers: Maude's filtered unifiers (or the given ones); each leaf is closed by an
    # instance of one
    own = answers is None
    covers, survivors, maude_answers, free = filter_events(footprint)
    if own:
        # without variables, Maude's one unifier binds nothing (no binding events): the
        # empty substitution, if the search found a unifier
        if not maude_answers and not variables and d.leaves:
            maude_answers = [{}]
        # a variable in no equation is left as it is (Lean's decoding binds it so too)
        answers = [{**{v: v for v in variables}, **a} for a in maude_answers]
    answers = [{x: sig.norm(t) for x, t in a.items()} for a in answers]
    names = [{y.name: (f"#{i + 1}" if canonical else y.name) for i, y in enumerate(sorted(
        {y for t in a.values() for y in walk(t) if isinstance(y, V)}, key=lambda y: y.name))}
        for a in answers]
    # own answers: the witnesses are Maude's matchers, read off the filter's footprint
    covered = from_footprint = 0
    if own:
        for alpha, st, k, ren in d.leaves:
            if k is not None:
                s_, beta = chain(covers, k)
                if s_ not in survivors:
                    continue
                candidates = [(survivors.index(s_), beta)]
            else:   # Maude answered without unifying (identical sides): each answer as is
                candidates = [(j, None) for j in range(len(answers))]
            for j, beta in candidates:
                ys = {y for t in answers[j].values() for y in walk(t) if isinstance(y, V)}
                # a term over unifier k's variables, in the derivation's names: through their
                # names in the search (vfree), then the derivation's renaming
                known = {v.name: v for v in list(ren) + list(alpha)}
                back = lambda t: d.resolve(subst(t, {v: known.get(free.get(k, {}).get(v.name, v.name), v)
                                                     for v in walk(t) if isinstance(v, V)}), alpha, ren)
                w = {y.name: back(beta[y.name] if beta and y.name in beta else y) for y in ys}
                inst = {y: w[y.name] for y in ys}
                if all(sig.norm(alpha[x]) == sig.norm(subst(answers[j].get(x, x), inst)) for x in variables):
                    ws = " ".join(f"({names[j][y]} {sexp(t)})" for y, t in sorted(w.items()))
                    st[1:3] = ["cover", f":answer a{j} :witness ({ws})"]
                    covered += 1
                    from_footprint += 1
                    break
    consts = {n: c for n, dm, c in sig.ops if not dm} | {i: s for s, i in sig.acu.values()}
    esc = lambda n: re.sub(r"([{}\[\](), ])", r"`\1", n)

    def meta(t):
        if isinstance(t, V):
            return f"'{esc(t.name)}:{esc(t.sort)}"
        if not t.args:
            return f"'{esc(t.op)}.{consts[t.op]}"
        return f"'{esc(t.op)}[" + ", ".join(map(meta, t.args)) + "]"
    # match all variables at once, as one tuple (subject variables count as constants)
    tup = (f"fmod UDF-MATCH is including {module} . sort UdfTup .\n"
           f"  op udfTup : {' '.join(x.sort for x in variables)} -> UdfTup .\nendfm\nselect META-LEVEL .\n")
    script = ""
    open_leaves = [(alpha, st) for alpha, st, *_ in d.leaves if st[1] == "leaf"]
    if not variables and answers:
        # nothing to match: any answer covers a leaf, with no witness
        for _, st in open_leaves:
            st[1:3] = ["cover", ":answer a0 :witness ()"]
            covered += 1
        open_leaves = []
    for alpha, _ in open_leaves:
        for sigma in answers:
            pat = ", ".join(meta(sigma.get(x, x)) for x in variables)
            sub = ", ".join(meta(alpha[x]) for x in variables)
            script += f"red metaMatch(upModule('UDF-MATCH, false), 'udfTup[{pat}], 'udfTup[{sub}], nil, 0) .\n"
    out, _ = footprint_tree.maude(f"load {model}\n{tup}{script}") if script else ("", "")
    matches = iter(results(out, r"(?:Substitution\??|Assignment)"))
    for alpha, st in open_leaves:
        ms = [next(matches) for _ in answers]
        j = next((j for j, m in enumerate(ms) if "noMatch" not in m.op), None)
        if j is not None:
            covered += 1
            w = " ".join(f"({names[j].get(x.name, x.name)} {sexp(t)})" for x, t in substitution(ms[j]).items())
            st[1:3] = ["cover", f":answer a{j} :witness ({w})"]
    sorts = sorted({s for _, d_, c in sig.ops for s in d_ + [c]} | {s for s, _ in sig.acu.values()})
    lines = ["(udf 1)", "(signature"]
    lines += [f"  (sort {s})" for s in sorts]
    lines += [f"  (subsort {a} {b})" for a, b in sig.subsorts]
    lines += [f"  (op {n} ({' '.join(dm)}) {c})" for n, dm, c in sig.ops if n not in sig.ident]
    lines += [f"  (acu {op} {s} {i})" for op, (s, i) in sig.acu.items()]
    lines += [f"  (var {v.name} {v.sort})" for v in variables] + ["  )"]
    lines += ["(problem " + " ".join(f"(= {sexp(l)} {sexp(r)})" for l, r in problem) + ")", "(answers"]
    for j, sigma in enumerate(answers):
        binders = sorted({x for t in sigma.values() for x in walk(t) if isinstance(x, V)},
                         key=lambda x: x.name)
        named = {x: V(names[j][x.name], x.sort) for x in binders}
        lines.append(f"  (unifier a{j} (binders {' '.join(f'({named[x].name} {x.sort})' for x in binders)})"
                     + "".join(f" (bind {x.name} {sexp(subst(t, named))})" for x, t in sigma.items()) + ")")
    lines.append("  )")
    for sid, rule, args, prem in d.steps:
        lines.append(f"(step {sid} {rule}{' ' + args if args else ''} :premises ({' '.join(prem)}))")
    return "\n".join(lines), dict(leaves=len(d.leaves), unifiers=sound, answers=len(answers),
                                   covered=covered, from_footprint=from_footprint,
                                   answer_terms=answers)


def main():
    """python3 footprint_to_udf.py request.json footprint.txt [k]: the certificate of problem k
    (default 0) of a unify.py request, from its footprint; unify.py's cert.udf, rebuilt."""
    import json, os, unify
    req = json.load(open(sys.argv[1]))
    footprint = open(sys.argv[2]).read()
    p = req["problems"][int(sys.argv[3]) if len(sys.argv) > 3 else 0]
    context = [V(v["name"], v["sort"]) for v in p.get("vars", [])]
    text, _ = translate(os.path.abspath(req["model"]), "CTOR", unify.equations(p), footprint,
                        context=context, canonical=True)
    print(text)


if __name__ == "__main__":
    main()
