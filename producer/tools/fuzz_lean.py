#!/usr/bin/env python3
"""Check fuzzer problems end to end in Lean: the problems the producer certifies (tools/fuzz.py),
with Maude's answers, written as a Lean file of `certify_comp` / `certify_sound` theorems
over Lean versions of the fuzz models.

  python3 producer/tools/fuzz_lean.py N SEED OUT.lean    # the first N certified problems
  python3 producer/tools/fuzz_lean.py --from DIR OUT.lean  # the problems saved in DIR
"""
import pathlib, random, sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import fuzz, trace_to_udf  # noqa: E402
from trace_to_udf import V, A  # noqa: E402

HEADER = """import conPanna.Reflect.Tactic
set_option linter.style.longLine false
open Unification

namespace FuzzFLAT
namespace Ctor
inductive Bag where
  | empty | a | b | c | union (x y : Bag)
end Ctor
attribute [assoc, comm, id Ctor.Bag.empty] Ctor.Bag.union
#quotient_model
structure Sys2 where
  p : Bag
  q : Bag
structure Sys3 where
  p : Bag
  q : Bag
  r : Bag
structure Sys4 where
  p : Bag
  q : Bag
  r : Bag
  s : Bag
end FuzzFLAT

namespace FuzzCHAM
namespace Ctor
inductive Sol where
  | empty | tok | cell (S : Sol) | union (x y : Sol)
end Ctor
attribute [assoc, comm, id Ctor.Sol.empty] Ctor.Sol.union
#quotient_model
structure Sys2 where
  p : Sol
  q : Sol
structure Sys3 where
  p : Sol
  q : Sol
  r : Sol
structure Sys4 where
  p : Sol
  q : Sol
  r : Sol
  s : Sol
end FuzzCHAM

namespace FuzzBOXED
namespace Ctor
mutual
inductive Bag where
  | empty | a | box (b : Box) | union (x y : Bag)
inductive Box where
  | k (B : Bag)
end
end Ctor
attribute [assoc, comm, id Ctor.Bag.empty] Ctor.Bag.union
#quotient_model
structure Sys2 where
  p : Bag
  q : Bag
structure Sys3 where
  p : Bag
  q : Bag
  r : Bag
structure Sys4 where
  p : Bag
  q : Bag
  r : Bag
  s : Bag
end FuzzBOXED

namespace FuzzTWO
namespace Ctor
mutual
inductive Proc where
  | nil | stop | choice (C : Choice) | par (P Q : Proc)
inductive Choice where
  | zero | pre (P : Proc) | tau | plus (M N : Choice)
end
end Ctor
attribute [assoc, comm, id Ctor.Proc.nil] Ctor.Proc.par
attribute [assoc, comm, id Ctor.Choice.zero] Ctor.Choice.plus
#quotient_model
structure Sys2 where
  p : Proc
  q : Proc
structure Sys3 where
  p : Proc
  q : Proc
  r : Proc
structure Sys4 where
  p : Proc
  q : Proc
  r : Proc
  s : Proc
end FuzzTWO

namespace FuzzNUMS
namespace Ctor
inductive Bag where
  | empty | w (n : Nat) | c (n m : Nat) | union (x y : Bag)
end Ctor
attribute [assoc, comm, id Ctor.Bag.empty] Ctor.Bag.union
#quotient_model
structure Sys2 where
  p : Bag
  q : Bag
structure Sys3 where
  p : Bag
  q : Bag
  r : Bag
structure Sys4 where
  p : Bag
  q : Bag
  r : Bag
  s : Bag
end FuzzNUMS

namespace FuzzCONF
namespace Ctor
mutual
inductive Bag where
  | none | p (n : Nat) | q (P : Pot) | bu (x y : Bag)
inductive Pot where
  | nil | m (n : Nat) | r (B : Bag) | su (x y : Pot)
end
end Ctor
attribute [assoc, comm, id Ctor.Bag.none] Ctor.Bag.bu
attribute [assoc, comm, id Ctor.Pot.nil] Ctor.Pot.su
#quotient_model
structure Conf where
  b : Bag
  p : Pot
  n : Nat
abbrev conf (b : Bag) (p : Pot) (n : Nat) : Conf := ⟨b, p, n⟩
structure Sys2 where
  p : Conf
  q : Conf
structure Sys3 where
  p : Conf
  q : Conf
  r : Conf
structure Sys4 where
  p : Conf
  q : Conf
  r : Conf
  s : Conf
end FuzzCONF
"""

LEAN_SORT = {"Num": "Nat"}
ACU = {"union", "par", "plus", "bu", "su"}


def lean(t):
    if isinstance(t, V):
        return "v_" + t.name.lstrip("#@").replace(":", "_")
    if t.op == "z":
        return "0"
    if t.op == "s":
        return f"({lean(t.args[0])} + 1)"
    if not t.args:
        return t.op
    if t.op in ACU:                     # n-ary in Maude, binary in Lean
        out = lean(t.args[-1])
        for a in reversed(t.args[:-1]):
            out = f"({t.op} {lean(a)} {out})"
        return out
    return f"({t.op} {' '.join(lean(a) for a in t.args)})"


def tup(xs):
    return "()" if not xs else xs[0] if len(xs) == 1 else "(" + ", ".join(xs) + ")"


def tupty(xs):
    return "Unit" if not xs else xs[0] if len(xs) == 1 else " × ".join(xs)


def main():
    if sys.argv[1] == "--wide":
        fuzz.WIDE = True
        del sys.argv[1]
    if sys.argv[1] == "--from":
        import test_udf
        saved = [test_udf.problem(f.read_text()) for f in sorted(pathlib.Path(sys.argv[2]).glob("*.maude"))]
        saved = [p for p in saved if p]
        n, out = len(saved), pathlib.Path(sys.argv[3])
        source = iter(saved)
    else:
        n, seed, out = int(sys.argv[1]), int(sys.argv[2]), pathlib.Path(sys.argv[3])
        rng = random.Random(seed)
        source = iter(lambda: fuzz.problem(rng), None)
    body, k = [], 0
    for mod, eqs in source:
        if k >= n:
            break
        try:
            udf, st = trace_to_udf.extract(str(fuzz.MODELS), mod, eqs)
        except Exception as e:
            print(f"skipped (producer): {mod} {eqs}: {e}")
            continue
        if " occurs " in udf or not st["leaves"] == st["unifiers"] == st["covered"]:
            print(f"skipped (not certified): {mod} {eqs}")
            continue
        sig = trace_to_udf.Sig(str(fuzz.MODELS), mod, None) if False else None
        terms = [(trace_to_udf.parse_meta(l), trace_to_udf.parse_meta(r)) for l, r in eqs]
        vs = sorted({x for e in terms for t in e for x in trace_to_udf.walk(t) if isinstance(x, V)},
                    key=lambda x: x.name)
        top = trace_to_udf.walk(terms[0][0])
        sort = next(iter(fuzz.SIGS[mod]))
        ls = LEAN_SORT.get
        alpha = sort if len(terms) == 1 else f"Sys{len(terms)}"
        mk = lambda xs: xs[0] if len(xs) == 1 else "⟨" + ", ".join(xs) + "⟩"
        gamma = tupty([ls(x.sort, x.sort) for x in vs])
        lhs = mk([lean(l) for l, _ in terms])
        rhs = mk([lean(r) for _, r in terms])
        answers = []
        for a in st["answer_terms"]:
            bs = sorted({y for t in a.values() for y in trace_to_udf.walk(t) if isinstance(y, V)},
                        key=lambda y: y.name)
            ren = {y: V(f"y{j}", y.sort) for j, y in enumerate(bs)}
            img = tup([lean(trace_to_udf.subst(a.get(x, x), ren)) for x in vs])
            if bs:
                answers.append(f".bind fun ({tup([lean(ren[y]) for y in bs])} : {tupty([ls(y.sort, y.sort) for y in bs])}) => {img}")
            else:
                answers.append(f".bind fun (_ : Unit) => {img}")
        body.append(f"""
namespace Fuzz{mod}
open {' '.join(s for s in fuzz.SIGS[mod] if s != 'Num')}
-- {' ;; '.join(f'{l} =? {r}' for l, r in eqs)}
def p{k} : Problem {alpha} ({gamma}) := .bind fun ({tup([lean(x) for x in vs]) if vs else "_"} : {gamma}) => ({lhs}, {rhs})
def u{k} : UnifierSet.{{0, 0}} ({gamma}) := [{', '.join(answers)}]
theorem c{k} : Unification.complete p{k} u{k} := by certify_comp
theorem s{k} : Unification.sound p{k} u{k} := by certify_sound
end Fuzz{mod}
""")
        k += 1
    out.write_text(HEADER + "".join(body))
    print(f"wrote {k} problems to {out}")


if __name__ == "__main__":
    main()
