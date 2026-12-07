#!/usr/bin/env python3
"""Fuzz the producer: random unification systems over the many-sorted models of
tests/fuzz/models.maude (flat bags, a self-cyclic bag, a bag cycling through a free sort).
Each problem goes through footprint_to_udf.extract; failures are grouped by message.

  python3 producer/tools/fuzz.py [N] [SEED]      # default 300 problems, seed 0
  python3 producer/tools/fuzz.py --save DIR ...   # also write one failing problem per message
"""
import pathlib, random, signal, sys
from collections import defaultdict

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import footprint_to_udf  # noqa: E402

MODELS = HERE.parent / "tests" / "fuzz" / "models.maude"

# per module and sort: its ACU operator (or None) and its other constructors (name, argument
# sorts); the first sort is the problem's
SIGS = {
    "FLAT": {"Bag": ("union", [("a", []), ("b", []), ("c", [])])},
    "CHAM": {"Sol": ("union", [("tok", []), ("cell", ["Sol"])])},
    "BOXED": {"Bag": ("union", [("a", []), ("box", ["Box"])]), "Box": (None, [("k", ["Bag"])])},
    "TWO": {"Proc": ("par", [("stop", []), ("choice", ["Choice"])]),
            "Choice": ("plus", [("tau", []), ("pre", ["Proc"])])},
    "NUMS": {"Bag": ("union", [("w", ["Num"]), ("c", ["Num", "Num"])]),
             "Num": (None, [("z", []), ("s", ["Num"])])},
    "CONF": {"Conf": (None, [("conf", ["Bag", "Pot", "Num"])]),
             "Bag": ("bu", [("p", ["Num"]), ("q", ["Pot"])]),
             "Pot": ("su", [("m", ["Num"]), ("r", ["Bag"])]),
             "Num": (None, [("z", []), ("s", ["Num"])])},
}

# deeper terms, more equations and higher multiplicities with --wide
WIDE = False


def term(rng, mod, sort, depth, xs):
    """A random term of `sort`; xs: the variable names per sort."""
    op, ctors = SIGS[mod][sort]
    var = lambda: f"'{rng.choice(xs[sort])}:{sort}"
    def ctor(n, args):
        return f"'{n}.{sort}" if not args else \
            f"'{n}[{', '.join(term(rng, mod, s, depth - 1, xs) for s in args)}]"
    leaves = [c for c in ctors if not c[1]]
    if depth <= 0 or rng.random() < 0.3:
        if xs.get(sort) and (rng.random() < 0.7 or not leaves):
            return var()
        if leaves:
            return ctor(*rng.choice(leaves))
        return var() if xs.get(sort) else ctor(*rng.choice(ctors))
    if op is None:
        return ctor(*rng.choice(ctors))
    parts = [var() if xs.get(sort) and rng.random() < 0.45 else ctor(*rng.choice(ctors))
             for _ in range(rng.randint(2, 6 if WIDE else 4))]
    return f"'{op}[{', '.join(parts)}]"


def problem(rng):
    mod = rng.choice(list(SIGS))
    sorts = list(SIGS[mod])
    xs = {s: [f"{s}{i}" for i in range(1, rng.randint(1, 3) + 1)] for s in sorts
          if SIGS[mod][s][0] or rng.random() < 0.5}
    top = sorts[0]
    depth = rng.randint(2, 3) if WIDE else 2
    eqs = [(term(rng, mod, top, depth, xs), term(rng, mod, top, depth, xs))
           for _ in range(rng.randint(1, 4 if WIDE else 3))]
    return mod, eqs


class Timeout(Exception):
    pass


def main():
    global WIDE
    args = sys.argv[1:]
    if args[:1] == ["--wide"]:
        WIDE, args = True, args[1:]
    save = None
    if args[:1] == ["--save"]:
        save, args = pathlib.Path(args[1]), args[2:]
    n = int(args[0]) if args else 300
    rng = random.Random(int(args[1]) if len(args) > 1 else 0)
    fails, ok, slow = defaultdict(list), 0, 0
    signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(Timeout()))
    for i in range(n):
        mod, eqs = problem(rng)
        signal.alarm(30)
        try:
            udf, st = footprint_to_udf.extract(str(MODELS), mod, eqs)
            if " occurs " in udf:
                # the checker has no occurs rule (the tactic maps it to clash, which needs
                # two constructor terms): Lean rejects this certificate
                fails["occurs step (Lean rejects)"].append((mod, eqs))
            elif st["leaves"] == st["unifiers"] == st["covered"]:
                ok += 1
            else:
                fails["leaves not all covered"].append((mod, eqs))
        except Timeout:
            slow += 1
        except Exception as e:
            fails[f"{type(e).__name__}: {str(e).splitlines()[0][:100]}"].append((mod, eqs))
        finally:
            signal.alarm(0)
    print(f"{n} problems: {ok} ok, {slow} timed out, {sum(map(len, fails.values()))} failed")
    for msg, ps in sorted(fails.items(), key=lambda kv: -len(kv[1])):
        mod, eqs = min(ps, key=lambda p: len(repr(p)))
        print(f"\n[{len(ps)}] {msg}\n    {mod}: " + " ;; ".join(f"{l} =? {r}" for l, r in eqs))
        if save:
            save.mkdir(parents=True, exist_ok=True)
            k = len(list(save.glob("*.maude")))
            eqn = " ;; ".join(f"eqn({l}, {r})" for l, r in eqs)
            (save / f"r{k:02d}.maude").write_text(
                f"***( {msg} )\nload models.maude\nselect SHOW .\nred certify('{mod}, {eqn}) .\n")


if __name__ == "__main__":
    main()
