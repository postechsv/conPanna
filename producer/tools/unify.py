#!/usr/bin/env python3
"""Unifiers and their completeness certificates, for the Lean tactic `maude_unify`.

  python3 producer/tools/unify.py request.json > reply.json

Request: {"model": "producer/.cache/ctor-<hash>.maude", "certify": true,
          "problems": [{"lhs": T, "rhs": T, "vars": [{"name": X, "sort": S}, ...]}, ...]}
Reply:   {"unifiers": [[{"X": T, ...}, ...], ...], "udf": [text, ...]}

A term T is {"var": name, "sort": S} or {"op": name, "sort": S, "args": [T, ...]}. For each
problem, one run of the instrumented Maude computes Maude's filtered unifiers (from its
footprint, in Maude's own variable names) and their completeness certificate, a UDF derivation
(footprint_to_udf.py). Untrusted: Lean checks the certificate.

With CONPANNA_DUMP=<dir> set, each problem's footprint and certificate are also written to
<dir> (footprint.txt, cert.udf; numbered when there are several). Unset: no effect.
"""
import json, os, sys


def render(t):
    """A JSON term as a Maude meta-term."""
    if "var" in t:
        return f"'{t['var']}:{t['sort']}"
    if not t["args"]:
        return f"'{t['op']}.{t['sort']}"
    return f"'{t['op']}[" + ", ".join(render(a) for a in t["args"]) + "]"


def term_json(t):
    """A term of footprint_to_udf as a JSON term."""
    import footprint_to_udf as tu
    if isinstance(t, tu.V):
        return {"var": t.name, "sort": t.sort}
    return {"op": t.op, "args": [term_json(a) for a in t.args]}


def dump(i, n, footprint, udf):
    """With CONPANNA_DUMP=<dir>: Maude's footprint and the certificate, as files."""
    out = os.environ.get("CONPANNA_DUMP")
    if not out:
        return
    os.makedirs(out, exist_ok=True)
    k = f"-{i}" if n > 1 else ""
    with open(os.path.join(out, f"footprint{k}.txt"), "w") as f:
        f.write(footprint)
    with open(os.path.join(out, f"cert{k}.udf"), "w") as f:
        f.write(udf + "\n")


def equations(p):
    """A request's problem as meta-level equations."""
    return [(render(p["lhs"]), render(p["rhs"]))]


def certify(req):
    import footprint_to_udf as tu
    model = os.path.abspath(req["model"])
    unifiers, udfs = [], []
    for i, p in enumerate(req["problems"]):
        context = [tu.V(v["name"], v["sort"]) for v in p.get("vars", [])]
        # 1. the single run of the instrumented Maude: its footprint
        footprint, out = tu.unify(model, "CTOR", equations(p))
        # 2. the certificate, translated from the footprint
        text, st = tu.translate(model, "CTOR", equations(p), footprint, out, context=context, canonical=True)
        if st["covered"] < st["leaves"]:
            raise SystemExit(f"unify.py: a leaf of the derivation is not covered\n\n{text}")
        unifiers.append([{x.name: term_json(t) for x, t in a.items()} for a in st["answer_terms"]])
        udfs.append(text)
        dump(i, len(req["problems"]), footprint, text)
    json.dump({"unifiers": unifiers, "udf": udfs}, sys.stdout)


def main():
    req = json.load(open(sys.argv[1]) if len(sys.argv) > 1 else sys.stdin)
    certify(req)


if __name__ == "__main__":
    main()
