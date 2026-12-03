# Signature: declaring sorts with ACU laws

`#quotient_model` turns a Maude-style signature into Lean types where `=` holds modulo the
laws of its operators.

## 1. Write the signature

Put all your types in one namespace of your choice (here `Ctor`), as ordinary inductive
types and structures. An operator with laws is an ordinary constructor; declare its laws
there, as Maude's `[assoc comm id: empty]`:

```lean
namespace Bakery

namespace Ctor
inductive Mode where
  | idle
  | wait (ticket : Nat)
  | crit (ticket : Nat)

inductive ProcSet where
  | empty
  | single (m : Mode)
  | union (P Q : ProcSet)

structure Conf where
  next : Nat
  serving : Nat
  procs : ProcSet

attribute [assoc, comm, id ProcSet.empty] ProcSet.union
end Ctor

#quotient_model Ctor

end Bakery
```

## 2. What you get

`#quotient_model Ctor` defines every type of `Ctor` again, here in `Bakery`, and prints
the definitions:

```
inductive Mode where ...            -- a plain copy

inductive ProcSet where             -- a quotient
  | empty
  | single (m : Mode)
  | union (P : ProcSet) (Q : ProcSet)
quotient by
  union (union a b) c = union a (union b c)
  union a b = union b a
  union a empty = a

structure Conf where ...            -- a plain copy, now holding the quotient ProcSet
```

From now on use `Bakery.Mode`, `Bakery.ProcSet`, `Bakery.Conf`; `Ctor` is only the input.
Pattern matching, structure fields and your own `def Mode.isCrit` work as usual.

## 3. Reasoning about a bag

`=` on `ProcSet` already means equal modulo the laws:

```lean
example (a b : ProcSet) : ProcSet.union a b = ProcSet.union b a :=
  ProcSet.union_comm a b
example (a b c : ProcSet) : (a.union b).union c = (c.union a).union b := by
  ac_rfl
```

A bag is the multiset of its atoms (the values built by `single` and the other non-laws
constructors). To use Mathlib's multiset lemmas, go through `toMultiset`:

```lean
-- simp lemmas: (union X Y).toMultiset = X.toMultiset + Y.toMultiset, …
def modes (P : ProcSet) : Multiset Mode := P.toMultiset.map fun | .single m => m
example (X Y : ProcSet) : modes (X.union Y) = modes X + modes Y := by
  simp [modes]
```

`ProcSet.ext_iff` turns `a = b` into `a.toMultiset = b.toMultiset`.

## 4. Rules

- One namespace per signature, one `#quotient_model` for it.
- Only `assoc`, `comm` and `id` together, and one such operator per type.
- Cycles are fine (a `Tree` holding a `Forest`, a bag of `Tree`s): declare them `mutual`.
- Types with parameters are not supported.

## 5. How the tools find these sorts

`#quotient_model` records each quotient in a registry (`Registry.lean`): its type, its
constructors, and its ACU operator and identity. The Maude side (`#dump_model`, `narrow`,
`maude_match`) and certification (`certify_comp`, `certify_sound`) look them up there. The
checker itself trusts none of it: it uses the generated lemmas (`toMultiset_union`, …) to
prove the laws of its model.
