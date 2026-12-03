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
#dump_model Conf

end Bakery
```

It is the same signature as this Maude module, which `#dump_model` prints (and writes for
the Maude side):

```
fmod CTOR is
  protecting NAT-CTOR .
  sorts Conf ProcSet Mode .
  op Conf : Nat Nat ProcSet -> Conf [ctor] .
  op empty : -> ProcSet [ctor] .
  op single : Mode -> ProcSet [ctor] .
  op union : ProcSet ProcSet -> ProcSet [ctor assoc comm id: empty] .
  op idle : -> Mode [ctor] .
  op wait : Nat -> Mode [ctor] .
  op crit : Nat -> Mode [ctor] .
endfm
```

## 2. What you get

`#quotient_model Ctor` defines every type of `Ctor` again, here in `Bakery`. In effect:

```lean
-- a type without laws: a plain copy
inductive Mode where
  | idle
  | wait (ticket : Nat)
  | crit (ticket : Nat)

-- a type with laws: its free terms, the laws as a relation (closed under the constructors) …
inductive ProcSet.Internal.Free where
  | empty
  | single (m : Mode)
  | union (P Q : ProcSet.Internal.Free)

inductive ProcSet.Internal.Rel : ProcSet.Internal.Free → ProcSet.Internal.Free → Prop where
  | assoc (a b c) : Rel (.union (.union a b) c) (.union a (.union b c))
  | comm (a b)    : Rel (.union a b) (.union b a)
  | unit (a)      : Rel (.union a .empty) a
  | union_0       : Rel a a' → Rel (.union a b) (.union a' b)
  | union_1       : Rel b b' → Rel (.union a b) (.union a b')

-- … and the quotient, with the constructors lifted to it
def ProcSet := Quot ProcSet.Internal.Rel
def ProcSet.empty : ProcSet := Quot.mk _ .empty
def ProcSet.single (m : Mode) : ProcSet := Quot.mk _ (.single m)
def ProcSet.union : ProcSet → ProcSet → ProcSet := …   -- Quot.lift, by union_0 and union_1

theorem ProcSet.union_comm (a b : ProcSet) : a.union b = b.union a := …   -- Quot.sound (.comm ..)
-- also union_assoc, union_empty, empty_union, and the multiset view (§3)

-- a type above the quotient: a plain copy, now holding the quotient
structure Conf where
  next : Nat
  serving : Nat
  procs : ProcSet
```

From now on use `Bakery.Mode`, `Bakery.ProcSet`, `Bakery.Conf`; `Ctor` is only the input,
and nothing refers to it. Pattern matching, structure fields and your own
`def Mode.isCrit` work as usual. The command prints these definitions and the theorems it
proved.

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

### Example: solving a bag equation

Take a bag of two letters:

```lean
namespace Ctor
inductive Elem where
  | a | b
inductive Bag where
  | empty
  | single (e : Elem)
  | union (X Y : Bag)
attribute [assoc, comm, id Bag.empty] Bag.union
end Ctor
#quotient_model Ctor
open Bag
```

Every solution of `X + {a} = Y + {b}` (write `+` for `union` and `{a}` for `single .a`) has
the form `X = Z + {b}`, `Y = Z + {a}`. By hand, with the multiset view:

```lean
theorem by_hand (X Y : Bag) (h : union X (single .a) = union Y (single .b)) :
    ∃ Z, X = union Z (single .b) ∧ Y = union Z (single .a) := by
  classical   -- decidable equality of atoms, for `Multiset.erase`
  -- 1. bags to multisets: X + {a} = Y + {b}
  have h' := congrArg Bag.toMultiset h
  simp only [Bag.toMultiset_union, Bag.toMultiset_single] at h'
  -- 2. b is on the right, and b ≠ a, so b is in X; likewise a is in Y
  have hb : Atom.single .b ∈ X.toMultiset := by
    have : Atom.single .b ∈ X.toMultiset + {Atom.single .a} := by rw [h']; simp
    simpa using this
  have ha : Atom.single .a ∈ Y.toMultiset := by
    have : Atom.single .a ∈ Y.toMultiset + {Atom.single .b} := by rw [← h']; simp
    simpa using this
  -- 3. Z is X without b; remove a and b from both sides of h': X − {b} = Y − {a}
  let Z := ofMultiset (X.toMultiset.erase (Atom.single .b))
  have hZ : X.toMultiset.erase (Atom.single .b) = Y.toMultiset.erase (Atom.single .a) := by
    have := congrArg (fun m => (m.erase (Atom.single .a)).erase (Atom.single .b)) h'
    simp only at this
    rwa [Multiset.erase_add_right_pos _ (Multiset.mem_singleton_self _), Multiset.erase_singleton,
      add_zero, Multiset.erase_add_left_neg _ (by simp), Multiset.erase_add_right_pos _
      (Multiset.mem_singleton_self _), Multiset.erase_singleton, add_zero] at this
  -- 4. multisets back to bags: X = (X − {b}) + {b} and Y = (Y − {a}) + {a}
  refine ⟨Z, ?_, ?_⟩
  · apply Bag.ext_iff.2
    simp only [Z, Bag.toMultiset_union, Bag.toMultiset_single, Bag.toMultiset_ofMultiset]
    rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hb]
  · apply Bag.ext_iff.2
    simp only [Z, Bag.toMultiset_union, Bag.toMultiset_single, Bag.toMultiset_ofMultiset, hZ]
    rw [add_comm, Multiset.singleton_add, Multiset.cons_erase ha]
```

Two kinds of work are in this proof:
- **Steps 1 and 4 rest on the generated lemmas.** Without them you would reason about
  `Rel` directly, by induction over assoc, comm and unit steps. `#quotient_model` does this
  once for the whole signature.
- **Steps 2 and 3 are specific to this equation.** With more variables or nested bags, they
  become a case split over every way to distribute the atoms. `certify_comp` does that part:

```lean
def problem : Problem Bag (Bag × Bag) :=
  .bind fun (X, Y) => (union X (single .a), union Y (single .b))
def answers : UnifierSet (Bag × Bag) :=
  [.bind fun (Z : Bag) => (union Z (single .b), union Z (single .a))]
theorem complete : Unification.complete problem answers := by certify_comp
```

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
