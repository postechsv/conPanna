import conPanna.Maude.Tactic.DumpModel

/-!
CCS by reduction semantics (Milner, "Communicating and Mobile Systems: the π-calculus",
1999, ch. 4): the processes. A process is a parallel composition of choices and calls of
process constants; a choice is a sum of prefixed processes `α.P`. Both are bags, and the two
sorts are mutually cyclic: a choice holds processes, a process holds choices.

Declared Maude-style: `par` is ACU with identity `nil`, `plus` is ACU with identity `zero`;
`#quotient_model` generates both quotients. Recursion is by process constants: `call A`
stands for the constant `A`, unfolded by a rule `A | R ⇒ P | R` for its definition
`A ≝ P` (`rule.lean`).

Not supported, compared with full CCS:
* restriction `(νa)P`: it binds a channel name, so it needs α-equivalence, fresh names and
  scope extrusion `(νa)P | Q ≡ (νa)(P | Q)` (`a` not free in `Q`); these are laws of
  binders, not ACU laws, and neither the quotient generator nor the checker handles them.
  For a closed system without dynamic creation of names, distinct global channel names
  stand in for top-level restriction;
* relabelling `P[f]`;
* value passing (`c(x).P`, `c̄⟨v⟩.P`): channels carry no data; over a finite domain, one
  channel per value encodes it;
* parametrised process constants (`A(x) ≝ P`): constants take no arguments;
* reduction under prefixes or in choices is not needed (CCS reduces neither), but with
  restriction absent, rules apply to the whole parallel composition only.
-/

namespace CCS

namespace Ctor

/-- The channels: `p` takes the semaphore, `v` gives it back. -/
inductive Chan where
  | p
  | v

/-- The actions: input `c`, output `c̄`, and the silent `τ`. -/
inductive Act where
  | inp (c : Chan)
  | out (c : Chan)
  | tau

/-- The process constants. -/
inductive Const where
  | sem
  | client

mutual
inductive Proc where
  | nil
  | call (A : Const)
  | choice (M : Choice)
  | par (P Q : Proc)
inductive Choice where
  | zero
  | pre (a : Act) (P : Proc)
  | plus (M N : Choice)
end

end Ctor

attribute [assoc, comm, id Ctor.Proc.nil] Ctor.Proc.par
attribute [assoc, comm, id Ctor.Choice.zero] Ctor.Choice.plus
#quotient_model

end CCS
