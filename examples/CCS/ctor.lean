import conPanna.Dumper

/-!
CCS by reduction semantics (Milner, "Communicating and Mobile Systems: the π-calculus",
1999, ch. 4), without restriction or recursion: the processes. A process is a parallel
composition of choices; a choice is a sum of prefixed processes `α.P`. Both are bags, and
the two sorts are mutually cyclic: a choice holds processes, a process holds choices.

Declared Maude-style: `par` is ACU with identity `nil`, `plus` is ACU with identity `zero`;
`#quotient_model` generates both quotients.
-/

namespace CCS

/-- The channels. -/
inductive Chan where
  | lock

/-- The actions: input `c`, output `c̄`, and the silent `τ`. -/
inductive Act where
  | inp (c : Chan)
  | out (c : Chan)
  | tau

namespace Free
mutual
inductive Proc where
  | nil
  | choice (M : Choice)
  | par (P Q : Proc)
inductive Choice where
  | zero
  | pre (a : Act) (P : Proc)
  | plus (M N : Choice)
end
end Free

attribute [assoc, comm, id Free.Proc.nil] Free.Proc.par
attribute [assoc, comm, id Free.Choice.zero] Free.Choice.plus
#quotient_model

end CCS
