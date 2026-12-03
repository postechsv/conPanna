import conPanna.Maude.Tactic.DumpModel
import examples.PetriNet.Net

/-!
The subway ticket machine of Meseguer, "Conditional rewriting logic as a unified model of
concurrency" (TCS 96, 1992), §5.3.1, Fig. 7: the markings. A dollar (`$` in the paper) or
quarters (`q`) buy a ticket `t1` (50¢) or a longer-distance ticket `t2` (75¢).

As in the paper, the places are constants of the marking sort, and `union` (the paper's `@`)
is ACU with identity `empty`; `#quotient_model` generates the quotient.
The `MarkingSort` instance makes it the marking sort of a Petri net (`../Net.lean`).
-/

namespace Ticket

namespace Ctor
inductive Marking where
  | empty
  | dollar      -- `$`
  | quarter     -- `q`
  | t1
  | t2
  | union (M N : Marking)
end Ctor

attribute [assoc, comm, id Ctor.Marking.empty] Ctor.Marking.union
#quotient_model

open PetriNet Marking in
/-- The markings of the machine are a Petri net's: their atoms are the places. -/
instance : MarkingSort Marking union empty :=
  ⟨Marking.Atom, toMultiset, toMultiset_union, toMultiset_empty⟩

end Ticket
