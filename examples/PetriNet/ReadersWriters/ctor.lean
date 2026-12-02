import conPanna.Maude.Tactic.DumpModel
import examples.PetriNet.Net

/-!
Readers-writers as a Petri net, N processes: the markings. The places are constants of the
marking sort, and `union` is ACU with identity `empty`; `#quotient_model` generates the
quotient. The resource place `tok` holds two tokens; a reader takes one, a writer both.
The `MarkingSort` instance makes it the marking sort of a Petri net (`../Net.lean`).
-/

namespace ReadersWriters

namespace Free
inductive Marking where
  | empty
  | idle
  | reading
  | writing
  | tok
  | union (M N : Marking)
end Free

attribute [assoc, comm, id Free.Marking.empty] Free.Marking.union
#quotient_model

open PetriNet Marking in
/-- The markings of readers-writers are a Petri net's: their atoms are the places. -/
instance : MarkingSort Marking union empty :=
  ⟨Marking.Atom, toMultiset, toMultiset_union, toMultiset_empty⟩

end ReadersWriters
