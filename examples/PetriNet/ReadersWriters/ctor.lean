import conPanna.Dumper

/-!
Readers-writers as a Petri net, N processes: the markings. The places are constants of the
marking sort, and `union` is ACU with identity `empty`; `#quotient_model` generates the
quotient. The resource place `tok` holds two tokens; a reader takes one, a writer both.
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

#quotient_model Free.Marking acu Free.Marking.union Free.Marking.empty

end ReadersWriters
