import conPanna.Dumper

/-!
The subway ticket machine of Meseguer, "Conditional rewriting logic as a unified model of
concurrency" (TCS 96, 1992), §5.3.1, Fig. 7: the markings. A dollar (`$` in the paper) or
quarters (`q`) buy a ticket `t1` (50¢) or a longer-distance ticket `t2` (75¢).

As in the paper, the places are constants of the marking sort, and `union` (the paper's `@`)
is ACU with identity `empty`; `#quotient_model` generates the quotient.
-/

namespace Ticket

namespace Free
inductive Marking where
  | empty
  | dollar      -- `$`
  | quarter     -- `q`
  | t1
  | t2
  | union (M N : Marking)
end Free

#quotient_model Free.Marking acu Free.Marking.union Free.Marking.empty

end Ticket
