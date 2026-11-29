import examples.PetriNet.Ticket.ctor
import conPanna.core

/-!
The ticket machine: the transitions of Fig. 7, each with the paper's Maude rule
(`@` is the paper's multiset union). In the Petri net notation, `(p)` is a place, `|t|` a
transition, and `k·(p)` an arc of weight `k`. A transition consumes the tokens `pre` and
produces `post`: the rule `pre @ R ⇒ post @ R`, where `R` is the rest of the marking.
-/

namespace Ticket

open Expresso Marking

/-- The transition consuming `pre` and producing `post`. -/
abbrev transition (pre post : Marking) : Rule Marking :=
  .bind fun (R : Marking) => { lhs := union pre R, rhs := union post R }

/-- `rl b-t1 : $ => t1 @ q @ q` · `(dollar) ──▶ |b-t1| ──▶ (t1), 2·(quarter)`:
a ticket t1 for a dollar, two quarters back. -/
def b_t1 := transition dollar (union (union t1 quarter) quarter)

/-- `rl b-t2 : $ => t2 @ q` · `(dollar) ──▶ |b-t2| ──▶ (t2), (quarter)`:
a ticket t2 for a dollar, one quarter back. -/
def b_t2 := transition dollar (union t2 quarter)

/-- `rl change : $ => q @ q @ q @ q` · `(dollar) ──▶ |change| ──▶ 4·(quarter)`:
four quarters for a dollar. -/
def change := transition dollar (union (union (union quarter quarter) quarter) quarter)

/-- `rl b'-t1 : q @ q => t1` · `2·(quarter) ──▶ |b'-t1| ──▶ (t1)`:
a ticket t1 for two quarters. -/
def b'_t1 := transition (union quarter quarter) t1

/-- `rl b'-t2 : q @ q @ q => t2` · `3·(quarter) ──▶ |b'-t2| ──▶ (t2)`:
a ticket t2 for three quarters. -/
def b'_t2 := transition (union (union quarter quarter) quarter) t2

def net : System Marking := [b_t1, b_t2, change, b'_t1, b'_t2]

end Ticket
