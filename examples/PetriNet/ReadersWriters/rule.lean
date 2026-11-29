import examples.PetriNet.ReadersWriters.ctor
import conPanna.core

/-!
Readers-writers: the net, as data. In the comments, `(p)` is a place, `|t|` a transition,
and the arcs show the tokens a transition consumes (left) and produces (right); `2·(tok)`
is an arc of weight 2. A transition consuming `pre` and producing `post` is the rule
`pre ∪ R ⇒ post ∪ R`, where `R` is the rest of the marking.
-/

namespace ReadersWriters

open Expresso Marking

/-- The transition consuming `pre` and producing `post`. -/
abbrev transition (pre post : Marking) : Rule Marking :=
  .bind fun (R : Marking) => { lhs := union pre R, rhs := union post R }

/-- `(idle), (tok) ──▶ |startRead| ──▶ (reading)`: start reading, taking one token. -/
def startRead := transition (union idle tok) reading

/-- `(reading) ──▶ |endRead| ──▶ (idle), (tok)`: stop reading, returning the token. -/
def endRead := transition reading (union idle tok)

/-- `(idle), 2·(tok) ──▶ |startWrite| ──▶ (writing)`: start writing, taking both tokens. -/
def startWrite := transition (union (union idle tok) tok) writing

/-- `(writing) ──▶ |endWrite| ──▶ (idle), 2·(tok)`: stop writing, returning both tokens. -/
def endWrite := transition writing (union (union idle tok) tok)

def net : System Marking := [startRead, endRead, startWrite, endWrite]

end ReadersWriters
