import examples.Cham.ctor
import conPanna.Core.Rewriting

/-!
The machine: a token crosses a membrane, inward or outward. `R` is the rest of the
solution, and `S` the rest of the cell's contents.
-/

namespace Cham

open Expresso Solution

/-- `tok, cell(S), R ⇒ cell(tok, S), R`: a token enters a cell. -/
def enterR : Rule Solution := .bind fun ((S, R) : Solution × Solution) =>
  { lhs := union tok (union (cell S) R), rhs := union (cell (union tok S)) R }

/-- `cell(tok, S), R ⇒ tok, cell(S), R`: a token leaves a cell. -/
def exitR : Rule Solution := .bind fun ((S, R) : Solution × Solution) =>
  { lhs := union (cell (union tok S)) R, rhs := union tok (union (cell S) R) }

def cham : System Solution := [enterR, exitR]

end Cham
