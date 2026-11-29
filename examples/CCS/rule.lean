import examples.CCS.ctor
import conPanna.core

/-!
The reductions: a communication between two parallel choices offering `c̄` and `c`, and a
silent step. A reduction commits a choice: the other summands (`M`, `N`) are discarded.
`R` is the rest of the parallel composition.
-/

namespace CCS

open Expresso Proc Choice

/-- `(c̄.P + M) | (c.Q + N) | R ⇒ P | Q | R`: communication on `c`. -/
def commR : Rule Proc :=
  .bind fun ((c, P, M, Q, N, R) : Chan × Proc × Choice × Proc × Choice × Proc) =>
    { lhs := par (choice (plus (pre (Act.out c) P) M))
        (par (choice (plus (pre (Act.inp c) Q) N)) R),
      rhs := par P (par Q R) }

/-- `(τ.P + M) | R ⇒ P | R`: a silent step. -/
def tauR : Rule Proc := .bind fun ((P, M, R) : Proc × Choice × Proc) =>
  { lhs := par (choice (plus (pre Act.tau P) M)) R, rhs := par P R }

def ccs : System Proc := [commR, tauR]

end CCS
