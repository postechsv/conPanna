import examples.CCS.ctor
import conPanna.Core.Rewriting

/-!
The reductions: a communication between two parallel choices offering `c̄` and `c`, a
silent step, and the unfolding of the process constants. A reduction commits a choice: the
other summands (`M`, `N`) are discarded. `R` is the rest of the parallel composition.

The constants: a semaphore and its clients.
* `Sem ≝ p̄.v.Sem`: hand out the semaphore on `p`, wait for it back on `v`;
* `Client ≝ p.τ.v̄.Client`: take the semaphore, work (the critical `τ`), give it back.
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

/-- `Sem | R ⇒ p̄.v.Sem | R`: unfold the semaphore. -/
def semR : Rule Proc := .bind fun (R : Proc) =>
  { lhs := par (call .sem) R,
    rhs := par (choice (pre (Act.out .p) (choice (pre (Act.inp .v) (call .sem))))) R }

/-- `Client | R ⇒ p.τ.v̄.Client | R`: unfold a client. -/
def clientR : Rule Proc := .bind fun (R : Proc) =>
  { lhs := par (call .client) R,
    rhs := par (choice (pre (Act.inp .p)
      (choice (pre Act.tau (choice (pre (Act.out .v) (call .client))))))) R }

def ccs : System Proc := [commR, tauR, semR, clientR]

end CCS
