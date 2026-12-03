import conPanna.Certification.Tactic.Certify

/-! An atom holding a bag variable of its own equation, `X + cell(X) ≟ Y + cell(Z)`: the
certificate names `cell(X)` by a fresh variable (ABSTRACT) before the ACU step. -/

open Unification

namespace UdfTest.Abstract

namespace Ctor
inductive Sol where
  | empty
  | tok
  | cell (S : Sol)
  | union (S T : Sol)
end Ctor

attribute [assoc, comm, id Ctor.Sol.empty] Ctor.Sol.union
#quotient_model

open Sol

def problem : Problem Sol (Sol × Sol × Sol) :=
  .bind fun (X, Y, Z) => (union X (cell X), union Y (cell Z))

/-- Maude's two unifiers: `cell(X)` is `Y`'s atom and `cell(Z)` one of `X`'s, or all equal. -/
def answers : UnifierSet (Sol × Sol × Sol) :=
  [ .bind fun ((U, W) : Sol × Sol) => (union (cell U) W, union (cell (union (cell U) W)) W, U),
    .bind fun (U : Sol) => (U, U, U) ]

theorem complete : Unification.complete problem answers := by
  certify_comp

theorem sound : Unification.sound problem answers := by
  certify_sound

end UdfTest.Abstract
