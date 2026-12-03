import conPanna.Certification.Tactic.Certify

/-! `X ∪ {w(N)} = Y ∪ {w(M)}`: the atoms are merged (N = M) or kept apart. -/

open Unification

namespace UdfTest.T4

inductive Elem where
  | w (n : Nat)

namespace Ctor
inductive Bag where
  | empty
  | single (e : Elem)
  | union (X Y : Bag)
end Ctor

attribute [assoc, comm, id Ctor.Bag.empty] Ctor.Bag.union
#quotient_model

open Bag

def problem : Problem Bag (Bag × Bag × Nat × Nat) :=
  .bind fun (X, Y, N, M) => (union X (single (Elem.w N)), union Y (single (Elem.w M)))

def answers : UnifierSet (Bag × Bag × Nat × Nat) :=
  [.bind fun ((Z, U) : Bag × Nat) => (Z, Z, U, U),
   .bind fun ((Z, N, M) : Bag × Nat × Nat) =>
     (union Z (single (Elem.w M)), union Z (single (Elem.w N)), N, M)]

theorem complete : Unification.complete problem answers := by
  certify_comp

end UdfTest.T4
