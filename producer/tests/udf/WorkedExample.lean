import conPanna.Certification.Tactic.Certify

/-! Two ACU sorts, one inside the other's atoms: baskets of fruit bags. -/

open Unification

namespace WorkedExample

namespace Ctor

inductive Fruit where
  | a | b

inductive Fruits where
  | noFruit
  | fruit (x : Fruit)
  | addF (X Y : Fruits)

inductive Basket where
  | f (x : Fruits)

inductive Baskets where
  | noBasket
  | basket (x : Basket)
  | addB (X Y : Baskets)

end Ctor

attribute [assoc, comm, id Ctor.Fruits.noFruit] Ctor.Fruits.addF
attribute [assoc, comm, id Ctor.Baskets.noBasket] Ctor.Baskets.addB
#quotient_model

open Fruit Basket Fruits Baskets

def problem : Problem Baskets (Fruits × Fruits × Fruits × Baskets × Baskets × Baskets) :=
  .bind fun (X, Y, W, R, S, T) =>
    (addB (addB R (basket (f (addF (fruit a) X)))) (basket (f Y)),
     addB (addB S T) (basket (f (addF (fruit a) W))))

def answers : UnifierSet (Fruits × Fruits × Fruits × Baskets × Baskets × Baskets) :=
  [ -- A, B into S or T; C from R
    .bind fun ((X, Y, W, Z₁, Z₂) : Fruits × Fruits × Fruits × Baskets × Baskets) =>
      (X, Y, W, addB (addB (basket (f (addF (fruit a) W))) Z₁) Z₂,
        addB (addB (basket (f (addF (fruit a) X))) (basket (f Y))) Z₁, Z₂),
    .bind fun ((X, Y, W, Z₁, Z₂) : Fruits × Fruits × Fruits × Baskets × Baskets) =>
      (X, Y, W, addB (addB (basket (f (addF (fruit a) W))) Z₁) Z₂,
        addB (basket (f (addF (fruit a) X))) Z₁, addB (basket (f Y)) Z₂),
    .bind fun ((X, Y, W, Z₁, Z₂) : Fruits × Fruits × Fruits × Baskets × Baskets) =>
      (X, Y, W, addB (addB (basket (f (addF (fruit a) W))) Z₁) Z₂,
        addB (basket (f Y)) Z₁, addB (basket (f (addF (fruit a) X))) Z₂),
    .bind fun ((X, Y, W, Z₁, Z₂) : Fruits × Fruits × Fruits × Baskets × Baskets) =>
      (X, Y, W, addB (addB (basket (f (addF (fruit a) W))) Z₁) Z₂,
        Z₁, addB (addB (basket (f (addF (fruit a) X))) (basket (f Y))) Z₂),
    -- B = C (Y = {a} ∪ W); A into S or T
    .bind fun ((X, W, Z₁, Z₂) : Fruits × Fruits × Baskets × Baskets) =>
      (X, addF (fruit a) W, W, addB Z₁ Z₂, addB (basket (f (addF (fruit a) X))) Z₁, Z₂),
    .bind fun ((X, W, Z₁, Z₂) : Fruits × Fruits × Baskets × Baskets) =>
      (X, addF (fruit a) W, W, addB Z₁ Z₂, Z₁, addB (basket (f (addF (fruit a) X))) Z₂),
    -- A = C (X = W); B into S or T
    .bind fun ((Y, W, Z₁, Z₂) : Fruits × Fruits × Baskets × Baskets) =>
      (W, Y, W, addB Z₁ Z₂, addB (basket (f Y)) Z₁, Z₂),
    .bind fun ((Y, W, Z₁, Z₂) : Fruits × Fruits × Baskets × Baskets) =>
      (W, Y, W, addB Z₁ Z₂, Z₁, addB (basket (f Y)) Z₂) ]

theorem complete : Unification.complete problem answers := by
  certify_comp

theorem sound : Unification.sound problem answers := by
  certify_sound

end WorkedExample
