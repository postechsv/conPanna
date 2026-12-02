import conPanna.Certification.Tactic.Certify
set_option linter.style.longLine false
open Unification

namespace FuzzFLAT
namespace Free
inductive Bag where
  | empty | a | b | c | union (x y : Bag)
end Free
attribute [assoc, comm, id Free.Bag.empty] Free.Bag.union
#quotient_model
structure Sys2 where
  p : Bag
  q : Bag
structure Sys3 where
  p : Bag
  q : Bag
  r : Bag
end FuzzFLAT

namespace FuzzCHAM
namespace Free
inductive Sol where
  | empty | tok | cell (S : Sol) | union (x y : Sol)
end Free
attribute [assoc, comm, id Free.Sol.empty] Free.Sol.union
#quotient_model
structure Sys2 where
  p : Sol
  q : Sol
structure Sys3 where
  p : Sol
  q : Sol
  r : Sol
end FuzzCHAM

namespace FuzzBOXED
namespace Free
mutual
inductive Bag where
  | empty | a | box (b : Box) | union (x y : Bag)
inductive Box where
  | k (B : Bag)
end
end Free
attribute [assoc, comm, id Free.Bag.empty] Free.Bag.union
#quotient_model
structure Sys2 where
  p : Bag
  q : Bag
structure Sys3 where
  p : Bag
  q : Bag
  r : Bag
end FuzzBOXED

namespace FuzzTWO
namespace Free
mutual
inductive Proc where
  | nil | stop | choice (C : Choice) | par (P Q : Proc)
inductive Choice where
  | zero | pre (P : Proc) | tau | plus (M N : Choice)
end
end Free
attribute [assoc, comm, id Free.Proc.nil] Free.Proc.par
attribute [assoc, comm, id Free.Choice.zero] Free.Choice.plus
#quotient_model
structure Sys2 where
  p : Proc
  q : Proc
structure Sys3 where
  p : Proc
  q : Proc
  r : Proc
end FuzzTWO

namespace FuzzNUMS
namespace Free
inductive Bag where
  | empty | w (n : Nat) | c (n m : Nat) | union (x y : Bag)
end Free
attribute [assoc, comm, id Free.Bag.empty] Free.Bag.union
#quotient_model
structure Sys2 where
  p : Bag
  q : Bag
structure Sys3 where
  p : Bag
  q : Bag
  r : Bag
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'cell['tok.Sol], 'Sol2:Sol, 'Sol2:Sol] =? 'union['cell['union['cell['Sol1:Sol], 'tok.Sol, 'cell['Sol1:Sol]]], 'tok.Sol, 'Sol1:Sol, 'tok.Sol]
def p0 : Problem Sol (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => ((union tok (union (cell tok) (union v_Sol2 v_Sol2))), (union (cell (union (cell v_Sol1) (union tok (cell v_Sol1)))) (union tok (union v_Sol1 tok))))
def u0 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c0 : Unification.complete p0 u0 := by certify_comp
theorem s0 : Unification.sound p0 u0 := by certify_sound
end FuzzCHAM

namespace FuzzCHAM
open Sol
-- 'tok.Sol =? 'tok.Sol ;; 'Sol2:Sol =? 'Sol2:Sol ;; 'union['Sol1:Sol, 'cell['union['tok.Sol, 'Sol1:Sol, 'Sol2:Sol]], 'tok.Sol, 'Sol1:Sol] =? 'union['Sol2:Sol, 'Sol2:Sol, 'Sol1:Sol]
def p1 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨tok, v_Sol2, (union v_Sol1 (union (cell (union tok (union v_Sol1 v_Sol2))) (union tok v_Sol1)))⟩, ⟨tok, v_Sol2, (union v_Sol2 (union v_Sol2 v_Sol1))⟩)
def u1 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c1 : Unification.complete p1 u1 := by certify_comp
theorem s1 : Unification.sound p1 u1 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'union['a.Bag, 'a.Bag, 'Bag1:Bag, 'box['k['Bag1:Bag]]] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag2:Bag, 'box['k['a.Bag]]]
def p2 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => ((union a (union a (union v_Bag1 (box (k v_Bag1))))), (union v_Bag1 (union v_Bag1 (union v_Bag2 (box (k a))))))
def u2 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (_ : Unit) => (a, a)]
theorem c2 : Unification.complete p2 u2 := by certify_comp
theorem s2 : Unification.sound p2 u2 := by certify_sound
end FuzzBOXED
