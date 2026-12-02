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
structure Sys4 where
  p : Bag
  q : Bag
  r : Bag
  s : Bag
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
structure Sys4 where
  p : Sol
  q : Sol
  r : Sol
  s : Sol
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
structure Sys4 where
  p : Bag
  q : Bag
  r : Bag
  s : Bag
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
structure Sys4 where
  p : Proc
  q : Proc
  r : Proc
  s : Proc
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
structure Sys4 where
  p : Bag
  q : Bag
  r : Bag
  s : Bag
end FuzzNUMS

namespace FuzzCONF
namespace Free
mutual
inductive Bag where
  | none | p (n : Nat) | q (P : Pot) | bu (x y : Bag)
inductive Pot where
  | nil | m (n : Nat) | r (B : Bag) | su (x y : Pot)
end
end Free
attribute [assoc, comm, id Free.Bag.none] Free.Bag.bu
attribute [assoc, comm, id Free.Pot.nil] Free.Pot.su
#quotient_model
structure Conf where
  b : Bag
  p : Pot
  n : Nat
abbrev conf (b : Bag) (p : Pot) (n : Nat) : Conf := ⟨b, p, n⟩
structure Sys2 where
  p : Conf
  q : Conf
structure Sys3 where
  p : Conf
  q : Conf
  r : Conf
structure Sys4 where
  p : Conf
  q : Conf
  r : Conf
  s : Conf
end FuzzCONF

namespace FuzzCHAM
open Sol
-- 'union['Sol2:Sol, 'tok.Sol, 'cell['Sol2:Sol]] =? 'union['tok.Sol, 'cell['union['Sol1:Sol, 'tok.Sol, 'Sol1:Sol, 'Sol1:Sol]], 'cell['union['Sol2:Sol, 'tok.Sol, 'cell['Sol2:Sol], 'cell['Sol2:Sol], 'tok.Sol]]] ;; 'union['cell['tok.Sol], 'cell['union['Sol1:Sol, 'tok.Sol, 'Sol2:Sol, 'Sol2:Sol]], 'cell['union['cell['Sol2:Sol], 'Sol2:Sol, 'cell['Sol2:Sol], 'cell['Sol2:Sol], 'cell['Sol1:Sol], 'Sol1:Sol]]] =? 'Sol2:Sol ;; 'union['Sol1:Sol, 'tok.Sol] =? 'Sol1:Sol
def p30 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union v_Sol2 (union tok (cell v_Sol2))), (union (cell tok) (union (cell (union v_Sol1 (union tok (union v_Sol2 v_Sol2)))) (cell (union (cell v_Sol2) (union v_Sol2 (union (cell v_Sol2) (union (cell v_Sol2) (union (cell v_Sol1) v_Sol1)))))))), (union v_Sol1 tok)⟩, ⟨(union tok (union (cell (union v_Sol1 (union tok (union v_Sol1 v_Sol1)))) (cell (union v_Sol2 (union tok (union (cell v_Sol2) (union (cell v_Sol2) tok))))))), v_Sol2, v_Sol1⟩)
def u30 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c30 : Unification.complete p30 u30 := by certify_comp
theorem s30 : Unification.sound p30 u30 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'stop.Proc ;; 'Proc1:Proc =? 'stop.Proc ;; 'par['Proc1:Proc, 'Proc1:Proc, 'Proc1:Proc] =? 'par['choice['plus['Choice2:Choice, 'Choice1:Choice]], 'Proc1:Proc, 'choice['plus['Choice1:Choice, 'pre['par['stop.Proc, 'choice['Choice1:Choice], 'choice['Choice1:Choice], 'Proc1:Proc]], 'Choice1:Choice, 'Choice1:Choice, 'tau.Choice]], 'Proc1:Proc, 'choice['plus['Choice1:Choice, 'tau.Choice, 'pre['Proc1:Proc], 'Choice1:Choice, 'pre['par['stop.Proc, 'choice['tau.Choice]]], 'pre['stop.Proc]]], 'Proc1:Proc] ;; 'par['choice['plus['Choice1:Choice, 'pre['Proc1:Proc], 'pre['par['Proc1:Proc, 'Proc1:Proc, 'Proc1:Proc, 'Proc1:Proc, 'Proc1:Proc, 'Proc1:Proc]], 'tau.Choice]], 'Proc1:Proc, 'choice['plus['pre['par['choice['tau.Choice], 'Proc1:Proc]], 'tau.Choice, 'Choice2:Choice, 'tau.Choice, 'pre['Proc1:Proc], 'tau.Choice]], 'choice['plus['tau.Choice, 'pre['par['Proc1:Proc, 'stop.Proc, 'Proc1:Proc]]]], 'stop.Proc, 'Proc1:Proc] =? 'Proc1:Proc
def p31 : Problem Sys4 (Choice × Choice × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1) : Choice × Choice × Proc) => (⟨v_Proc1, v_Proc1, (par v_Proc1 (par v_Proc1 v_Proc1)), (par (choice (plus v_Choice1 (plus (pre v_Proc1) (plus (pre (par v_Proc1 (par v_Proc1 (par v_Proc1 (par v_Proc1 (par v_Proc1 v_Proc1)))))) tau)))) (par v_Proc1 (par (choice (plus (pre (par (choice tau) v_Proc1)) (plus tau (plus v_Choice2 (plus tau (plus (pre v_Proc1) tau)))))) (par (choice (plus tau (pre (par v_Proc1 (par stop v_Proc1))))) (par stop v_Proc1)))))⟩, ⟨stop, stop, (par (choice (plus v_Choice2 v_Choice1)) (par v_Proc1 (par (choice (plus v_Choice1 (plus (pre (par stop (par (choice v_Choice1) (par (choice v_Choice1) v_Proc1)))) (plus v_Choice1 (plus v_Choice1 tau))))) (par v_Proc1 (par (choice (plus v_Choice1 (plus tau (plus (pre v_Proc1) (plus v_Choice1 (plus (pre (par stop (choice tau))) (pre stop))))))) v_Proc1))))), v_Proc1⟩)
def u31 : UnifierSet.{0, 0} (Choice × Choice × Proc) := []
theorem c31 : Unification.complete p31 u31 := by certify_comp
theorem s31 : Unification.sound p31 u31 := by certify_sound
end FuzzTWO

namespace FuzzBOXED
open Bag Box
-- 'Bag3:Bag =? 'a.Bag ;; 'Bag2:Bag =? 'Bag3:Bag ;; 'union['Bag2:Bag, 'box['k['union['Bag1:Bag, 'Bag3:Bag, 'box['k['Bag2:Bag]], 'Bag3:Bag, 'box['k['Bag1:Bag]], 'Bag3:Bag]]], 'Bag3:Bag, 'Bag1:Bag, 'Bag3:Bag, 'Bag2:Bag] =? 'Bag3:Bag
def p32 : Problem Sys3 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨v_Bag3, v_Bag2, (union v_Bag2 (union (box (k (union v_Bag1 (union v_Bag3 (union (box (k v_Bag2)) (union v_Bag3 (union (box (k v_Bag1)) v_Bag3))))))) (union v_Bag3 (union v_Bag1 (union v_Bag3 v_Bag2)))))⟩, ⟨a, v_Bag3, v_Bag3⟩)
def u32 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c32 : Unification.complete p32 u32 := by certify_comp
theorem s32 : Unification.sound p32 u32 := by certify_sound
end FuzzBOXED

namespace FuzzCHAM
open Sol
-- 'tok.Sol =? 'tok.Sol
def p33 : Problem Sol (Unit) := .bind fun (_ : Unit) => (tok, tok)
def u33 : UnifierSet.{0, 0} (Unit) := [.bind fun (_ : Unit) => ()]
theorem c33 : Unification.complete p33 u33 := by certify_comp
theorem s33 : Unification.sound p33 u33 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'union['c['Num1:Num, 'z.Num], 'Bag1:Bag, 'w['s['z.Num]]] =? 'Bag1:Bag ;; 'Bag1:Bag =? 'Bag1:Bag ;; 'union['w['z.Num], 'w['s['Num1:Num]], 'Bag1:Bag, 'c['z.Num, 'z.Num], 'w['s['z.Num]]] =? 'union['w['s['s['Num1:Num]]], 'Bag1:Bag, 'c['z.Num, 'z.Num], 'Bag1:Bag, 'Bag1:Bag, 'c['z.Num, 'Num1:Num]] ;; 'Bag1:Bag =? 'Bag1:Bag
def p34 : Problem Sys4 (Bag × Nat) := .bind fun ((v_Bag1, v_Num1) : Bag × Nat) => (⟨(union (c v_Num1 0) (union v_Bag1 (w (0 + 1)))), v_Bag1, (union (w 0) (union (w (v_Num1 + 1)) (union v_Bag1 (union (c 0 0) (w (0 + 1)))))), v_Bag1⟩, ⟨v_Bag1, v_Bag1, (union (w ((v_Num1 + 1) + 1)) (union v_Bag1 (union (c 0 0) (union v_Bag1 (union v_Bag1 (c 0 v_Num1)))))), v_Bag1⟩)
def u34 : UnifierSet.{0, 0} (Bag × Nat) := []
theorem c34 : Unification.complete p34 u34 := by certify_comp
theorem s34 : Unification.sound p34 u34 := by certify_sound
end FuzzNUMS

namespace FuzzTWO
open Proc Choice
-- 'Proc2:Proc =? 'par['Proc1:Proc, 'choice['plus['Choice1:Choice, 'tau.Choice, 'tau.Choice, 'Choice1:Choice]], 'choice['Choice1:Choice], 'choice['plus['pre['stop.Proc], 'Choice1:Choice, 'tau.Choice, 'pre['par['choice['Choice2:Choice], 'Proc3:Proc, 'Proc2:Proc, 'stop.Proc]]]], 'Proc3:Proc, 'Proc2:Proc] ;; 'Proc1:Proc =? 'par['choice['plus['Choice2:Choice, 'Choice2:Choice, 'tau.Choice, 'Choice1:Choice, 'tau.Choice]], 'choice['plus['pre['par['Proc1:Proc, 'Proc2:Proc, 'Proc3:Proc, 'stop.Proc, 'stop.Proc, 'Proc1:Proc]], 'pre['par['stop.Proc, 'stop.Proc, 'Proc2:Proc]], 'pre['par['Proc1:Proc, 'choice['Choice1:Choice], 'Proc2:Proc, 'Proc3:Proc, 'stop.Proc, 'Proc1:Proc]], 'pre['par['stop.Proc, 'Proc2:Proc, 'Proc2:Proc]], 'Choice2:Choice, 'tau.Choice]], 'choice['plus['Choice1:Choice, 'Choice1:Choice]], 'Proc3:Proc, 'Proc3:Proc]
def p35 : Problem Sys2 (Choice × Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1, v_Proc2, v_Proc3) : Choice × Choice × Proc × Proc × Proc) => (⟨v_Proc2, v_Proc1⟩, ⟨(par v_Proc1 (par (choice (plus v_Choice1 (plus tau (plus tau v_Choice1)))) (par (choice v_Choice1) (par (choice (plus (pre stop) (plus v_Choice1 (plus tau (pre (par (choice v_Choice2) (par v_Proc3 (par v_Proc2 stop)))))))) (par v_Proc3 v_Proc2))))), (par (choice (plus v_Choice2 (plus v_Choice2 (plus tau (plus v_Choice1 tau))))) (par (choice (plus (pre (par v_Proc1 (par v_Proc2 (par v_Proc3 (par stop (par stop v_Proc1)))))) (plus (pre (par stop (par stop v_Proc2))) (plus (pre (par v_Proc1 (par (choice v_Choice1) (par v_Proc2 (par v_Proc3 (par stop v_Proc1)))))) (plus (pre (par stop (par v_Proc2 v_Proc2))) (plus v_Choice2 tau)))))) (par (choice (plus v_Choice1 v_Choice1)) (par v_Proc3 v_Proc3))))⟩)
def u35 : UnifierSet.{0, 0} (Choice × Choice × Proc × Proc × Proc) := []
theorem c35 : Unification.complete p35 u35 := by certify_comp
theorem s35 : Unification.sound p35 u35 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'union['Bag3:Bag, 'Bag1:Bag, 'Bag3:Bag, 'c['z.Num, 'z.Num]] =? 'union['Bag2:Bag, 'w['z.Num], 'w['z.Num], 'Bag1:Bag] ;; 'union['w['z.Num], 'w['s['s['z.Num]]], 'Bag3:Bag, 'Bag1:Bag] =? 'union['c['s['s['z.Num]], 's['s['z.Num]]], 'Bag3:Bag] ;; 'union['Bag2:Bag, 'Bag3:Bag, 'Bag2:Bag, 'c['z.Num, 's['z.Num]]] =? 'union['Bag3:Bag, 'Bag3:Bag, 'Bag1:Bag]
def p36 : Problem Sys3 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union v_Bag3 (union v_Bag1 (union v_Bag3 (c 0 0)))), (union (w 0) (union (w ((0 + 1) + 1)) (union v_Bag3 v_Bag1))), (union v_Bag2 (union v_Bag3 (union v_Bag2 (c 0 (0 + 1)))))⟩, ⟨(union v_Bag2 (union (w 0) (union (w 0) v_Bag1))), (union (c ((0 + 1) + 1) ((0 + 1) + 1)) v_Bag3), (union v_Bag3 (union v_Bag3 v_Bag1))⟩)
def u36 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c36 : Unification.complete p36 u36 := by certify_comp
theorem s36 : Unification.sound p36 u36 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['w['z.Num], 'Bag3:Bag, 'Bag2:Bag, 'w['z.Num]] =? 'union['w['s['Num1:Num]], 'w['s['Num1:Num]], 'w['Num1:Num], 'Bag2:Bag, 'Bag2:Bag, 'c['Num1:Num, 'Num1:Num]] ;; 'union['Bag3:Bag, 'c['z.Num, 's['Num1:Num]], 'w['z.Num]] =? 'Bag2:Bag ;; 'Bag1:Bag =? 'union['Bag3:Bag, 'Bag2:Bag, 'w['z.Num], 'Bag2:Bag, 'Bag2:Bag] ;; 'union['c['z.Num, 's['Num1:Num]], 'Bag3:Bag, 'w['z.Num]] =? 'union['w['z.Num], 'c['s['Num1:Num], 's['Num1:Num]], 'w['z.Num], 'Bag1:Bag, 'w['z.Num]]
def p37 : Problem Sys4 (Bag × Bag × Bag × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Num1) : Bag × Bag × Bag × Nat) => (⟨(union (w 0) (union v_Bag3 (union v_Bag2 (w 0)))), (union v_Bag3 (union (c 0 (v_Num1 + 1)) (w 0))), v_Bag1, (union (c 0 (v_Num1 + 1)) (union v_Bag3 (w 0)))⟩, ⟨(union (w (v_Num1 + 1)) (union (w (v_Num1 + 1)) (union (w v_Num1) (union v_Bag2 (union v_Bag2 (c v_Num1 v_Num1)))))), v_Bag2, (union v_Bag3 (union v_Bag2 (union (w 0) (union v_Bag2 v_Bag2)))), (union (w 0) (union (c (v_Num1 + 1) (v_Num1 + 1)) (union (w 0) (union v_Bag1 (w 0)))))⟩)
def u37 : UnifierSet.{0, 0} (Bag × Bag × Bag × Nat) := []
theorem c37 : Unification.complete p37 u37 := by certify_comp
theorem s37 : Unification.sound p37 u37 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'a.Bag =? 'union['a.Bag, 'Bag1:Bag, 'a.Bag, 'Bag1:Bag] ;; 'union['box['Box1:Box], 'a.Bag, 'Bag1:Bag] =? 'Bag1:Bag ;; 'union['a.Bag, 'a.Bag, 'a.Bag, 'a.Bag, 'Bag1:Bag] =? 'union['box['k['Bag1:Bag]], 'box['k['Bag1:Bag]], 'Bag1:Bag, 'box['Box1:Box], 'Bag1:Bag] ;; 'union['Bag1:Bag, 'a.Bag, 'Bag1:Bag] =? 'union['a.Bag, 'Bag1:Bag]
def p38 : Problem Sys4 (Bag × Box) := .bind fun ((v_Bag1, v_Box1) : Bag × Box) => (⟨a, (union (box v_Box1) (union a v_Bag1)), (union a (union a (union a (union a v_Bag1)))), (union v_Bag1 (union a v_Bag1))⟩, ⟨(union a (union v_Bag1 (union a v_Bag1))), v_Bag1, (union (box (k v_Bag1)) (union (box (k v_Bag1)) (union v_Bag1 (union (box v_Box1) v_Bag1)))), (union a v_Bag1)⟩)
def u38 : UnifierSet.{0, 0} (Bag × Box) := []
theorem c38 : Unification.complete p38 u38 := by certify_comp
theorem s38 : Unification.sound p38 u38 := by certify_sound
end FuzzBOXED

namespace FuzzCHAM
open Sol
-- 'Sol2:Sol =? 'union['tok.Sol, 'Sol2:Sol, 'cell['Sol2:Sol]] ;; 'union['Sol1:Sol, 'Sol2:Sol, 'tok.Sol, 'tok.Sol, 'Sol1:Sol, 'Sol2:Sol] =? 'union['Sol2:Sol, 'Sol1:Sol, 'cell['Sol2:Sol], 'Sol2:Sol, 'tok.Sol, 'cell['Sol2:Sol]] ;; 'union['tok.Sol, 'Sol2:Sol, 'Sol1:Sol, 'cell['union['Sol1:Sol, 'Sol2:Sol, 'cell['Sol1:Sol]]]] =? 'union['tok.Sol, 'Sol1:Sol, 'Sol2:Sol, 'tok.Sol, 'Sol2:Sol] ;; 'union['tok.Sol, 'tok.Sol] =? 'union['tok.Sol, 'Sol1:Sol, 'tok.Sol, 'tok.Sol, 'Sol2:Sol, 'Sol2:Sol]
def p39 : Problem Sys4 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨v_Sol2, (union v_Sol1 (union v_Sol2 (union tok (union tok (union v_Sol1 v_Sol2))))), (union tok (union v_Sol2 (union v_Sol1 (cell (union v_Sol1 (union v_Sol2 (cell v_Sol1))))))), (union tok tok)⟩, ⟨(union tok (union v_Sol2 (cell v_Sol2))), (union v_Sol2 (union v_Sol1 (union (cell v_Sol2) (union v_Sol2 (union tok (cell v_Sol2)))))), (union tok (union v_Sol1 (union v_Sol2 (union tok v_Sol2)))), (union tok (union v_Sol1 (union tok (union tok (union v_Sol2 v_Sol2)))))⟩)
def u39 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c39 : Unification.complete p39 u39 := by certify_comp
theorem s39 : Unification.sound p39 u39 := by certify_sound
end FuzzCHAM

