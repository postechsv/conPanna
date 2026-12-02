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

namespace FuzzNUMS
open Bag
-- 'Bag2:Bag =? 'Bag2:Bag ;; 'union['Bag2:Bag, 'c['z.Num, 'z.Num], 'Bag1:Bag] =? 'union['w['z.Num], 'c['z.Num, 's['z.Num]]]
def p0 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨v_Bag2, (union v_Bag2 (union (c 0 0) v_Bag1))⟩, ⟨v_Bag2, (union (w 0) (c 0 (0 + 1)))⟩)
def u0 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c0 : Unification.complete p0 u0 := by certify_comp
theorem s0 : Unification.sound p0 u0 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['Bag2:Bag, 'Bag1:Bag, 'a.Bag, 'Bag1:Bag] =? 'union['a.Bag, 'Bag2:Bag, 'Bag1:Bag, 'Bag2:Bag] ;; 'union['Bag1:Bag, 'c.Bag, 'b.Bag] =? 'b.Bag
def p1 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union v_Bag2 (union v_Bag1 (union a v_Bag1))), (union v_Bag1 (union c b))⟩, ⟨(union a (union v_Bag2 (union v_Bag1 v_Bag2))), b⟩)
def u1 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c1 : Unification.complete p1 u1 := by certify_comp
theorem s1 : Unification.sound p1 u1 := by certify_sound
end FuzzFLAT

namespace FuzzFLAT
open Bag
-- 'Bag1:Bag =? 'union['c.Bag, 'a.Bag] ;; 'union['b.Bag, 'c.Bag, 'a.Bag, 'Bag2:Bag] =? 'union['Bag1:Bag, 'Bag2:Bag, 'b.Bag, 'a.Bag] ;; 'Bag2:Bag =? 'union['b.Bag, 'Bag1:Bag, 'a.Bag, 'Bag2:Bag]
def p2 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨v_Bag1, (union b (union c (union a v_Bag2))), v_Bag2⟩, ⟨(union c a), (union v_Bag1 (union v_Bag2 (union b a))), (union b (union v_Bag1 (union a v_Bag2)))⟩)
def u2 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c2 : Unification.complete p2 u2 := by certify_comp
theorem s2 : Unification.sound p2 u2 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['c['z.Num, 's['z.Num]], 'w['z.Num], 'c['s['z.Num], 's['z.Num]]] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag]
def p3 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union (c 0 (0 + 1)) (union (w 0) (c (0 + 1) (0 + 1)))), (union v_Bag1 (union v_Bag1 (union v_Bag1 v_Bag1))))
def u3 : UnifierSet.{0, 0} (Bag) := []
theorem c3 : Unification.complete p3 u3 := by certify_comp
theorem s3 : Unification.sound p3 u3 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['w['s['z.Num]], 'c['s['z.Num], 'z.Num], 'c['s['z.Num], 'z.Num], 'w['z.Num]] =? 'union['w['z.Num], 'w['z.Num], 'w['z.Num]]
def p4 : Problem Bag (Unit) := .bind fun (_ : Unit) => ((union (w (0 + 1)) (union (c (0 + 1) 0) (union (c (0 + 1) 0) (w 0)))), (union (w 0) (union (w 0) (w 0))))
def u4 : UnifierSet.{0, 0} (Unit) := []
theorem c4 : Unification.complete p4 u4 := by certify_comp
theorem s4 : Unification.sound p4 u4 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'union['c['z.Num, 's['Num1:Num]], 'Bag1:Bag] ;; 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'union['Bag1:Bag, 'w['s['z.Num]]]
def p5 : Problem Sys2 (Bag × Nat) := .bind fun ((v_Bag1, v_Num1) : Bag × Nat) => (⟨v_Bag1, (union v_Bag1 (union v_Bag1 v_Bag1))⟩, ⟨(union (c 0 (v_Num1 + 1)) v_Bag1), (union v_Bag1 (w (0 + 1)))⟩)
def u5 : UnifierSet.{0, 0} (Bag × Nat) := []
theorem c5 : Unification.complete p5 u5 := by certify_comp
theorem s5 : Unification.sound p5 u5 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['c['Num3:Num, 'Num3:Num], 'Bag1:Bag, 'w['Num2:Num]] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag] ;; 'Bag1:Bag =? 'Bag1:Bag
def p6 : Problem Sys2 (Bag × Nat × Nat) := .bind fun ((v_Bag1, v_Num2, v_Num3) : Bag × Nat × Nat) => (⟨(union (c v_Num3 v_Num3) (union v_Bag1 (w v_Num2))), v_Bag1⟩, ⟨(union v_Bag1 (union v_Bag1 v_Bag1)), v_Bag1⟩)
def u6 : UnifierSet.{0, 0} (Bag × Nat × Nat) := []
theorem c6 : Unification.complete p6 u6 := by certify_comp
theorem s6 : Unification.sound p6 u6 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'Bag1:Bag =? 'union['box['k['Bag1:Bag]], 'box['k['Bag1:Bag]], 'Bag1:Bag, 'a.Bag] ;; 'Bag1:Bag =? 'union['box['k['Bag1:Bag]], 'a.Bag, 'Bag1:Bag, 'a.Bag] ;; 'Bag1:Bag =? 'Bag1:Bag
def p7 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨v_Bag1, v_Bag1, v_Bag1⟩, ⟨(union (box (k v_Bag1)) (union (box (k v_Bag1)) (union v_Bag1 a))), (union (box (k v_Bag1)) (union a (union v_Bag1 a))), v_Bag1⟩)
def u7 : UnifierSet.{0, 0} (Bag) := []
theorem c7 : Unification.complete p7 u7 := by certify_comp
theorem s7 : Unification.sound p7 u7 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'c['z.Num, 's['z.Num]], 'Bag1:Bag, 'w['s['z.Num]]] =? 'union['w['s['z.Num]], 'Bag1:Bag, 'Bag1:Bag, 'c['z.Num, 's['z.Num]]] ;; 'union['Bag1:Bag, 'w['s['z.Num]], 'c['z.Num, 'z.Num], 'w['z.Num]] =? 'union['c['z.Num, 'z.Num], 'Bag1:Bag, 'w['z.Num]]
def p8 : Problem Sys2 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 (union (c 0 (0 + 1)) (union v_Bag1 (w (0 + 1))))), (union v_Bag1 (union (w (0 + 1)) (union (c 0 0) (w 0))))⟩, ⟨(union (w (0 + 1)) (union v_Bag1 (union v_Bag1 (c 0 (0 + 1))))), (union (c 0 0) (union v_Bag1 (w 0)))⟩)
def u8 : UnifierSet.{0, 0} (Bag) := []
theorem c8 : Unification.complete p8 u8 := by certify_comp
theorem s8 : Unification.sound p8 u8 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'c.Bag, 'a.Bag, 'b.Bag] =? 'Bag1:Bag ;; 'Bag3:Bag =? 'union['Bag1:Bag, 'Bag2:Bag, 'Bag2:Bag, 'Bag2:Bag]
def p9 : Problem Sys2 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union a (union c (union a b))), v_Bag3⟩, ⟨v_Bag1, (union v_Bag1 (union v_Bag2 (union v_Bag2 v_Bag2)))⟩)
def u9 : UnifierSet.{0, 0} (Bag × Bag × Bag) := [.bind fun (v_y0 : Bag) => ((union a (union a (union b c))), v_y0, (union a (union a (union b (union c (union v_y0 (union v_y0 v_y0)))))))]
theorem c9 : Unification.complete p9 u9 := by certify_comp
theorem s9 : Unification.sound p9 u9 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['c['z.Num, 'z.Num], 'w['z.Num]] =? 'union['c['z.Num, 'z.Num], 'c['s['z.Num], 's['z.Num]], 'w['z.Num], 'c['z.Num, 'z.Num]]
def p10 : Problem Bag (Unit) := .bind fun (_ : Unit) => ((union (c 0 0) (w 0)), (union (c 0 0) (union (c (0 + 1) (0 + 1)) (union (w 0) (c 0 0)))))
def u10 : UnifierSet.{0, 0} (Unit) := []
theorem c10 : Unification.complete p10 u10 := by certify_comp
theorem s10 : Unification.sound p10 u10 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'Bag2:Bag, 'Bag2:Bag, 'c['s['z.Num], 'Num2:Num]] =? 'union['w['s['Num2:Num]], 'c['s['Num1:Num], 's['Num2:Num]], 'w['z.Num]] ;; 'union['w['Num1:Num], 'c['s['Num2:Num], 's['z.Num]], 'w['Num2:Num], 'Bag2:Bag] =? 'union['w['s['z.Num]], 'Bag1:Bag, 'Bag1:Bag]
def p11 : Problem Sys2 (Bag × Bag × Nat × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Num1, v_Num2) : Bag × Bag × Nat × Nat) => (⟨(union v_Bag1 (union v_Bag2 (union v_Bag2 (c (0 + 1) v_Num2)))), (union (w v_Num1) (union (c (v_Num2 + 1) (0 + 1)) (union (w v_Num2) v_Bag2)))⟩, ⟨(union (w (v_Num2 + 1)) (union (c (v_Num1 + 1) (v_Num2 + 1)) (w 0))), (union (w (0 + 1)) (union v_Bag1 v_Bag1))⟩)
def u11 : UnifierSet.{0, 0} (Bag × Bag × Nat × Nat) := []
theorem c11 : Unification.complete p11 u11 := by certify_comp
theorem s11 : Unification.sound p11 u11 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'Sol1:Sol =? 'union['tok.Sol, 'tok.Sol, 'cell['union['cell['Sol1:Sol], 'Sol1:Sol, 'cell['tok.Sol]]], 'tok.Sol] ;; 'union['tok.Sol, 'cell['union['cell['tok.Sol], 'cell['Sol2:Sol], 'cell['Sol2:Sol]]]] =? 'union['cell['tok.Sol], 'Sol2:Sol, 'tok.Sol, 'Sol1:Sol]
def p12 : Problem Sys2 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨v_Sol1, (union tok (cell (union (cell tok) (union (cell v_Sol2) (cell v_Sol2)))))⟩, ⟨(union tok (union tok (union (cell (union (cell v_Sol1) (union v_Sol1 (cell tok)))) tok))), (union (cell tok) (union v_Sol2 (union tok v_Sol1)))⟩)
def u12 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c12 : Unification.complete p12 u12 := by certify_comp
theorem s12 : Unification.sound p12 u12 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'Bag1:Bag, 'c['z.Num, 's['z.Num]]] =? 'union['w['z.Num], 'Bag1:Bag, 'c['s['z.Num], 'z.Num], 'c['z.Num, 'z.Num]]
def p13 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union v_Bag1 (union v_Bag1 (c 0 (0 + 1)))), (union (w 0) (union v_Bag1 (union (c (0 + 1) 0) (c 0 0)))))
def u13 : UnifierSet.{0, 0} (Bag) := []
theorem c13 : Unification.complete p13 u13 := by certify_comp
theorem s13 : Unification.sound p13 u13 := by certify_sound
end FuzzNUMS

namespace FuzzTWO
open Proc Choice
-- 'par['choice['Choice1:Choice], 'stop.Proc, 'choice['plus['Choice1:Choice, 'tau.Choice, 'Choice1:Choice, 'Choice1:Choice]]] =? 'par['choice['plus['pre['Proc3:Proc], 'Choice1:Choice, 'Choice1:Choice, 'Choice1:Choice]], 'stop.Proc, 'stop.Proc] ;; 'par['choice['Choice1:Choice], 'stop.Proc, 'choice['plus['pre['stop.Proc], 'tau.Choice, 'pre['Proc3:Proc]]]] =? 'par['choice['Choice1:Choice], 'Proc1:Proc, 'Proc2:Proc] ;; 'par['Proc2:Proc, 'choice['plus['tau.Choice, 'pre['Proc3:Proc], 'pre['Proc3:Proc], 'tau.Choice]]] =? 'Proc3:Proc
def p14 : Problem Sys3 (Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Proc1, v_Proc2, v_Proc3) : Choice × Proc × Proc × Proc) => (⟨(par (choice v_Choice1) (par stop (choice (plus v_Choice1 (plus tau (plus v_Choice1 v_Choice1)))))), (par (choice v_Choice1) (par stop (choice (plus (pre stop) (plus tau (pre v_Proc3)))))), (par v_Proc2 (choice (plus tau (plus (pre v_Proc3) (plus (pre v_Proc3) tau)))))⟩, ⟨(par (choice (plus (pre v_Proc3) (plus v_Choice1 (plus v_Choice1 v_Choice1)))) (par stop stop)), (par (choice v_Choice1) (par v_Proc1 v_Proc2)), v_Proc3⟩)
def u14 : UnifierSet.{0, 0} (Choice × Proc × Proc × Proc) := []
theorem c14 : Unification.complete p14 u14 := by certify_comp
theorem s14 : Unification.sound p14 u14 := by certify_sound
end FuzzTWO

namespace FuzzCHAM
open Sol
-- 'union['cell['union['tok.Sol, 'Sol1:Sol]], 'Sol1:Sol, 'cell['union['cell['Sol1:Sol], 'cell['Sol1:Sol]]], 'Sol1:Sol] =? 'union['Sol1:Sol, 'cell['tok.Sol], 'Sol1:Sol] ;; 'union['cell['union['tok.Sol, 'Sol1:Sol, 'cell['Sol1:Sol]]], 'Sol1:Sol, 'tok.Sol] =? 'tok.Sol ;; 'union['cell['union['tok.Sol, 'Sol1:Sol, 'Sol1:Sol, 'cell['tok.Sol]]], 'tok.Sol] =? 'union['Sol1:Sol, 'Sol1:Sol, 'Sol1:Sol, 'Sol1:Sol]
def p15 : Problem Sys3 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨(union (cell (union tok v_Sol1)) (union v_Sol1 (union (cell (union (cell v_Sol1) (cell v_Sol1))) v_Sol1))), (union (cell (union tok (union v_Sol1 (cell v_Sol1)))) (union v_Sol1 tok)), (union (cell (union tok (union v_Sol1 (union v_Sol1 (cell tok))))) tok)⟩, ⟨(union v_Sol1 (union (cell tok) v_Sol1)), tok, (union v_Sol1 (union v_Sol1 (union v_Sol1 v_Sol1)))⟩)
def u15 : UnifierSet.{0, 0} (Sol) := []
theorem c15 : Unification.complete p15 u15 := by certify_comp
theorem s15 : Unification.sound p15 u15 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'par['Proc1:Proc, 'choice['plus['pre['Proc1:Proc], 'Choice1:Choice, 'tau.Choice]], 'Proc1:Proc, 'Proc1:Proc] =? 'Proc1:Proc
def p16 : Problem Proc (Choice × Proc) := .bind fun ((v_Choice1, v_Proc1) : Choice × Proc) => ((par v_Proc1 (par (choice (plus (pre v_Proc1) (plus v_Choice1 tau))) (par v_Proc1 v_Proc1))), v_Proc1)
def u16 : UnifierSet.{0, 0} (Choice × Proc) := []
theorem c16 : Unification.complete p16 u16 := by certify_comp
theorem s16 : Unification.sound p16 u16 := by certify_sound
end FuzzTWO

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'Proc1:Proc
def p17 : Problem Proc (Proc) := .bind fun (v_Proc1 : Proc) => (v_Proc1, v_Proc1)
def u17 : UnifierSet.{0, 0} (Proc) := [.bind fun (v_y0 : Proc) => v_y0]
theorem c17 : Unification.complete p17 u17 := by certify_comp
theorem s17 : Unification.sound p17 u17 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'w['Num1:Num], 'w['s['z.Num]], 'Bag1:Bag] =? 'union['w['z.Num], 'Bag1:Bag, 'Bag1:Bag, 'c['Num1:Num, 'z.Num]] ;; 'union['c['Num1:Num, 'z.Num], 'w['z.Num], 'w['z.Num], 'Bag1:Bag] =? 'Bag1:Bag
def p18 : Problem Sys2 (Bag × Nat) := .bind fun ((v_Bag1, v_Num1) : Bag × Nat) => (⟨(union v_Bag1 (union (w v_Num1) (union (w (0 + 1)) v_Bag1))), (union (c v_Num1 0) (union (w 0) (union (w 0) v_Bag1)))⟩, ⟨(union (w 0) (union v_Bag1 (union v_Bag1 (c v_Num1 0)))), v_Bag1⟩)
def u18 : UnifierSet.{0, 0} (Bag × Nat) := []
theorem c18 : Unification.complete p18 u18 := by certify_comp
theorem s18 : Unification.sound p18 u18 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'Bag1:Bag =? 'union['box['k['Bag1:Bag]], 'Bag2:Bag, 'a.Bag, 'a.Bag] ;; 'Bag2:Bag =? 'a.Bag ;; 'a.Bag =? 'union['Bag3:Bag, 'Bag2:Bag, 'Bag2:Bag, 'Bag2:Bag]
def p19 : Problem Sys3 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨v_Bag1, v_Bag2, a⟩, ⟨(union (box (k v_Bag1)) (union v_Bag2 (union a a))), a, (union v_Bag3 (union v_Bag2 (union v_Bag2 v_Bag2)))⟩)
def u19 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c19 : Unification.complete p19 u19 := by certify_comp
theorem s19 : Unification.sound p19 u19 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'union['Bag2:Bag, 'w['Num1:Num], 'Bag1:Bag] =? 'union['Bag3:Bag, 'Bag3:Bag] ;; 'Bag1:Bag =? 'union['Bag3:Bag, 'Bag2:Bag]
def p20 : Problem Sys2 (Bag × Bag × Bag × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Num1) : Bag × Bag × Bag × Nat) => (⟨(union v_Bag2 (union (w v_Num1) v_Bag1)), v_Bag1⟩, ⟨(union v_Bag3 v_Bag3), (union v_Bag3 v_Bag2)⟩)
def u20 : UnifierSet.{0, 0} (Bag × Bag × Bag × Nat) := [.bind fun ((v_y0, v_y1) : Bag × Nat) => ((union (w v_y1) (union v_y0 (union v_y0 v_y0))), v_y0, (union (w v_y1) (union v_y0 v_y0)), v_y1)]
theorem c20 : Unification.complete p20 u20 := by certify_comp
theorem s20 : Unification.sound p20 u20 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['c.Bag, 'Bag2:Bag, 'Bag2:Bag, 'Bag2:Bag] =? 'union['Bag1:Bag, 'Bag2:Bag, 'b.Bag] ;; 'union['b.Bag, 'b.Bag] =? 'c.Bag
def p21 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union c (union v_Bag2 (union v_Bag2 v_Bag2))), (union b b)⟩, ⟨(union v_Bag1 (union v_Bag2 b)), c⟩)
def u21 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c21 : Unification.complete p21 u21 := by certify_comp
theorem s21 : Unification.sound p21 u21 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'Bag3:Bag ;; 'Bag2:Bag =? 'union['Bag2:Bag, 'w['Num2:Num], 'w['Num2:Num]]
def p22 : Problem Sys2 (Bag × Bag × Bag × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Num2) : Bag × Bag × Bag × Nat) => (⟨v_Bag1, v_Bag2⟩, ⟨v_Bag3, (union v_Bag2 (union (w v_Num2) (w v_Num2)))⟩)
def u22 : UnifierSet.{0, 0} (Bag × Bag × Bag × Nat) := []
theorem c22 : Unification.complete p22 u22 := by certify_comp
theorem s22 : Unification.sound p22 u22 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'union['cell['union['cell['Sol1:Sol], 'tok.Sol, 'Sol1:Sol]], 'cell['tok.Sol], 'cell['union['Sol1:Sol, 'Sol1:Sol, 'tok.Sol, 'cell['Sol1:Sol]]]] =? 'union['Sol1:Sol, 'tok.Sol, 'Sol1:Sol, 'Sol1:Sol] ;; 'tok.Sol =? 'union['cell['tok.Sol], 'Sol1:Sol, 'Sol1:Sol, 'cell['union['tok.Sol, 'Sol1:Sol, 'cell['Sol1:Sol], 'tok.Sol]]]
def p23 : Problem Sys2 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨(union (cell (union (cell v_Sol1) (union tok v_Sol1))) (union (cell tok) (cell (union v_Sol1 (union v_Sol1 (union tok (cell v_Sol1))))))), tok⟩, ⟨(union v_Sol1 (union tok (union v_Sol1 v_Sol1))), (union (cell tok) (union v_Sol1 (union v_Sol1 (cell (union tok (union v_Sol1 (union (cell v_Sol1) tok)))))))⟩)
def u23 : UnifierSet.{0, 0} (Sol) := []
theorem c23 : Unification.complete p23 u23 := by certify_comp
theorem s23 : Unification.sound p23 u23 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'union['box['k['Bag1:Bag]], 'Bag3:Bag, 'box['k['a.Bag]], 'Bag1:Bag] =? 'union['Bag1:Bag, 'box['k['Bag3:Bag]], 'Bag3:Bag] ;; 'union['a.Bag, 'a.Bag] =? 'union['a.Bag, 'Bag1:Bag]
def p24 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag3) : Bag × Bag) => (⟨(union (box (k v_Bag1)) (union v_Bag3 (union (box (k a)) v_Bag1))), (union a a)⟩, ⟨(union v_Bag1 (union (box (k v_Bag3)) v_Bag3)), (union a v_Bag1)⟩)
def u24 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c24 : Unification.complete p24 u24 := by certify_comp
theorem s24 : Unification.sound p24 u24 := by certify_sound
end FuzzBOXED

namespace FuzzBOXED
open Bag Box
-- 'a.Bag =? 'Bag3:Bag
def p25 : Problem Bag (Bag) := .bind fun (v_Bag3 : Bag) => (a, v_Bag3)
def u25 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => a]
theorem c25 : Unification.complete p25 u25 := by certify_comp
theorem s25 : Unification.sound p25 u25 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'union['Bag2:Bag, 'c.Bag, 'b.Bag, 'Bag1:Bag] ;; 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'Bag2:Bag ;; 'union['b.Bag, 'b.Bag] =? 'union['Bag1:Bag, 'Bag1:Bag, 'a.Bag]
def p26 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union a (union v_Bag1 v_Bag1)), (union v_Bag1 (union v_Bag1 v_Bag1)), (union b b)⟩, ⟨(union v_Bag2 (union c (union b v_Bag1))), v_Bag2, (union v_Bag1 (union v_Bag1 a))⟩)
def u26 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c26 : Unification.complete p26 u26 := by certify_comp
theorem s26 : Unification.sound p26 u26 := by certify_sound
end FuzzFLAT

namespace FuzzFLAT
open Bag
-- 'union['Bag1:Bag, 'Bag1:Bag, 'a.Bag] =? 'union['c.Bag, 'c.Bag, 'c.Bag]
def p27 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union v_Bag1 (union v_Bag1 a)), (union c (union c c)))
def u27 : UnifierSet.{0, 0} (Bag) := []
theorem c27 : Unification.complete p27 u27 := by certify_comp
theorem s27 : Unification.sound p27 u27 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'Bag2:Bag =? 'union['w['s['z.Num]], 'Bag2:Bag] ;; 'Bag2:Bag =? 'Bag1:Bag
def p28 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨v_Bag2, v_Bag2⟩, ⟨(union (w (0 + 1)) v_Bag2), v_Bag1⟩)
def u28 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c28 : Unification.complete p28 u28 := by certify_comp
theorem s28 : Unification.sound p28 u28 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['Bag2:Bag, 'b.Bag] =? 'union['Bag1:Bag, 'c.Bag, 'c.Bag, 'a.Bag] ;; 'union['c.Bag, 'Bag2:Bag] =? 'union['Bag1:Bag, 'Bag1:Bag, 'b.Bag, 'c.Bag] ;; 'union['c.Bag, 'Bag1:Bag, 'a.Bag] =? 'union['a.Bag, 'c.Bag, 'b.Bag]
def p29 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union v_Bag2 b), (union c v_Bag2), (union c (union v_Bag1 a))⟩, ⟨(union v_Bag1 (union c (union c a))), (union v_Bag1 (union v_Bag1 (union b c))), (union a (union c b))⟩)
def u29 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c29 : Unification.complete p29 u29 := by certify_comp
theorem s29 : Unification.sound p29 u29 := by certify_sound
end FuzzFLAT

namespace FuzzBOXED
open Bag Box
-- 'Bag1:Bag =? 'union['Bag1:Bag, 'a.Bag, 'box['k['Bag1:Bag]]]
def p30 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => (v_Bag1, (union v_Bag1 (union a (box (k v_Bag1)))))
def u30 : UnifierSet.{0, 0} (Bag) := []
theorem c30 : Unification.complete p30 u30 := by certify_comp
theorem s30 : Unification.sound p30 u30 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'b.Bag =? 'union['b.Bag, 'c.Bag] ;; 'union['Bag2:Bag, 'c.Bag, 'Bag2:Bag, 'a.Bag] =? 'union['c.Bag, 'Bag1:Bag]
def p31 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨b, (union v_Bag2 (union c (union v_Bag2 a)))⟩, ⟨(union b c), (union c v_Bag1)⟩)
def u31 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c31 : Unification.complete p31 u31 := by certify_comp
theorem s31 : Unification.sound p31 u31 := by certify_sound
end FuzzFLAT

namespace FuzzBOXED
open Bag Box
-- 'union['box['k['a.Bag]], 'Bag2:Bag, 'a.Bag] =? 'union['Bag2:Bag, 'Bag1:Bag, 'a.Bag, 'box['k['Bag2:Bag]]] ;; 'union['Bag2:Bag, 'box['k['a.Bag]], 'box['k['Bag2:Bag]], 'a.Bag] =? 'union['Bag1:Bag, 'a.Bag] ;; 'union['Bag2:Bag, 'Bag1:Bag] =? 'union['Bag2:Bag, 'Bag2:Bag, 'box['k['a.Bag]], 'a.Bag]
def p32 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union (box (k a)) (union v_Bag2 a)), (union v_Bag2 (union (box (k a)) (union (box (k v_Bag2)) a))), (union v_Bag2 v_Bag1)⟩, ⟨(union v_Bag2 (union v_Bag1 (union a (box (k v_Bag2))))), (union v_Bag1 a), (union v_Bag2 (union v_Bag2 (union (box (k a)) a)))⟩)
def u32 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c32 : Unification.complete p32 u32 := by certify_comp
theorem s32 : Unification.sound p32 u32 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'union['Bag1:Bag, 'Bag1:Bag] ;; 'union['Bag1:Bag, 'w['z.Num]] =? 'union['Bag1:Bag, 'c['z.Num, 's['z.Num]]]
def p33 : Problem Sys2 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨v_Bag1, (union v_Bag1 (w 0))⟩, ⟨(union v_Bag1 v_Bag1), (union v_Bag1 (c 0 (0 + 1)))⟩)
def u33 : UnifierSet.{0, 0} (Bag) := []
theorem c33 : Unification.complete p33 u33 := by certify_comp
theorem s33 : Unification.sound p33 u33 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'cell['union['tok.Sol, 'tok.Sol]], 'tok.Sol, 'cell['union['cell['Sol1:Sol], 'tok.Sol, 'cell['Sol3:Sol]]]] =? 'union['Sol1:Sol, 'cell['union['tok.Sol, 'Sol3:Sol, 'tok.Sol]]] ;; 'union['tok.Sol, 'Sol3:Sol] =? 'union['Sol3:Sol, 'tok.Sol] ;; 'Sol1:Sol =? 'union['tok.Sol, 'Sol3:Sol, 'Sol2:Sol]
def p34 : Problem Sys3 (Sol × Sol × Sol) := .bind fun ((v_Sol1, v_Sol2, v_Sol3) : Sol × Sol × Sol) => (⟨(union tok (union (cell (union tok tok)) (union tok (cell (union (cell v_Sol1) (union tok (cell v_Sol3))))))), (union tok v_Sol3), v_Sol1⟩, ⟨(union v_Sol1 (cell (union tok (union v_Sol3 tok)))), (union v_Sol3 tok), (union tok (union v_Sol3 v_Sol2))⟩)
def u34 : UnifierSet.{0, 0} (Sol × Sol × Sol) := []
theorem c34 : Unification.complete p34 u34 := by certify_comp
theorem s34 : Unification.sound p34 u34 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'par['Proc1:Proc, 'Proc1:Proc] ;; 'stop.Proc =? 'par['stop.Proc, 'stop.Proc]
def p35 : Problem Sys2 (Proc) := .bind fun (v_Proc1 : Proc) => (⟨v_Proc1, stop⟩, ⟨(par v_Proc1 v_Proc1), (par stop stop)⟩)
def u35 : UnifierSet.{0, 0} (Proc) := []
theorem c35 : Unification.complete p35 u35 := by certify_comp
theorem s35 : Unification.sound p35 u35 := by certify_sound
end FuzzTWO

namespace FuzzTWO
open Proc Choice
-- 'par['choice['tau.Choice], 'Proc1:Proc] =? 'par['Proc1:Proc, 'stop.Proc, 'Proc1:Proc] ;; 'Proc1:Proc =? 'stop.Proc ;; 'par['Proc1:Proc, 'Proc1:Proc] =? 'par['Proc1:Proc, 'Proc1:Proc, 'choice['plus['tau.Choice, 'pre['Proc1:Proc], 'Choice1:Choice]]]
def p36 : Problem Sys3 (Choice × Proc) := .bind fun ((v_Choice1, v_Proc1) : Choice × Proc) => (⟨(par (choice tau) v_Proc1), v_Proc1, (par v_Proc1 v_Proc1)⟩, ⟨(par v_Proc1 (par stop v_Proc1)), stop, (par v_Proc1 (par v_Proc1 (choice (plus tau (plus (pre v_Proc1) v_Choice1)))))⟩)
def u36 : UnifierSet.{0, 0} (Choice × Proc) := []
theorem c36 : Unification.complete p36 u36 := by certify_comp
theorem s36 : Unification.sound p36 u36 := by certify_sound
end FuzzTWO

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'Sol1:Sol] =? 'union['Sol1:Sol, 'cell['union['tok.Sol, 'tok.Sol, 'tok.Sol, 'Sol1:Sol]]]
def p37 : Problem Sol (Sol) := .bind fun (v_Sol1 : Sol) => ((union tok v_Sol1), (union v_Sol1 (cell (union tok (union tok (union tok v_Sol1))))))
def u37 : UnifierSet.{0, 0} (Sol) := []
theorem c37 : Unification.complete p37 u37 := by certify_comp
theorem s37 : Unification.sound p37 u37 := by certify_sound
end FuzzCHAM

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'c.Bag, 'a.Bag, 'Bag2:Bag] =? 'union['Bag2:Bag, 'c.Bag, 'a.Bag, 'Bag1:Bag]
def p38 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => ((union a (union c (union a v_Bag2))), (union v_Bag2 (union c (union a v_Bag1))))
def u38 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => (a, v_y0)]
theorem c38 : Unification.complete p38 u38 := by certify_comp
theorem s38 : Unification.sound p38 u38 := by certify_sound
end FuzzFLAT

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'c.Bag, 'Bag3:Bag] =? 'a.Bag ;; 'union['c.Bag, 'b.Bag] =? 'union['Bag2:Bag, 'Bag1:Bag, 'Bag2:Bag] ;; 'union['c.Bag, 'Bag1:Bag, 'a.Bag, 'b.Bag] =? 'Bag1:Bag
def p39 : Problem Sys3 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union a (union c v_Bag3)), (union c b), (union c (union v_Bag1 (union a b)))⟩, ⟨a, (union v_Bag2 (union v_Bag1 v_Bag2)), v_Bag1⟩)
def u39 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c39 : Unification.complete p39 u39 := by certify_comp
theorem s39 : Unification.sound p39 u39 := by certify_sound
end FuzzFLAT

namespace FuzzTWO
open Proc Choice
-- 'Proc2:Proc =? 'par['Proc2:Proc, 'stop.Proc, 'Proc1:Proc] ;; 'par['stop.Proc, 'Proc1:Proc, 'stop.Proc] =? 'par['Proc2:Proc, 'stop.Proc, 'stop.Proc, 'stop.Proc]
def p40 : Problem Sys2 (Proc × Proc) := .bind fun ((v_Proc1, v_Proc2) : Proc × Proc) => (⟨v_Proc2, (par stop (par v_Proc1 stop))⟩, ⟨(par v_Proc2 (par stop v_Proc1)), (par v_Proc2 (par stop (par stop stop)))⟩)
def u40 : UnifierSet.{0, 0} (Proc × Proc) := []
theorem c40 : Unification.complete p40 u40 := by certify_comp
theorem s40 : Unification.sound p40 u40 := by certify_sound
end FuzzTWO

namespace FuzzCHAM
open Sol
-- 'Sol1:Sol =? 'tok.Sol ;; 'union['tok.Sol, 'Sol1:Sol, 'tok.Sol, 'Sol1:Sol] =? 'Sol1:Sol ;; 'tok.Sol =? 'union['Sol1:Sol, 'tok.Sol]
def p41 : Problem Sys3 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨v_Sol1, (union tok (union v_Sol1 (union tok v_Sol1))), tok⟩, ⟨tok, v_Sol1, (union v_Sol1 tok)⟩)
def u41 : UnifierSet.{0, 0} (Sol) := []
theorem c41 : Unification.complete p41 u41 := by certify_comp
theorem s41 : Unification.sound p41 u41 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'union['c['Num1:Num, 's['z.Num]], 'Bag2:Bag, 'w['z.Num], 'Bag2:Bag] =? 'union['c['z.Num, 'Num2:Num], 'w['z.Num]]
def p42 : Problem Bag (Bag × Nat × Nat) := .bind fun ((v_Bag2, v_Num1, v_Num2) : Bag × Nat × Nat) => ((union (c v_Num1 (0 + 1)) (union v_Bag2 (union (w 0) v_Bag2))), (union (c 0 v_Num2) (w 0)))
def u42 : UnifierSet.{0, 0} (Bag × Nat × Nat) := [.bind fun (_ : Unit) => (empty, 0, (0 + 1))]
theorem c42 : Unification.complete p42 u42 := by certify_comp
theorem s42 : Unification.sound p42 u42 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'union['Bag2:Bag, 'Bag1:Bag] =? 'Bag1:Bag ;; 'union['a.Bag, 'box['k['Bag1:Bag]], 'a.Bag] =? 'union['a.Bag, 'box['k['Bag1:Bag]], 'Bag2:Bag, 'Bag2:Bag]
def p43 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union v_Bag2 v_Bag1), (union a (union (box (k v_Bag1)) a))⟩, ⟨v_Bag1, (union a (union (box (k v_Bag1)) (union v_Bag2 v_Bag2)))⟩)
def u43 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c43 : Unification.complete p43 u43 := by certify_comp
theorem s43 : Unification.sound p43 u43 := by certify_sound
end FuzzBOXED

namespace FuzzCHAM
open Sol
-- 'Sol1:Sol =? 'Sol1:Sol ;; 'Sol1:Sol =? 'Sol3:Sol ;; 'Sol1:Sol =? 'union['Sol3:Sol, 'tok.Sol]
def p44 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol3) : Sol × Sol) => (⟨v_Sol1, v_Sol1, v_Sol1⟩, ⟨v_Sol1, v_Sol3, (union v_Sol3 tok)⟩)
def u44 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c44 : Unification.complete p44 u44 := by certify_comp
theorem s44 : Unification.sound p44 u44 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'Bag1:Bag =? 'Bag1:Bag ;; 'union['a.Bag, 'box['k['Bag1:Bag]], 'Bag1:Bag, 'box['k['a.Bag]]] =? 'union['box['k['Bag1:Bag]], 'box['Box1:Box], 'box['k['Bag1:Bag]]] ;; 'union['a.Bag, 'Bag1:Bag, 'Bag1:Bag, 'box['Box2:Box]] =? 'Bag1:Bag
def p45 : Problem Sys3 (Bag × Box × Box) := .bind fun ((v_Bag1, v_Box1, v_Box2) : Bag × Box × Box) => (⟨v_Bag1, (union a (union (box (k v_Bag1)) (union v_Bag1 (box (k a))))), (union a (union v_Bag1 (union v_Bag1 (box v_Box2))))⟩, ⟨v_Bag1, (union (box (k v_Bag1)) (union (box v_Box1) (box (k v_Bag1)))), v_Bag1⟩)
def u45 : UnifierSet.{0, 0} (Bag × Box × Box) := []
theorem c45 : Unification.complete p45 u45 := by certify_comp
theorem s45 : Unification.sound p45 u45 := by certify_sound
end FuzzBOXED

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'Sol2:Sol] =? 'union['cell['union['cell['Sol1:Sol], 'cell['tok.Sol], 'Sol1:Sol]], 'tok.Sol, 'Sol2:Sol, 'cell['union['Sol2:Sol, 'Sol2:Sol]]] ;; 'union['tok.Sol, 'cell['tok.Sol], 'tok.Sol] =? 'union['cell['union['tok.Sol, 'tok.Sol]], 'Sol2:Sol] ;; 'union['Sol1:Sol, 'cell['Sol1:Sol], 'Sol2:Sol] =? 'union['cell['union['Sol2:Sol, 'cell['Sol2:Sol]]], 'tok.Sol]
def p46 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union tok v_Sol2), (union tok (union (cell tok) tok)), (union v_Sol1 (union (cell v_Sol1) v_Sol2))⟩, ⟨(union (cell (union (cell v_Sol1) (union (cell tok) v_Sol1))) (union tok (union v_Sol2 (cell (union v_Sol2 v_Sol2))))), (union (cell (union tok tok)) v_Sol2), (union (cell (union v_Sol2 (cell v_Sol2))) tok)⟩)
def u46 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c46 : Unification.complete p46 u46 := by certify_comp
theorem s46 : Unification.sound p46 u46 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'union['a.Bag, 'a.Bag, 'a.Bag, 'Bag3:Bag] =? 'union['Bag3:Bag, 'Bag2:Bag, 'a.Bag, 'a.Bag] ;; 'a.Bag =? 'union['Bag1:Bag, 'a.Bag, 'a.Bag]
def p47 : Problem Sys2 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union a (union a (union a v_Bag3))), a⟩, ⟨(union v_Bag3 (union v_Bag2 (union a a))), (union v_Bag1 (union a a))⟩)
def u47 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c47 : Unification.complete p47 u47 := by certify_comp
theorem s47 : Unification.sound p47 u47 := by certify_sound
end FuzzBOXED

namespace FuzzTWO
open Proc Choice
-- 'stop.Proc =? 'stop.Proc
def p48 : Problem Proc (Unit) := .bind fun (_ : Unit) => (stop, stop)
def u48 : UnifierSet.{0, 0} (Unit) := [.bind fun (_ : Unit) => ()]
theorem c48 : Unification.complete p48 u48 := by certify_comp
theorem s48 : Unification.sound p48 u48 := by certify_sound
end FuzzTWO

namespace FuzzTWO
open Proc Choice
-- 'par['Proc1:Proc, 'stop.Proc, 'Proc1:Proc, 'choice['plus['pre['Proc1:Proc], 'pre['Proc1:Proc], 'pre['stop.Proc]]]] =? 'par['stop.Proc, 'choice['plus['Choice2:Choice, 'Choice2:Choice]]] ;; 'par['Proc1:Proc, 'stop.Proc] =? 'par['Proc1:Proc, 'stop.Proc, 'Proc1:Proc, 'Proc1:Proc] ;; 'par['choice['plus['pre['Proc1:Proc], 'Choice1:Choice, 'tau.Choice]], 'Proc1:Proc, 'choice['plus['pre['stop.Proc], 'pre['Proc1:Proc]]]] =? 'par['Proc1:Proc, 'Proc1:Proc, 'choice['plus['Choice2:Choice, 'tau.Choice, 'pre['Proc1:Proc], 'pre['Proc1:Proc]]]]
def p49 : Problem Sys3 (Choice × Choice × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1) : Choice × Choice × Proc) => (⟨(par v_Proc1 (par stop (par v_Proc1 (choice (plus (pre v_Proc1) (plus (pre v_Proc1) (pre stop))))))), (par v_Proc1 stop), (par (choice (plus (pre v_Proc1) (plus v_Choice1 tau))) (par v_Proc1 (choice (plus (pre stop) (pre v_Proc1)))))⟩, ⟨(par stop (choice (plus v_Choice2 v_Choice2))), (par v_Proc1 (par stop (par v_Proc1 v_Proc1))), (par v_Proc1 (par v_Proc1 (choice (plus v_Choice2 (plus tau (plus (pre v_Proc1) (pre v_Proc1)))))))⟩)
def u49 : UnifierSet.{0, 0} (Choice × Choice × Proc) := []
theorem c49 : Unification.complete p49 u49 := by certify_comp
theorem s49 : Unification.sound p49 u49 := by certify_sound
end FuzzTWO

namespace FuzzBOXED
open Bag Box
-- 'union['box['k['a.Bag]], 'box['k['Bag1:Bag]]] =? 'Bag1:Bag ;; 'union['a.Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'Bag1:Bag ;; 'union['box['k['Bag1:Bag]], 'Bag1:Bag] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'a.Bag]
def p50 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union (box (k a)) (box (k v_Bag1))), (union a (union v_Bag1 v_Bag1)), (union (box (k v_Bag1)) v_Bag1)⟩, ⟨v_Bag1, v_Bag1, (union v_Bag1 (union v_Bag1 (union v_Bag1 a)))⟩)
def u50 : UnifierSet.{0, 0} (Bag) := []
theorem c50 : Unification.complete p50 u50 := by certify_comp
theorem s50 : Unification.sound p50 u50 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'union['Bag1:Bag, 'a.Bag, 'b.Bag, 'b.Bag] =? 'Bag1:Bag ;; 'a.Bag =? 'union['Bag1:Bag, 'b.Bag, 'Bag1:Bag, 'c.Bag] ;; 'Bag1:Bag =? 'union['c.Bag, 'Bag1:Bag, 'Bag1:Bag, 'c.Bag]
def p51 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 (union a (union b b))), a, v_Bag1⟩, ⟨v_Bag1, (union v_Bag1 (union b (union v_Bag1 c))), (union c (union v_Bag1 (union v_Bag1 c)))⟩)
def u51 : UnifierSet.{0, 0} (Bag) := []
theorem c51 : Unification.complete p51 u51 := by certify_comp
theorem s51 : Unification.sound p51 u51 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'tok.Sol, 'Sol2:Sol] =? 'tok.Sol
def p52 : Problem Sol (Sol) := .bind fun (v_Sol2 : Sol) => ((union tok (union tok v_Sol2)), tok)
def u52 : UnifierSet.{0, 0} (Sol) := []
theorem c52 : Unification.complete p52 u52 := by certify_comp
theorem s52 : Unification.sound p52 u52 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'union['w['s['Num1:Num]], 'w['z.Num], 'Bag3:Bag] ;; 'union['Bag1:Bag, 'Bag1:Bag] =? 'union['c['z.Num, 's['Num1:Num]], 'w['Num1:Num], 'c['Num1:Num, 'z.Num]]
def p53 : Problem Sys2 (Bag × Bag × Nat) := .bind fun ((v_Bag1, v_Bag3, v_Num1) : Bag × Bag × Nat) => (⟨v_Bag1, (union v_Bag1 v_Bag1)⟩, ⟨(union (w (v_Num1 + 1)) (union (w 0) v_Bag3)), (union (c 0 (v_Num1 + 1)) (union (w v_Num1) (c v_Num1 0)))⟩)
def u53 : UnifierSet.{0, 0} (Bag × Bag × Nat) := []
theorem c53 : Unification.complete p53 u53 := by certify_comp
theorem s53 : Unification.sound p53 u53 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'Sol2:Sol, 'cell['union['cell['Sol2:Sol], 'tok.Sol, 'Sol2:Sol, 'cell['Sol2:Sol]]]] =? 'union['Sol1:Sol, 'Sol2:Sol, 'tok.Sol, 'Sol2:Sol] ;; 'union['Sol1:Sol, 'tok.Sol, 'Sol2:Sol] =? 'union['Sol1:Sol, 'Sol2:Sol, 'cell['union['Sol1:Sol, 'Sol1:Sol, 'Sol1:Sol, 'Sol1:Sol]]] ;; 'union['Sol2:Sol, 'Sol1:Sol, 'cell['tok.Sol], 'tok.Sol] =? 'Sol1:Sol
def p54 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union tok (union v_Sol2 (cell (union (cell v_Sol2) (union tok (union v_Sol2 (cell v_Sol2))))))), (union v_Sol1 (union tok v_Sol2)), (union v_Sol2 (union v_Sol1 (union (cell tok) tok)))⟩, ⟨(union v_Sol1 (union v_Sol2 (union tok v_Sol2))), (union v_Sol1 (union v_Sol2 (cell (union v_Sol1 (union v_Sol1 (union v_Sol1 v_Sol1)))))), v_Sol1⟩)
def u54 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c54 : Unification.complete p54 u54 := by certify_comp
theorem s54 : Unification.sound p54 u54 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'Bag1:Bag ;; 'union['w['z.Num], 'Bag1:Bag, 'Bag1:Bag] =? 'union['c['Num3:Num, 'z.Num], 'c['z.Num, 'z.Num], 'c['s['Num2:Num], 'z.Num]] ;; 'union['w['s['Num1:Num]], 'Bag1:Bag] =? 'union['w['z.Num], 'Bag1:Bag, 'w['s['Num1:Num]]]
def p55 : Problem Sys3 (Bag × Nat × Nat × Nat) := .bind fun ((v_Bag1, v_Num1, v_Num2, v_Num3) : Bag × Nat × Nat × Nat) => (⟨v_Bag1, (union (w 0) (union v_Bag1 v_Bag1)), (union (w (v_Num1 + 1)) v_Bag1)⟩, ⟨v_Bag1, (union (c v_Num3 0) (union (c 0 0) (c (v_Num2 + 1) 0))), (union (w 0) (union v_Bag1 (w (v_Num1 + 1))))⟩)
def u55 : UnifierSet.{0, 0} (Bag × Nat × Nat × Nat) := []
theorem c55 : Unification.complete p55 u55 := by certify_comp
theorem s55 : Unification.sound p55 u55 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['Bag3:Bag, 'c.Bag, 'Bag3:Bag] =? 'union['Bag1:Bag, 'c.Bag] ;; 'Bag3:Bag =? 'Bag3:Bag
def p56 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag3) : Bag × Bag) => (⟨(union v_Bag3 (union c v_Bag3)), v_Bag3⟩, ⟨(union v_Bag1 c), v_Bag3⟩)
def u56 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => ((union v_y0 v_y0), v_y0)]
theorem c56 : Unification.complete p56 u56 := by certify_comp
theorem s56 : Unification.sound p56 u56 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'union['Sol1:Sol, 'cell['union['Sol2:Sol, 'tok.Sol]]] =? 'union['tok.Sol, 'tok.Sol, 'Sol2:Sol] ;; 'union['tok.Sol, 'tok.Sol] =? 'union['Sol3:Sol, 'cell['union['cell['Sol1:Sol], 'cell['Sol3:Sol]]], 'cell['union['tok.Sol, 'tok.Sol, 'tok.Sol, 'tok.Sol]], 'tok.Sol]
def p57 : Problem Sys2 (Sol × Sol × Sol) := .bind fun ((v_Sol1, v_Sol2, v_Sol3) : Sol × Sol × Sol) => (⟨(union v_Sol1 (cell (union v_Sol2 tok))), (union tok tok)⟩, ⟨(union tok (union tok v_Sol2)), (union v_Sol3 (union (cell (union (cell v_Sol1) (cell v_Sol3))) (union (cell (union tok (union tok (union tok tok)))) tok)))⟩)
def u57 : UnifierSet.{0, 0} (Sol × Sol × Sol) := []
theorem c57 : Unification.complete p57 u57 := by certify_comp
theorem s57 : Unification.sound p57 u57 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'union['Bag2:Bag, 'box['k['a.Bag]], 'Bag1:Bag, 'a.Bag] =? 'union['box['k['Bag2:Bag]], 'a.Bag] ;; 'Bag1:Bag =? 'union['Bag2:Bag, 'box['k['Bag1:Bag]], 'Bag1:Bag, 'Bag1:Bag]
def p58 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union v_Bag2 (union (box (k a)) (union v_Bag1 a))), v_Bag1⟩, ⟨(union (box (k v_Bag2)) a), (union v_Bag2 (union (box (k v_Bag1)) (union v_Bag1 v_Bag1)))⟩)
def u58 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c58 : Unification.complete p58 u58 := by certify_comp
theorem s58 : Unification.sound p58 u58 := by certify_sound
end FuzzBOXED

namespace FuzzCHAM
open Sol
-- 'union['cell['union['Sol2:Sol, 'tok.Sol]], 'tok.Sol, 'Sol1:Sol, 'Sol2:Sol] =? 'union['Sol2:Sol, 'Sol2:Sol] ;; 'Sol2:Sol =? 'Sol2:Sol ;; 'tok.Sol =? 'Sol1:Sol
def p59 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union (cell (union v_Sol2 tok)) (union tok (union v_Sol1 v_Sol2))), v_Sol2, tok⟩, ⟨(union v_Sol2 v_Sol2), v_Sol2, v_Sol1⟩)
def u59 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c59 : Unification.complete p59 u59 := by certify_comp
theorem s59 : Unification.sound p59 u59 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'union['c['z.Num, 'z.Num], 'Bag1:Bag, 'w['z.Num], 'c['Num1:Num, 'Num1:Num]] =? 'union['Bag1:Bag, 'Bag1:Bag] ;; 'union['c['z.Num, 's['Num1:Num]], 'w['z.Num], 'c['z.Num, 'z.Num], 'w['s['z.Num]]] =? 'union['Bag1:Bag, 'w['Num1:Num]]
def p60 : Problem Sys2 (Bag × Nat) := .bind fun ((v_Bag1, v_Num1) : Bag × Nat) => (⟨(union (c 0 0) (union v_Bag1 (union (w 0) (c v_Num1 v_Num1)))), (union (c 0 (v_Num1 + 1)) (union (w 0) (union (c 0 0) (w (0 + 1)))))⟩, ⟨(union v_Bag1 v_Bag1), (union v_Bag1 (w v_Num1))⟩)
def u60 : UnifierSet.{0, 0} (Bag × Nat) := []
theorem c60 : Unification.complete p60 u60 := by certify_comp
theorem s60 : Unification.sound p60 u60 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'union['cell['union['tok.Sol, 'cell['tok.Sol], 'tok.Sol]], 'tok.Sol] =? 'union['Sol2:Sol, 'tok.Sol, 'cell['union['Sol1:Sol, 'Sol2:Sol, 'Sol1:Sol]], 'Sol2:Sol] ;; 'Sol1:Sol =? 'union['tok.Sol, 'tok.Sol, 'cell['union['Sol2:Sol, 'tok.Sol]]] ;; 'Sol1:Sol =? 'union['tok.Sol, 'tok.Sol]
def p61 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union (cell (union tok (union (cell tok) tok))) tok), v_Sol1, v_Sol1⟩, ⟨(union v_Sol2 (union tok (union (cell (union v_Sol1 (union v_Sol2 v_Sol1))) v_Sol2))), (union tok (union tok (cell (union v_Sol2 tok)))), (union tok tok)⟩)
def u61 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c61 : Unification.complete p61 u61 := by certify_comp
theorem s61 : Unification.sound p61 u61 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'union['Bag2:Bag, 'w['z.Num], 'c['z.Num, 'z.Num], 'c['Num1:Num, 'z.Num]] =? 'Bag2:Bag ;; 'union['w['z.Num], 'w['Num1:Num], 'Bag2:Bag] =? 'union['Bag2:Bag, 'w['z.Num], 'w['s['Num1:Num]], 'Bag1:Bag] ;; 'union['w['s['Num1:Num]], 'w['z.Num]] =? 'Bag2:Bag
def p62 : Problem Sys3 (Bag × Bag × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Num1) : Bag × Bag × Nat) => (⟨(union v_Bag2 (union (w 0) (union (c 0 0) (c v_Num1 0)))), (union (w 0) (union (w v_Num1) v_Bag2)), (union (w (v_Num1 + 1)) (w 0))⟩, ⟨v_Bag2, (union v_Bag2 (union (w 0) (union (w (v_Num1 + 1)) v_Bag1))), v_Bag2⟩)
def u62 : UnifierSet.{0, 0} (Bag × Bag × Nat) := []
theorem c62 : Unification.complete p62 u62 := by certify_comp
theorem s62 : Unification.sound p62 u62 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['c['s['Num1:Num], 's['Num1:Num]], 'Bag1:Bag] =? 'union['w['s['Num1:Num]], 'Bag1:Bag] ;; 'Bag2:Bag =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag2:Bag, 'Bag2:Bag]
def p63 : Problem Sys2 (Bag × Bag × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Num1) : Bag × Bag × Nat) => (⟨(union (c (v_Num1 + 1) (v_Num1 + 1)) v_Bag1), v_Bag2⟩, ⟨(union (w (v_Num1 + 1)) v_Bag1), (union v_Bag1 (union v_Bag1 (union v_Bag2 v_Bag2)))⟩)
def u63 : UnifierSet.{0, 0} (Bag × Bag × Nat) := []
theorem c63 : Unification.complete p63 u63 := by certify_comp
theorem s63 : Unification.sound p63 u63 := by certify_sound
end FuzzNUMS

namespace FuzzTWO
open Proc Choice
-- 'stop.Proc =? 'par['stop.Proc, 'choice['Choice1:Choice], 'Proc1:Proc] ;; 'Proc1:Proc =? 'par['stop.Proc, 'Proc1:Proc] ;; 'par['Proc1:Proc, 'Proc1:Proc, 'stop.Proc] =? 'par['Proc1:Proc, 'Proc1:Proc, 'choice['plus['Choice1:Choice, 'tau.Choice]], 'stop.Proc]
def p64 : Problem Sys3 (Choice × Proc) := .bind fun ((v_Choice1, v_Proc1) : Choice × Proc) => (⟨stop, v_Proc1, (par v_Proc1 (par v_Proc1 stop))⟩, ⟨(par stop (par (choice v_Choice1) v_Proc1)), (par stop v_Proc1), (par v_Proc1 (par v_Proc1 (par (choice (plus v_Choice1 tau)) stop)))⟩)
def u64 : UnifierSet.{0, 0} (Choice × Proc) := []
theorem c64 : Unification.complete p64 u64 := by certify_comp
theorem s64 : Unification.sound p64 u64 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'union['Bag2:Bag, 'Bag2:Bag, 'c['s['z.Num], 'z.Num]] =? 'union['c['s['z.Num], 's['z.Num]], 'Bag1:Bag]
def p65 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => ((union v_Bag2 (union v_Bag2 (c (0 + 1) 0))), (union (c (0 + 1) (0 + 1)) v_Bag1))
def u65 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => ((union (c (0 + 1) (0 + 1)) (union (c (0 + 1) 0) (union v_y0 v_y0))), (union (c (0 + 1) (0 + 1)) v_y0))]
theorem c65 : Unification.complete p65 u65 := by certify_comp
theorem s65 : Unification.sound p65 u65 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'Sol1:Sol =? 'union['tok.Sol, 'Sol1:Sol] ;; 'Sol1:Sol =? 'union['cell['union['cell['tok.Sol], 'Sol2:Sol]], 'cell['union['Sol1:Sol, 'cell['Sol2:Sol]]], 'cell['union['Sol2:Sol, 'Sol2:Sol, 'Sol2:Sol, 'cell['tok.Sol]]], 'tok.Sol] ;; 'union['cell['union['cell['Sol1:Sol], 'cell['tok.Sol], 'Sol1:Sol, 'Sol1:Sol]], 'Sol1:Sol, 'Sol1:Sol] =? 'union['Sol1:Sol, 'Sol1:Sol]
def p66 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨v_Sol1, v_Sol1, (union (cell (union (cell v_Sol1) (union (cell tok) (union v_Sol1 v_Sol1)))) (union v_Sol1 v_Sol1))⟩, ⟨(union tok v_Sol1), (union (cell (union (cell tok) v_Sol2)) (union (cell (union v_Sol1 (cell v_Sol2))) (union (cell (union v_Sol2 (union v_Sol2 (union v_Sol2 (cell tok))))) tok))), (union v_Sol1 v_Sol1)⟩)
def u66 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c66 : Unification.complete p66 u66 := by certify_comp
theorem s66 : Unification.sound p66 u66 := by certify_sound
end FuzzCHAM

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'cell['tok.Sol], 'Sol2:Sol] =? 'union['tok.Sol, 'tok.Sol]
def p67 : Problem Sol (Sol) := .bind fun (v_Sol2 : Sol) => ((union tok (union (cell tok) v_Sol2)), (union tok tok))
def u67 : UnifierSet.{0, 0} (Sol) := []
theorem c67 : Unification.complete p67 u67 := by certify_comp
theorem s67 : Unification.sound p67 u67 := by certify_sound
end FuzzCHAM

namespace FuzzFLAT
open Bag
-- 'union['Bag2:Bag, 'Bag2:Bag, 'Bag2:Bag, 'a.Bag] =? 'union['Bag1:Bag, 'Bag1:Bag] ;; 'union['b.Bag, 'b.Bag] =? 'Bag1:Bag ;; 'union['Bag1:Bag, 'Bag2:Bag, 'b.Bag, 'b.Bag] =? 'union['c.Bag, 'Bag2:Bag]
def p68 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union v_Bag2 (union v_Bag2 (union v_Bag2 a))), (union b b), (union v_Bag1 (union v_Bag2 (union b b)))⟩, ⟨(union v_Bag1 v_Bag1), v_Bag1, (union c v_Bag2)⟩)
def u68 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c68 : Unification.complete p68 u68 := by certify_comp
theorem s68 : Unification.sound p68 u68 := by certify_sound
end FuzzFLAT

namespace FuzzTWO
open Proc Choice
-- 'stop.Proc =? 'par['choice['plus['Choice2:Choice, 'tau.Choice, 'tau.Choice]], 'choice['plus['pre['Proc2:Proc], 'tau.Choice, 'tau.Choice]]] ;; 'par['choice['plus['pre['Proc2:Proc], 'tau.Choice, 'Choice3:Choice]], 'Proc2:Proc, 'Proc2:Proc, 'stop.Proc] =? 'par['choice['plus['tau.Choice, 'tau.Choice, 'tau.Choice]], 'stop.Proc] ;; 'par['Proc2:Proc, 'choice['plus['Choice3:Choice, 'Choice3:Choice, 'Choice3:Choice, 'Choice3:Choice]], 'choice['Choice1:Choice]] =? 'Proc1:Proc
def p69 : Problem Sys3 (Choice × Choice × Choice × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Choice3, v_Proc1, v_Proc2) : Choice × Choice × Choice × Proc × Proc) => (⟨stop, (par (choice (plus (pre v_Proc2) (plus tau v_Choice3))) (par v_Proc2 (par v_Proc2 stop))), (par v_Proc2 (par (choice (plus v_Choice3 (plus v_Choice3 (plus v_Choice3 v_Choice3)))) (choice v_Choice1)))⟩, ⟨(par (choice (plus v_Choice2 (plus tau tau))) (choice (plus (pre v_Proc2) (plus tau tau)))), (par (choice (plus tau (plus tau tau))) stop), v_Proc1⟩)
def u69 : UnifierSet.{0, 0} (Choice × Choice × Choice × Proc × Proc) := []
theorem c69 : Unification.complete p69 u69 := by certify_comp
theorem s69 : Unification.sound p69 u69 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'union['c['Num2:Num, 'Num2:Num], 'Bag1:Bag, 'c['z.Num, 'Num3:Num]] =? 'Bag2:Bag ;; 'union['w['z.Num], 'w['s['Num2:Num]], 'Bag1:Bag, 'Bag3:Bag] =? 'union['c['z.Num, 'Num3:Num], 'c['s['Num2:Num], 's['Num2:Num]], 'c['s['Num3:Num], 'z.Num]] ;; 'union['Bag2:Bag, 'Bag3:Bag, 'Bag2:Bag, 'Bag1:Bag] =? 'union['Bag3:Bag, 'w['s['z.Num]], 'w['s['Num1:Num]], 'Bag3:Bag]
def p70 : Problem Sys3 (Bag × Bag × Bag × Nat × Nat × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Num1, v_Num2, v_Num3) : Bag × Bag × Bag × Nat × Nat × Nat) => (⟨(union (c v_Num2 v_Num2) (union v_Bag1 (c 0 v_Num3))), (union (w 0) (union (w (v_Num2 + 1)) (union v_Bag1 v_Bag3))), (union v_Bag2 (union v_Bag3 (union v_Bag2 v_Bag1)))⟩, ⟨v_Bag2, (union (c 0 v_Num3) (union (c (v_Num2 + 1) (v_Num2 + 1)) (c (v_Num3 + 1) 0))), (union v_Bag3 (union (w (0 + 1)) (union (w (v_Num1 + 1)) v_Bag3)))⟩)
def u70 : UnifierSet.{0, 0} (Bag × Bag × Bag × Nat × Nat × Nat) := []
theorem c70 : Unification.complete p70 u70 := by certify_comp
theorem s70 : Unification.sound p70 u70 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'Bag2:Bag =? 'a.Bag ;; 'union['a.Bag, 'box['k['Bag2:Bag]]] =? 'union['Bag2:Bag, 'Bag2:Bag, 'a.Bag]
def p71 : Problem Sys2 (Bag) := .bind fun (v_Bag2 : Bag) => (⟨v_Bag2, (union a (box (k v_Bag2)))⟩, ⟨a, (union v_Bag2 (union v_Bag2 a))⟩)
def u71 : UnifierSet.{0, 0} (Bag) := []
theorem c71 : Unification.complete p71 u71 := by certify_comp
theorem s71 : Unification.sound p71 u71 := by certify_sound
end FuzzBOXED

namespace FuzzCHAM
open Sol
-- 'union['Sol1:Sol, 'cell['union['Sol1:Sol, 'tok.Sol, 'Sol1:Sol, 'tok.Sol]], 'cell['union['tok.Sol, 'cell['Sol1:Sol], 'Sol1:Sol, 'Sol1:Sol]]] =? 'Sol1:Sol ;; 'union['cell['union['Sol1:Sol, 'tok.Sol, 'tok.Sol, 'Sol1:Sol]], 'Sol1:Sol] =? 'union['tok.Sol, 'tok.Sol] ;; 'union['cell['union['cell['tok.Sol], 'tok.Sol, 'cell['Sol1:Sol]]], 'Sol1:Sol] =? 'Sol1:Sol
def p72 : Problem Sys3 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨(union v_Sol1 (union (cell (union v_Sol1 (union tok (union v_Sol1 tok)))) (cell (union tok (union (cell v_Sol1) (union v_Sol1 v_Sol1)))))), (union (cell (union v_Sol1 (union tok (union tok v_Sol1)))) v_Sol1), (union (cell (union (cell tok) (union tok (cell v_Sol1)))) v_Sol1)⟩, ⟨v_Sol1, (union tok tok), v_Sol1⟩)
def u72 : UnifierSet.{0, 0} (Sol) := []
theorem c72 : Unification.complete p72 u72 := by certify_comp
theorem s72 : Unification.sound p72 u72 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'stop.Proc
def p73 : Problem Proc (Proc) := .bind fun (v_Proc1 : Proc) => (v_Proc1, stop)
def u73 : UnifierSet.{0, 0} (Proc) := [.bind fun (_ : Unit) => stop]
theorem c73 : Unification.complete p73 u73 := by certify_comp
theorem s73 : Unification.sound p73 u73 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'union['c['z.Num, 's['Num1:Num]], 'c['z.Num, 's['Num1:Num]], 'Bag2:Bag, 'w['z.Num]] =? 'union['Bag2:Bag, 'c['s['Num1:Num], 'Num1:Num], 'c['s['Num1:Num], 'z.Num]]
def p74 : Problem Bag (Bag × Nat) := .bind fun ((v_Bag2, v_Num1) : Bag × Nat) => ((union (c 0 (v_Num1 + 1)) (union (c 0 (v_Num1 + 1)) (union v_Bag2 (w 0)))), (union v_Bag2 (union (c (v_Num1 + 1) v_Num1) (c (v_Num1 + 1) 0))))
def u74 : UnifierSet.{0, 0} (Bag × Nat) := []
theorem c74 : Unification.complete p74 u74 := by certify_comp
theorem s74 : Unification.sound p74 u74 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'Sol1:Sol =? 'union['tok.Sol, 'Sol1:Sol, 'tok.Sol, 'tok.Sol] ;; 'tok.Sol =? 'tok.Sol
def p75 : Problem Sys2 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨v_Sol1, tok⟩, ⟨(union tok (union v_Sol1 (union tok tok))), tok⟩)
def u75 : UnifierSet.{0, 0} (Sol) := []
theorem c75 : Unification.complete p75 u75 := by certify_comp
theorem s75 : Unification.sound p75 u75 := by certify_sound
end FuzzCHAM

namespace FuzzCHAM
open Sol
-- 'union['Sol1:Sol, 'tok.Sol, 'cell['union['cell['Sol1:Sol], 'Sol1:Sol, 'cell['Sol1:Sol], 'cell['Sol2:Sol]]], 'cell['union['Sol2:Sol, 'Sol1:Sol, 'Sol2:Sol, 'cell['Sol2:Sol]]]] =? 'union['cell['union['Sol2:Sol, 'Sol1:Sol]], 'tok.Sol] ;; 'Sol2:Sol =? 'union['tok.Sol, 'cell['union['tok.Sol, 'tok.Sol, 'tok.Sol, 'tok.Sol]], 'cell['union['tok.Sol, 'cell['tok.Sol]]]]
def p76 : Problem Sys2 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union v_Sol1 (union tok (union (cell (union (cell v_Sol1) (union v_Sol1 (union (cell v_Sol1) (cell v_Sol2))))) (cell (union v_Sol2 (union v_Sol1 (union v_Sol2 (cell v_Sol2)))))))), v_Sol2⟩, ⟨(union (cell (union v_Sol2 v_Sol1)) tok), (union tok (union (cell (union tok (union tok (union tok tok)))) (cell (union tok (cell tok)))))⟩)
def u76 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c76 : Unification.complete p76 u76 := by certify_comp
theorem s76 : Unification.sound p76 u76 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'stop.Proc =? 'par['Proc1:Proc, 'choice['tau.Choice], 'choice['Choice1:Choice]] ;; 'par['Proc1:Proc, 'stop.Proc] =? 'Proc1:Proc ;; 'Proc1:Proc =? 'stop.Proc
def p77 : Problem Sys3 (Choice × Proc) := .bind fun ((v_Choice1, v_Proc1) : Choice × Proc) => (⟨stop, (par v_Proc1 stop), v_Proc1⟩, ⟨(par v_Proc1 (par (choice tau) (choice v_Choice1))), v_Proc1, stop⟩)
def u77 : UnifierSet.{0, 0} (Choice × Proc) := []
theorem c77 : Unification.complete p77 u77 := by certify_comp
theorem s77 : Unification.sound p77 u77 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'union['c['s['z.Num], 's['Num2:Num]], 'Bag1:Bag, 'c['s['Num2:Num], 'z.Num], 'w['z.Num]] =? 'union['w['z.Num], 'w['z.Num]] ;; 'union['c['Num3:Num, 'z.Num], 'Bag1:Bag] =? 'union['Bag1:Bag, 'Bag1:Bag, 'w['s['Num2:Num]], 'w['s['Num3:Num]]]
def p78 : Problem Sys2 (Bag × Nat × Nat) := .bind fun ((v_Bag1, v_Num2, v_Num3) : Bag × Nat × Nat) => (⟨(union (c (0 + 1) (v_Num2 + 1)) (union v_Bag1 (union (c (v_Num2 + 1) 0) (w 0)))), (union (c v_Num3 0) v_Bag1)⟩, ⟨(union (w 0) (w 0)), (union v_Bag1 (union v_Bag1 (union (w (v_Num2 + 1)) (w (v_Num3 + 1)))))⟩)
def u78 : UnifierSet.{0, 0} (Bag × Nat × Nat) := []
theorem c78 : Unification.complete p78 u78 := by certify_comp
theorem s78 : Unification.sound p78 u78 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'union['Bag1:Bag, 'box['k['Bag1:Bag]]] =? 'union['a.Bag, 'Bag1:Bag, 'a.Bag] ;; 'a.Bag =? 'union['a.Bag, 'a.Bag, 'Bag1:Bag] ;; 'union['Bag1:Bag, 'box['k['a.Bag]], 'Bag1:Bag] =? 'union['Bag1:Bag, 'Bag1:Bag]
def p79 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 (box (k v_Bag1))), a, (union v_Bag1 (union (box (k a)) v_Bag1))⟩, ⟨(union a (union v_Bag1 a)), (union a (union a v_Bag1)), (union v_Bag1 v_Bag1)⟩)
def u79 : UnifierSet.{0, 0} (Bag) := []
theorem c79 : Unification.complete p79 u79 := by certify_comp
theorem s79 : Unification.sound p79 u79 := by certify_sound
end FuzzBOXED
