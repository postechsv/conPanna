import conPanna.Certification.Tactic.Certify
set_option linter.style.longLine false
open Unification

namespace FuzzFLAT
namespace Ctor
inductive Bag where
  | empty | a | b | c | union (x y : Bag)
end Ctor
attribute [assoc, comm, id Ctor.Bag.empty] Ctor.Bag.union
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
namespace Ctor
inductive Sol where
  | empty | tok | cell (S : Sol) | union (x y : Sol)
end Ctor
attribute [assoc, comm, id Ctor.Sol.empty] Ctor.Sol.union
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
namespace Ctor
mutual
inductive Bag where
  | empty | a | box (b : Box) | union (x y : Bag)
inductive Box where
  | k (B : Bag)
end
end Ctor
attribute [assoc, comm, id Ctor.Bag.empty] Ctor.Bag.union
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
namespace Ctor
mutual
inductive Proc where
  | nil | stop | choice (C : Choice) | par (P Q : Proc)
inductive Choice where
  | zero | pre (P : Proc) | tau | plus (M N : Choice)
end
end Ctor
attribute [assoc, comm, id Ctor.Proc.nil] Ctor.Proc.par
attribute [assoc, comm, id Ctor.Choice.zero] Ctor.Choice.plus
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
namespace Ctor
inductive Bag where
  | empty | w (n : Nat) | c (n m : Nat) | union (x y : Bag)
end Ctor
attribute [assoc, comm, id Ctor.Bag.empty] Ctor.Bag.union
#quotient_model
structure Sys2 where
  p : Bag
  q : Bag
structure Sys3 where
  p : Bag
  q : Bag
  r : Bag
end FuzzNUMS

namespace FuzzTWO
open Proc Choice
-- 'par['Proc3:Proc, 'stop.Proc, 'Proc2:Proc, 'Proc3:Proc] =? 'par['choice['plus['tau.Choice, 'tau.Choice, 'Choice1:Choice, 'tau.Choice]], 'choice['plus['pre['Proc3:Proc], 'Choice2:Choice]], 'Proc3:Proc, 'stop.Proc] ;; 'par['choice['Choice1:Choice], 'Proc2:Proc, 'Proc1:Proc] =? 'par['Proc1:Proc, 'choice['plus['pre['Proc2:Proc], 'Choice2:Choice, 'tau.Choice, 'Choice1:Choice]]]
def p0 : Problem Sys2 (Choice × Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1, v_Proc2, v_Proc3) : Choice × Choice × Proc × Proc × Proc) => (⟨(par v_Proc3 (par stop (par v_Proc2 v_Proc3))), (par (choice v_Choice1) (par v_Proc2 v_Proc1))⟩, ⟨(par (choice (plus tau (plus tau (plus v_Choice1 tau)))) (par (choice (plus (pre v_Proc3) v_Choice2)) (par v_Proc3 stop))), (par v_Proc1 (choice (plus (pre v_Proc2) (plus v_Choice2 (plus tau v_Choice1)))))⟩)
def u0 : UnifierSet.{0, 0} (Choice × Choice × Proc × Proc × Proc) := []
theorem c0 : Unification.complete p0 u0 := by certify_comp
theorem s0 : Unification.sound p0 u0 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'Bag1:Bag] =? 'union['Bag1:Bag, 'Bag1:Bag] ;; 'union['Bag1:Bag, 'a.Bag] =? 'Bag1:Bag
def p1 : Problem Sys2 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union a v_Bag1), (union v_Bag1 a)⟩, ⟨(union v_Bag1 v_Bag1), v_Bag1⟩)
def u1 : UnifierSet.{0, 0} (Bag) := []
theorem c1 : Unification.complete p1 u1 := by certify_comp
theorem s1 : Unification.sound p1 u1 := by certify_sound
end FuzzFLAT

namespace FuzzFLAT
open Bag
-- 'union['b.Bag, 'b.Bag] =? 'Bag1:Bag
def p2 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union b b), v_Bag1)
def u2 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => (union b b)]
theorem c2 : Unification.complete p2 u2 := by certify_comp
theorem s2 : Unification.sound p2 u2 := by certify_sound
end FuzzFLAT

namespace FuzzFLAT
open Bag
-- 'union['Bag3:Bag, 'c.Bag, 'Bag2:Bag] =? 'Bag1:Bag ;; 'union['a.Bag, 'c.Bag] =? 'b.Bag
def p3 : Problem Sys2 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union v_Bag3 (union c v_Bag2)), (union a c)⟩, ⟨v_Bag1, b⟩)
def u3 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c3 : Unification.complete p3 u3 := by certify_comp
theorem s3 : Unification.sound p3 u3 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'union['Bag1:Bag, 'Bag1:Bag, 'w['Num1:Num]]
def p4 : Problem Bag (Bag × Nat) := .bind fun ((v_Bag1, v_Num1) : Bag × Nat) => (v_Bag1, (union v_Bag1 (union v_Bag1 (w v_Num1))))
def u4 : UnifierSet.{0, 0} (Bag × Nat) := []
theorem c4 : Unification.complete p4 u4 := by certify_comp
theorem s4 : Unification.sound p4 u4 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'union['Bag1:Bag, 'Bag1:Bag] =? 'Bag1:Bag
def p5 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union v_Bag1 v_Bag1), v_Bag1)
def u5 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => empty]
theorem c5 : Unification.complete p5 u5 := by certify_comp
theorem s5 : Unification.sound p5 u5 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'union['c.Bag, 'a.Bag, 'a.Bag] =? 'union['a.Bag, 'Bag1:Bag, 'c.Bag]
def p6 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union c (union a a)), (union a (union v_Bag1 c)))
def u6 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => a]
theorem c6 : Unification.complete p6 u6 := by certify_comp
theorem s6 : Unification.sound p6 u6 := by certify_sound
end FuzzFLAT

namespace FuzzBOXED
open Bag Box
-- 'union['a.Bag, 'box['k['a.Bag]], 'a.Bag] =? 'union['Bag2:Bag, 'Bag1:Bag, 'a.Bag, 'Bag1:Bag]
def p7 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => ((union a (union (box (k a)) a)), (union v_Bag2 (union v_Bag1 (union a v_Bag1))))
def u7 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (_ : Unit) => (empty, (union a (box (k a))))]
theorem c7 : Unification.complete p7 u7 := by certify_comp
theorem s7 : Unification.sound p7 u7 := by certify_sound
end FuzzBOXED

namespace FuzzBOXED
open Bag Box
-- 'union['box['k['Bag1:Bag]], 'Bag1:Bag, 'a.Bag, 'a.Bag] =? 'union['box['k['Bag1:Bag]], 'a.Bag, 'box['k['Bag1:Bag]], 'Bag2:Bag] ;; 'Bag1:Bag =? 'union['Bag2:Bag, 'Bag1:Bag, 'a.Bag]
def p8 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union (box (k v_Bag1)) (union v_Bag1 (union a a))), v_Bag1⟩, ⟨(union (box (k v_Bag1)) (union a (union (box (k v_Bag1)) v_Bag2))), (union v_Bag2 (union v_Bag1 a))⟩)
def u8 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c8 : Unification.complete p8 u8 := by certify_comp
theorem s8 : Unification.sound p8 u8 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'Bag1:Bag =? 'union['b.Bag, 'c.Bag, 'c.Bag]
def p9 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => (v_Bag1, (union b (union c c)))
def u9 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => (union b (union c c))]
theorem c9 : Unification.complete p9 u9 := by certify_comp
theorem s9 : Unification.sound p9 u9 := by certify_sound
end FuzzFLAT

namespace FuzzTWO
open Proc Choice
-- 'Proc2:Proc =? 'par['stop.Proc, 'choice['plus['pre['Proc1:Proc], 'tau.Choice]], 'Proc2:Proc]
def p10 : Problem Proc (Proc × Proc) := .bind fun ((v_Proc1, v_Proc2) : Proc × Proc) => (v_Proc2, (par stop (par (choice (plus (pre v_Proc1) tau)) v_Proc2)))
def u10 : UnifierSet.{0, 0} (Proc × Proc) := []
theorem c10 : Unification.complete p10 u10 := by certify_comp
theorem s10 : Unification.sound p10 u10 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'Bag1:Bag =? 'union['a.Bag, 'Bag2:Bag, 'c.Bag]
def p11 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (v_Bag1, (union a (union v_Bag2 c)))
def u11 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => ((union a (union c v_y0)), v_y0)]
theorem c11 : Unification.complete p11 u11 := by certify_comp
theorem s11 : Unification.sound p11 u11 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['w['s['z.Num]], 'w['z.Num], 'Bag3:Bag, 'c['z.Num, 'z.Num]] =? 'Bag1:Bag
def p12 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag3) : Bag × Bag) => ((union (w (0 + 1)) (union (w 0) (union v_Bag3 (c 0 0)))), v_Bag1)
def u12 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => ((union (c 0 0) (union (w (0 + 1)) (union (w 0) v_y0))), v_y0)]
theorem c12 : Unification.complete p12 u12 := by certify_comp
theorem s12 : Unification.sound p12 u12 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'a.Bag =? 'union['Bag2:Bag, 'box['k['Bag1:Bag]]] ;; 'union['Bag2:Bag, 'a.Bag] =? 'union['box['k['Bag3:Bag]], 'Bag1:Bag, 'Bag3:Bag, 'Bag3:Bag]
def p13 : Problem Sys2 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨a, (union v_Bag2 a)⟩, ⟨(union v_Bag2 (box (k v_Bag1))), (union (box (k v_Bag3)) (union v_Bag1 (union v_Bag3 v_Bag3)))⟩)
def u13 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c13 : Unification.complete p13 u13 := by certify_comp
theorem s13 : Unification.sound p13 u13 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'Bag3:Bag =? 'Bag3:Bag ;; 'union['c['z.Num, 'z.Num], 'w['s['Num3:Num]], 'Bag1:Bag, 'w['s['Num2:Num]]] =? 'Bag1:Bag ;; 'union['w['Num2:Num], 'Bag1:Bag, 'Bag1:Bag] =? 'Bag2:Bag
def p14 : Problem Sys3 (Bag × Bag × Bag × Nat × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Num2, v_Num3) : Bag × Bag × Bag × Nat × Nat) => (⟨v_Bag3, (union (c 0 0) (union (w (v_Num3 + 1)) (union v_Bag1 (w (v_Num2 + 1))))), (union (w v_Num2) (union v_Bag1 v_Bag1))⟩, ⟨v_Bag3, v_Bag1, v_Bag2⟩)
def u14 : UnifierSet.{0, 0} (Bag × Bag × Bag × Nat × Nat) := []
theorem c14 : Unification.complete p14 u14 := by certify_comp
theorem s14 : Unification.sound p14 u14 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'union['Bag1:Bag, 'box['k['a.Bag]], 'a.Bag, 'a.Bag] =? 'a.Bag
def p15 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union v_Bag1 (union (box (k a)) (union a a))), a)
def u15 : UnifierSet.{0, 0} (Bag) := []
theorem c15 : Unification.complete p15 u15 := by certify_comp
theorem s15 : Unification.sound p15 u15 := by certify_sound
end FuzzBOXED

namespace FuzzCHAM
open Sol
-- 'union['Sol1:Sol, 'tok.Sol] =? 'union['cell['union['cell['Sol1:Sol], 'Sol1:Sol, 'Sol2:Sol]], 'cell['Sol2:Sol]] ;; 'union['tok.Sol, 'tok.Sol, 'Sol2:Sol, 'Sol1:Sol] =? 'Sol1:Sol ;; 'union['Sol1:Sol, 'Sol2:Sol, 'Sol1:Sol, 'Sol2:Sol] =? 'union['Sol2:Sol, 'Sol1:Sol, 'tok.Sol]
def p16 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union v_Sol1 tok), (union tok (union tok (union v_Sol2 v_Sol1))), (union v_Sol1 (union v_Sol2 (union v_Sol1 v_Sol2)))⟩, ⟨(union (cell (union (cell v_Sol1) (union v_Sol1 v_Sol2))) (cell v_Sol2)), v_Sol1, (union v_Sol2 (union v_Sol1 tok))⟩)
def u16 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c16 : Unification.complete p16 u16 := by certify_comp
theorem s16 : Unification.sound p16 u16 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'par['stop.Proc, 'stop.Proc] =? 'par['choice['plus['pre['stop.Proc], 'Choice1:Choice]], 'stop.Proc] ;; 'par['Proc2:Proc, 'choice['plus['Choice1:Choice, 'Choice2:Choice]], 'Proc1:Proc] =? 'Proc1:Proc ;; 'stop.Proc =? 'par['Proc1:Proc, 'choice['plus['tau.Choice, 'tau.Choice, 'Choice1:Choice]], 'choice['plus['Choice1:Choice, 'tau.Choice, 'Choice2:Choice, 'Choice2:Choice]], 'choice['plus['tau.Choice, 'tau.Choice, 'tau.Choice, 'Choice1:Choice]]]
def p17 : Problem Sys3 (Choice × Choice × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1, v_Proc2) : Choice × Choice × Proc × Proc) => (⟨(par stop stop), (par v_Proc2 (par (choice (plus v_Choice1 v_Choice2)) v_Proc1)), stop⟩, ⟨(par (choice (plus (pre stop) v_Choice1)) stop), v_Proc1, (par v_Proc1 (par (choice (plus tau (plus tau v_Choice1))) (par (choice (plus v_Choice1 (plus tau (plus v_Choice2 v_Choice2)))) (choice (plus tau (plus tau (plus tau v_Choice1)))))))⟩)
def u17 : UnifierSet.{0, 0} (Choice × Choice × Proc × Proc) := []
theorem c17 : Unification.complete p17 u17 := by certify_comp
theorem s17 : Unification.sound p17 u17 := by certify_sound
end FuzzTWO

namespace FuzzTWO
open Proc Choice
-- 'par['Proc2:Proc, 'Proc2:Proc, 'choice['plus['pre['Proc2:Proc], 'Choice1:Choice, 'tau.Choice]], 'Proc2:Proc] =? 'Proc2:Proc ;; 'stop.Proc =? 'stop.Proc
def p18 : Problem Sys2 (Choice × Proc) := .bind fun ((v_Choice1, v_Proc2) : Choice × Proc) => (⟨(par v_Proc2 (par v_Proc2 (par (choice (plus (pre v_Proc2) (plus v_Choice1 tau))) v_Proc2))), stop⟩, ⟨v_Proc2, stop⟩)
def u18 : UnifierSet.{0, 0} (Choice × Proc) := []
theorem c18 : Unification.complete p18 u18 := by certify_comp
theorem s18 : Unification.sound p18 u18 := by certify_sound
end FuzzTWO

namespace FuzzTWO
open Proc Choice
-- 'par['stop.Proc, 'stop.Proc, 'stop.Proc, 'Proc2:Proc] =? 'par['choice['plus['Choice1:Choice, 'pre['Proc2:Proc]]], 'Proc1:Proc]
def p19 : Problem Proc (Choice × Proc × Proc) := .bind fun ((v_Choice1, v_Proc1, v_Proc2) : Choice × Proc × Proc) => ((par stop (par stop (par stop v_Proc2))), (par (choice (plus v_Choice1 (pre v_Proc2))) v_Proc1))
def u19 : UnifierSet.{0, 0} (Choice × Proc × Proc) := []
theorem c19 : Unification.complete p19 u19 := by certify_comp
theorem s19 : Unification.sound p19 u19 := by certify_sound
end FuzzTWO

namespace FuzzBOXED
open Bag Box
-- 'union['box['Box1:Box], 'a.Bag, 'Bag1:Bag] =? 'union['a.Bag, 'a.Bag, 'Bag2:Bag, 'Bag1:Bag]
def p20 : Problem Bag (Bag × Bag × Box) := .bind fun ((v_Bag1, v_Bag2, v_Box1) : Bag × Bag × Box) => ((union (box v_Box1) (union a v_Bag1)), (union a (union a (union v_Bag2 v_Bag1))))
def u20 : UnifierSet.{0, 0} (Bag × Bag × Box) := []
theorem c20 : Unification.complete p20 u20 := by certify_comp
theorem s20 : Unification.sound p20 u20 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'c.Bag =? 'Bag1:Bag ;; 'union['Bag1:Bag, 'a.Bag, 'a.Bag] =? 'union['c.Bag, 'a.Bag, 'Bag1:Bag] ;; 'union['Bag1:Bag, 'Bag1:Bag] =? 'union['b.Bag, 'a.Bag, 'b.Bag]
def p21 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨c, (union v_Bag1 (union a a)), (union v_Bag1 v_Bag1)⟩, ⟨v_Bag1, (union c (union a v_Bag1)), (union b (union a b))⟩)
def u21 : UnifierSet.{0, 0} (Bag) := []
theorem c21 : Unification.complete p21 u21 := by certify_comp
theorem s21 : Unification.sound p21 u21 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'union['c['s['Num1:Num], 'Num2:Num], 'Bag1:Bag, 'Bag2:Bag, 'c['s['Num1:Num], 'z.Num]] ;; 'Bag1:Bag =? 'union['w['s['z.Num]], 'w['z.Num], 'w['z.Num]]
def p22 : Problem Sys2 (Bag × Bag × Nat × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Num1, v_Num2) : Bag × Bag × Nat × Nat) => (⟨v_Bag1, v_Bag1⟩, ⟨(union (c (v_Num1 + 1) v_Num2) (union v_Bag1 (union v_Bag2 (c (v_Num1 + 1) 0)))), (union (w (0 + 1)) (union (w 0) (w 0)))⟩)
def u22 : UnifierSet.{0, 0} (Bag × Bag × Nat × Nat) := []
theorem c22 : Unification.complete p22 u22 := by certify_comp
theorem s22 : Unification.sound p22 u22 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['Bag2:Bag, 'w['s['z.Num]], 'w['z.Num]] =? 'Bag2:Bag ;; 'Bag2:Bag =? 'union['Bag2:Bag, 'c['z.Num, 'z.Num], 'Bag2:Bag] ;; 'union['c['z.Num, 'z.Num], 'c['z.Num, 'z.Num], 'c['s['z.Num], 's['z.Num]]] =? 'union['w['z.Num], 'w['s['z.Num]]]
def p23 : Problem Sys3 (Bag) := .bind fun (v_Bag2 : Bag) => (⟨(union v_Bag2 (union (w (0 + 1)) (w 0))), v_Bag2, (union (c 0 0) (union (c 0 0) (c (0 + 1) (0 + 1))))⟩, ⟨v_Bag2, (union v_Bag2 (union (c 0 0) v_Bag2)), (union (w 0) (w (0 + 1)))⟩)
def u23 : UnifierSet.{0, 0} (Bag) := []
theorem c23 : Unification.complete p23 u23 := by certify_comp
theorem s23 : Unification.sound p23 u23 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'c['z.Num, 's['z.Num]]] =? 'Bag2:Bag
def p24 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => ((union v_Bag1 (c 0 (0 + 1))), v_Bag2)
def u24 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => (v_y0, (union (c 0 (0 + 1)) v_y0))]
theorem c24 : Unification.complete p24 u24 := by certify_comp
theorem s24 : Unification.sound p24 u24 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['w['z.Num], 'Bag1:Bag, 'c['s['z.Num], 'z.Num]] =? 'union['c['s['Num1:Num], 's['Num1:Num]], 'c['z.Num, 'z.Num], 'Bag1:Bag] ;; 'union['Bag3:Bag, 'w['s['Num2:Num]]] =? 'Bag1:Bag
def p25 : Problem Sys2 (Bag × Bag × Nat × Nat) := .bind fun ((v_Bag1, v_Bag3, v_Num1, v_Num2) : Bag × Bag × Nat × Nat) => (⟨(union (w 0) (union v_Bag1 (c (0 + 1) 0))), (union v_Bag3 (w (v_Num2 + 1)))⟩, ⟨(union (c (v_Num1 + 1) (v_Num1 + 1)) (union (c 0 0) v_Bag1)), v_Bag1⟩)
def u25 : UnifierSet.{0, 0} (Bag × Bag × Nat × Nat) := []
theorem c25 : Unification.complete p25 u25 := by certify_comp
theorem s25 : Unification.sound p25 u25 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'Bag2:Bag =? 'b.Bag
def p26 : Problem Bag (Bag) := .bind fun (v_Bag2 : Bag) => (v_Bag2, b)
def u26 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => b]
theorem c26 : Unification.complete p26 u26 := by certify_comp
theorem s26 : Unification.sound p26 u26 := by certify_sound
end FuzzFLAT

namespace FuzzBOXED
open Bag Box
-- 'union['box['Box3:Box], 'Bag2:Bag, 'a.Bag, 'a.Bag] =? 'union['a.Bag, 'Bag1:Bag, 'a.Bag, 'a.Bag] ;; 'union['Bag2:Bag, 'box['k['Bag1:Bag]]] =? 'Bag1:Bag
def p27 : Problem Sys2 (Bag × Bag × Box) := .bind fun ((v_Bag1, v_Bag2, v_Box3) : Bag × Bag × Box) => (⟨(union (box v_Box3) (union v_Bag2 (union a a))), (union v_Bag2 (box (k v_Bag1)))⟩, ⟨(union a (union v_Bag1 (union a a))), v_Bag1⟩)
def u27 : UnifierSet.{0, 0} (Bag × Bag × Box) := []
theorem c27 : Unification.complete p27 u27 := by certify_comp
theorem s27 : Unification.sound p27 u27 := by certify_sound
end FuzzBOXED

namespace FuzzBOXED
open Bag Box
-- 'union['Bag2:Bag, 'Bag1:Bag, 'a.Bag, 'a.Bag] =? 'Bag2:Bag ;; 'union['Bag1:Bag, 'Bag1:Bag] =? 'union['Bag2:Bag, 'a.Bag] ;; 'union['box['k['Bag2:Bag]], 'box['k['Bag1:Bag]]] =? 'Bag2:Bag
def p28 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union v_Bag2 (union v_Bag1 (union a a))), (union v_Bag1 v_Bag1), (union (box (k v_Bag2)) (box (k v_Bag1)))⟩, ⟨v_Bag2, (union v_Bag2 a), v_Bag2⟩)
def u28 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c28 : Unification.complete p28 u28 := by certify_comp
theorem s28 : Unification.sound p28 u28 := by certify_sound
end FuzzBOXED

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'par['choice['plus['pre['Proc1:Proc], 'tau.Choice, 'tau.Choice]], 'stop.Proc, 'stop.Proc, 'stop.Proc] ;; 'Proc1:Proc =? 'par['Proc1:Proc, 'stop.Proc, 'Proc1:Proc]
def p29 : Problem Sys2 (Proc) := .bind fun (v_Proc1 : Proc) => (⟨v_Proc1, v_Proc1⟩, ⟨(par (choice (plus (pre v_Proc1) (plus tau tau))) (par stop (par stop stop))), (par v_Proc1 (par stop v_Proc1))⟩)
def u29 : UnifierSet.{0, 0} (Proc) := []
theorem c29 : Unification.complete p29 u29 := by certify_comp
theorem s29 : Unification.sound p29 u29 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'union['w['z.Num], 'c['z.Num, 'z.Num]] =? 'union['Bag1:Bag, 'Bag2:Bag, 'w['Num1:Num]] ;; 'Bag2:Bag =? 'Bag2:Bag
def p30 : Problem Sys2 (Bag × Bag × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Num1) : Bag × Bag × Nat) => (⟨(union (w 0) (c 0 0)), v_Bag2⟩, ⟨(union v_Bag1 (union v_Bag2 (w v_Num1))), v_Bag2⟩)
def u30 : UnifierSet.{0, 0} (Bag × Bag × Nat) := [.bind fun (_ : Unit) => (empty, (c 0 0), 0), .bind fun (_ : Unit) => ((c 0 0), empty, 0)]
theorem c30 : Unification.complete p30 u30 := by certify_comp
theorem s30 : Unification.sound p30 u30 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'tok.Sol =? 'union['cell['union['cell['tok.Sol], 'cell['tok.Sol], 'tok.Sol, 'cell['Sol2:Sol]]], 'Sol1:Sol, 'Sol1:Sol] ;; 'Sol2:Sol =? 'union['Sol2:Sol, 'tok.Sol, 'Sol2:Sol, 'Sol2:Sol]
def p31 : Problem Sys2 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨tok, v_Sol2⟩, ⟨(union (cell (union (cell tok) (union (cell tok) (union tok (cell v_Sol2))))) (union v_Sol1 v_Sol1)), (union v_Sol2 (union tok (union v_Sol2 v_Sol2)))⟩)
def u31 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c31 : Unification.complete p31 u31 := by certify_comp
theorem s31 : Unification.sound p31 u31 := by certify_sound
end FuzzCHAM

namespace FuzzFLAT
open Bag
-- 'c.Bag =? 'union['a.Bag, 'c.Bag, 'c.Bag] ;; 'union['Bag1:Bag, 'Bag2:Bag, 'a.Bag, 'Bag1:Bag] =? 'Bag2:Bag ;; 'Bag2:Bag =? 'Bag2:Bag
def p32 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨c, (union v_Bag1 (union v_Bag2 (union a v_Bag1))), v_Bag2⟩, ⟨(union a (union c c)), v_Bag2, v_Bag2⟩)
def u32 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c32 : Unification.complete p32 u32 := by certify_comp
theorem s32 : Unification.sound p32 u32 := by certify_sound
end FuzzFLAT

namespace FuzzTWO
open Proc Choice
-- 'par['Proc2:Proc, 'Proc2:Proc, 'Proc2:Proc, 'Proc2:Proc] =? 'par['Proc3:Proc, 'stop.Proc]
def p33 : Problem Proc (Proc × Proc) := .bind fun ((v_Proc2, v_Proc3) : Proc × Proc) => ((par v_Proc2 (par v_Proc2 (par v_Proc2 v_Proc2))), (par v_Proc3 stop))
def u33 : UnifierSet.{0, 0} (Proc × Proc) := [.bind fun (v_y0 : Proc) => ((par stop v_y0), (par stop (par stop (par stop (par v_y0 (par v_y0 (par v_y0 v_y0)))))))]
theorem c33 : Unification.complete p33 u33 := by certify_comp
theorem s33 : Unification.sound p33 u33 := by certify_sound
end FuzzTWO

namespace FuzzBOXED
open Bag Box
-- 'a.Bag =? 'union['Bag1:Bag, 'box['k['a.Bag]]]
def p34 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => (a, (union v_Bag1 (box (k a))))
def u34 : UnifierSet.{0, 0} (Bag) := []
theorem c34 : Unification.complete p34 u34 := by certify_comp
theorem s34 : Unification.sound p34 u34 := by certify_sound
end FuzzBOXED

namespace FuzzTWO
open Proc Choice
-- 'par['Proc1:Proc, 'Proc2:Proc, 'Proc3:Proc] =? 'Proc1:Proc ;; 'par['choice['plus['tau.Choice, 'tau.Choice, 'pre['Proc3:Proc], 'Choice1:Choice]], 'Proc3:Proc, 'Proc1:Proc] =? 'Proc3:Proc
def p35 : Problem Sys2 (Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Proc1, v_Proc2, v_Proc3) : Choice × Proc × Proc × Proc) => (⟨(par v_Proc1 (par v_Proc2 v_Proc3)), (par (choice (plus tau (plus tau (plus (pre v_Proc3) v_Choice1)))) (par v_Proc3 v_Proc1))⟩, ⟨v_Proc1, v_Proc3⟩)
def u35 : UnifierSet.{0, 0} (Choice × Proc × Proc × Proc) := []
theorem c35 : Unification.complete p35 u35 := by certify_comp
theorem s35 : Unification.sound p35 u35 := by certify_sound
end FuzzTWO

namespace FuzzBOXED
open Bag Box
-- 'a.Bag =? 'Bag1:Bag
def p36 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => (a, v_Bag1)
def u36 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => a]
theorem c36 : Unification.complete p36 u36 := by certify_comp
theorem s36 : Unification.sound p36 u36 := by certify_sound
end FuzzBOXED

namespace FuzzCHAM
open Sol
-- 'union['Sol1:Sol, 'Sol1:Sol, 'cell['union['cell['Sol1:Sol], 'tok.Sol, 'Sol1:Sol]], 'Sol1:Sol] =? 'union['tok.Sol, 'Sol1:Sol, 'cell['Sol1:Sol]]
def p37 : Problem Sol (Sol) := .bind fun (v_Sol1 : Sol) => ((union v_Sol1 (union v_Sol1 (union (cell (union (cell v_Sol1) (union tok v_Sol1))) v_Sol1))), (union tok (union v_Sol1 (cell v_Sol1))))
def u37 : UnifierSet.{0, 0} (Sol) := []
theorem c37 : Unification.complete p37 u37 := by certify_comp
theorem s37 : Unification.sound p37 u37 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'union['Bag2:Bag, 'c['z.Num, 'z.Num], 'w['z.Num], 'Bag1:Bag] =? 'union['c['s['z.Num], 'z.Num], 'Bag1:Bag, 'Bag2:Bag, 'Bag2:Bag]
def p38 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => ((union v_Bag2 (union (c 0 0) (union (w 0) v_Bag1))), (union (c (0 + 1) 0) (union v_Bag1 (union v_Bag2 v_Bag2))))
def u38 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c38 : Unification.complete p38 u38 := by certify_comp
theorem s38 : Unification.sound p38 u38 := by certify_sound
end FuzzNUMS

namespace FuzzTWO
open Proc Choice
-- 'par['Proc1:Proc, 'Proc2:Proc] =? 'par['Proc2:Proc, 'stop.Proc]
def p39 : Problem Proc (Proc × Proc) := .bind fun ((v_Proc1, v_Proc2) : Proc × Proc) => ((par v_Proc1 v_Proc2), (par v_Proc2 stop))
def u39 : UnifierSet.{0, 0} (Proc × Proc) := [.bind fun (v_y0 : Proc) => (stop, v_y0)]
theorem c39 : Unification.complete p39 u39 := by certify_comp
theorem s39 : Unification.sound p39 u39 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'Bag1:Bag =? 'union['c.Bag, 'b.Bag, 'Bag1:Bag, 'Bag1:Bag] ;; 'union['Bag1:Bag, 'Bag2:Bag, 'a.Bag] =? 'union['c.Bag, 'a.Bag, 'b.Bag, 'a.Bag] ;; 'union['Bag2:Bag, 'Bag1:Bag] =? 'union['Bag2:Bag, 'b.Bag, 'Bag1:Bag]
def p40 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨v_Bag1, (union v_Bag1 (union v_Bag2 a)), (union v_Bag2 v_Bag1)⟩, ⟨(union c (union b (union v_Bag1 v_Bag1))), (union c (union a (union b a))), (union v_Bag2 (union b v_Bag1))⟩)
def u40 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c40 : Unification.complete p40 u40 := by certify_comp
theorem s40 : Unification.sound p40 u40 := by certify_sound
end FuzzFLAT

namespace FuzzTWO
open Proc Choice
-- 'par['choice['plus['Choice1:Choice, 'pre['Proc1:Proc], 'Choice2:Choice, 'Choice3:Choice]], 'choice['Choice1:Choice]] =? 'Proc1:Proc ;; 'par['Proc1:Proc, 'Proc1:Proc, 'stop.Proc] =? 'Proc1:Proc
def p41 : Problem Sys2 (Choice × Choice × Choice × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Choice3, v_Proc1) : Choice × Choice × Choice × Proc) => (⟨(par (choice (plus v_Choice1 (plus (pre v_Proc1) (plus v_Choice2 v_Choice3)))) (choice v_Choice1)), (par v_Proc1 (par v_Proc1 stop))⟩, ⟨v_Proc1, v_Proc1⟩)
def u41 : UnifierSet.{0, 0} (Choice × Choice × Choice × Proc) := []
theorem c41 : Unification.complete p41 u41 := by certify_comp
theorem s41 : Unification.sound p41 u41 := by certify_sound
end FuzzTWO

namespace FuzzCHAM
open Sol
-- 'union['cell['union['tok.Sol, 'cell['Sol2:Sol], 'Sol2:Sol]], 'cell['Sol2:Sol], 'tok.Sol, 'Sol1:Sol] =? 'union['cell['union['tok.Sol, 'cell['Sol2:Sol]]], 'Sol2:Sol, 'Sol2:Sol] ;; 'Sol2:Sol =? 'union['Sol2:Sol, 'Sol2:Sol, 'Sol1:Sol]
def p42 : Problem Sys2 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union (cell (union tok (union (cell v_Sol2) v_Sol2))) (union (cell v_Sol2) (union tok v_Sol1))), v_Sol2⟩, ⟨(union (cell (union tok (cell v_Sol2))) (union v_Sol2 v_Sol2)), (union v_Sol2 (union v_Sol2 v_Sol1))⟩)
def u42 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c42 : Unification.complete p42 u42 := by certify_comp
theorem s42 : Unification.sound p42 u42 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'Bag2:Bag =? 'union['box['k['a.Bag]], 'Bag1:Bag, 'box['k['a.Bag]]] ;; 'union['a.Bag, 'Bag2:Bag, 'Bag2:Bag] =? 'union['a.Bag, 'box['k['Bag3:Bag]], 'a.Bag] ;; 'union['box['k['a.Bag]], 'Bag2:Bag, 'Bag1:Bag, 'box['k['Bag1:Bag]]] =? 'Bag1:Bag
def p43 : Problem Sys3 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨v_Bag2, (union a (union v_Bag2 v_Bag2)), (union (box (k a)) (union v_Bag2 (union v_Bag1 (box (k v_Bag1)))))⟩, ⟨(union (box (k a)) (union v_Bag1 (box (k a)))), (union a (union (box (k v_Bag3)) a)), v_Bag1⟩)
def u43 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c43 : Unification.complete p43 u43 := by certify_comp
theorem s43 : Unification.sound p43 u43 := by certify_sound
end FuzzBOXED

namespace FuzzBOXED
open Bag Box
-- 'union['Bag3:Bag, 'a.Bag, 'box['Box1:Box]] =? 'union['Bag2:Bag, 'a.Bag, 'a.Bag, 'Bag3:Bag]
def p44 : Problem Bag (Bag × Bag × Box) := .bind fun ((v_Bag2, v_Bag3, v_Box1) : Bag × Bag × Box) => ((union v_Bag3 (union a (box v_Box1))), (union v_Bag2 (union a (union a v_Bag3))))
def u44 : UnifierSet.{0, 0} (Bag × Bag × Box) := []
theorem c44 : Unification.complete p44 u44 := by certify_comp
theorem s44 : Unification.sound p44 u44 := by certify_sound
end FuzzBOXED

namespace FuzzTWO
open Proc Choice
-- 'par['choice['Choice2:Choice], 'stop.Proc, 'stop.Proc] =? 'par['Proc2:Proc, 'choice['Choice2:Choice], 'stop.Proc, 'Proc2:Proc] ;; 'par['Proc3:Proc, 'choice['plus['Choice1:Choice, 'tau.Choice, 'pre['Proc1:Proc]]], 'choice['plus['Choice2:Choice, 'Choice1:Choice]], 'choice['plus['Choice2:Choice, 'Choice2:Choice]]] =? 'par['stop.Proc, 'Proc1:Proc, 'stop.Proc, 'Proc3:Proc]
def p45 : Problem Sys2 (Choice × Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1, v_Proc2, v_Proc3) : Choice × Choice × Proc × Proc × Proc) => (⟨(par (choice v_Choice2) (par stop stop)), (par v_Proc3 (par (choice (plus v_Choice1 (plus tau (pre v_Proc1)))) (par (choice (plus v_Choice2 v_Choice1)) (choice (plus v_Choice2 v_Choice2)))))⟩, ⟨(par v_Proc2 (par (choice v_Choice2) (par stop v_Proc2))), (par stop (par v_Proc1 (par stop v_Proc3)))⟩)
def u45 : UnifierSet.{0, 0} (Choice × Choice × Proc × Proc × Proc) := []
theorem c45 : Unification.complete p45 u45 := by certify_comp
theorem s45 : Unification.sound p45 u45 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'Bag1:Bag] =? 'Bag1:Bag ;; 'union['Bag1:Bag, 'w['z.Num], 'c['s['Num1:Num], 's['Num1:Num]], 'Bag1:Bag] =? 'Bag1:Bag ;; 'Bag1:Bag =? 'Bag1:Bag
def p46 : Problem Sys3 (Bag × Nat) := .bind fun ((v_Bag1, v_Num1) : Bag × Nat) => (⟨(union v_Bag1 v_Bag1), (union v_Bag1 (union (w 0) (union (c (v_Num1 + 1) (v_Num1 + 1)) v_Bag1))), v_Bag1⟩, ⟨v_Bag1, v_Bag1, v_Bag1⟩)
def u46 : UnifierSet.{0, 0} (Bag × Nat) := []
theorem c46 : Unification.complete p46 u46 := by certify_comp
theorem s46 : Unification.sound p46 u46 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'b.Bag] =? 'union['Bag1:Bag, 'a.Bag, 'c.Bag]
def p47 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union a b), (union v_Bag1 (union a c)))
def u47 : UnifierSet.{0, 0} (Bag) := []
theorem c47 : Unification.complete p47 u47 := by certify_comp
theorem s47 : Unification.sound p47 u47 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['w['Num1:Num], 'w['Num2:Num], 'Bag2:Bag] =? 'Bag2:Bag
def p48 : Problem Bag (Bag × Nat × Nat) := .bind fun ((v_Bag2, v_Num1, v_Num2) : Bag × Nat × Nat) => ((union (w v_Num1) (union (w v_Num2) v_Bag2)), v_Bag2)
def u48 : UnifierSet.{0, 0} (Bag × Nat × Nat) := []
theorem c48 : Unification.complete p48 u48 := by certify_comp
theorem s48 : Unification.sound p48 u48 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['b.Bag, 'c.Bag, 'a.Bag, 'b.Bag] =? 'union['Bag3:Bag, 'Bag3:Bag, 'Bag2:Bag, 'Bag2:Bag] ;; 'union['b.Bag, 'b.Bag, 'Bag2:Bag] =? 'Bag3:Bag
def p49 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag2, v_Bag3) : Bag × Bag) => (⟨(union b (union c (union a b))), (union b (union b v_Bag2))⟩, ⟨(union v_Bag3 (union v_Bag3 (union v_Bag2 v_Bag2))), v_Bag3⟩)
def u49 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c49 : Unification.complete p49 u49 := by certify_comp
theorem s49 : Unification.sound p49 u49 := by certify_sound
end FuzzFLAT

namespace FuzzFLAT
open Bag
-- 'Bag1:Bag =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag2:Bag, 'Bag2:Bag] ;; 'Bag1:Bag =? 'union['a.Bag, 'Bag1:Bag, 'Bag1:Bag]
def p50 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨v_Bag1, v_Bag1⟩, ⟨(union v_Bag1 (union v_Bag1 (union v_Bag2 v_Bag2))), (union a (union v_Bag1 v_Bag1))⟩)
def u50 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c50 : Unification.complete p50 u50 := by certify_comp
theorem s50 : Unification.sound p50 u50 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['c['Num1:Num, 's['Num1:Num]], 'Bag2:Bag, 'w['Num1:Num], 'c['z.Num, 'z.Num]] =? 'union['Bag2:Bag, 'c['z.Num, 'z.Num], 'c['z.Num, 's['Num1:Num]]] ;; 'union['c['Num1:Num, 'z.Num], 'Bag1:Bag, 'w['z.Num]] =? 'union['Bag1:Bag, 'c['s['Num1:Num], 'z.Num], 'w['Num1:Num]]
def p51 : Problem Sys2 (Bag × Bag × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Num1) : Bag × Bag × Nat) => (⟨(union (c v_Num1 (v_Num1 + 1)) (union v_Bag2 (union (w v_Num1) (c 0 0)))), (union (c v_Num1 0) (union v_Bag1 (w 0)))⟩, ⟨(union v_Bag2 (union (c 0 0) (c 0 (v_Num1 + 1)))), (union v_Bag1 (union (c (v_Num1 + 1) 0) (w v_Num1)))⟩)
def u51 : UnifierSet.{0, 0} (Bag × Bag × Nat) := []
theorem c51 : Unification.complete p51 u51 := by certify_comp
theorem s51 : Unification.sound p51 u51 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'tok.Sol, 'tok.Sol, 'Sol1:Sol] =? 'union['tok.Sol, 'Sol1:Sol] ;; 'Sol1:Sol =? 'union['Sol1:Sol, 'cell['union['cell['Sol1:Sol], 'cell['Sol1:Sol], 'tok.Sol, 'tok.Sol]]]
def p52 : Problem Sys2 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨(union tok (union tok (union tok v_Sol1))), v_Sol1⟩, ⟨(union tok v_Sol1), (union v_Sol1 (cell (union (cell v_Sol1) (union (cell v_Sol1) (union tok tok)))))⟩)
def u52 : UnifierSet.{0, 0} (Sol) := []
theorem c52 : Unification.complete p52 u52 := by certify_comp
theorem s52 : Unification.sound p52 u52 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'Bag2:Bag =? 'union['w['s['z.Num]], 'Bag1:Bag]
def p53 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (v_Bag2, (union (w (0 + 1)) v_Bag1))
def u53 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => (v_y0, (union (w (0 + 1)) v_y0))]
theorem c53 : Unification.complete p53 u53 := by certify_comp
theorem s53 : Unification.sound p53 u53 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'Bag1:Bag =? 'union['box['Box2:Box], 'Bag2:Bag, 'a.Bag] ;; 'union['Bag2:Bag, 'Bag2:Bag, 'box['k['Bag2:Bag]]] =? 'union['box['k['Bag1:Bag]], 'Bag2:Bag, 'Bag2:Bag, 'Bag2:Bag]
def p54 : Problem Sys2 (Bag × Bag × Box) := .bind fun ((v_Bag1, v_Bag2, v_Box2) : Bag × Bag × Box) => (⟨v_Bag1, (union v_Bag2 (union v_Bag2 (box (k v_Bag2))))⟩, ⟨(union (box v_Box2) (union v_Bag2 a)), (union (box (k v_Bag1)) (union v_Bag2 (union v_Bag2 v_Bag2)))⟩)
def u54 : UnifierSet.{0, 0} (Bag × Bag × Box) := []
theorem c54 : Unification.complete p54 u54 := by certify_comp
theorem s54 : Unification.sound p54 u54 := by certify_sound
end FuzzBOXED

namespace FuzzBOXED
open Bag Box
-- 'Bag1:Bag =? 'union['a.Bag, 'Bag1:Bag] ;; 'union['a.Bag, 'box['k['Bag1:Bag]]] =? 'union['box['k['Bag1:Bag]], 'a.Bag] ;; 'union['Bag1:Bag, 'a.Bag, 'a.Bag, 'a.Bag] =? 'union['Bag1:Bag, 'box['k['Bag1:Bag]]]
def p55 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨v_Bag1, (union a (box (k v_Bag1))), (union v_Bag1 (union a (union a a)))⟩, ⟨(union a v_Bag1), (union (box (k v_Bag1)) a), (union v_Bag1 (box (k v_Bag1)))⟩)
def u55 : UnifierSet.{0, 0} (Bag) := []
theorem c55 : Unification.complete p55 u55 := by certify_comp
theorem s55 : Unification.sound p55 u55 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'union['Bag2:Bag, 'c.Bag] =? 'union['Bag1:Bag, 'Bag1:Bag] ;; 'Bag2:Bag =? 'a.Bag
def p56 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union v_Bag2 c), v_Bag2⟩, ⟨(union v_Bag1 v_Bag1), a⟩)
def u56 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c56 : Unification.complete p56 u56 := by certify_comp
theorem s56 : Unification.sound p56 u56 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'w['z.Num], 'Bag1:Bag, 'Bag1:Bag] =? 'union['Bag1:Bag, 'c['Num1:Num, 's['Num1:Num]]] ;; 'union['Bag2:Bag, 'c['s['Num1:Num], 'z.Num], 'Bag2:Bag] =? 'Bag1:Bag ;; 'union['c['s['Num1:Num], 'z.Num], 'Bag2:Bag, 'c['z.Num, 'z.Num]] =? 'union['c['s['Num1:Num], 'Num1:Num], 'Bag2:Bag, 'w['z.Num]]
def p57 : Problem Sys3 (Bag × Bag × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Num1) : Bag × Bag × Nat) => (⟨(union v_Bag1 (union (w 0) (union v_Bag1 v_Bag1))), (union v_Bag2 (union (c (v_Num1 + 1) 0) v_Bag2)), (union (c (v_Num1 + 1) 0) (union v_Bag2 (c 0 0)))⟩, ⟨(union v_Bag1 (c v_Num1 (v_Num1 + 1))), v_Bag1, (union (c (v_Num1 + 1) v_Num1) (union v_Bag2 (w 0)))⟩)
def u57 : UnifierSet.{0, 0} (Bag × Bag × Nat) := []
theorem c57 : Unification.complete p57 u57 := by certify_comp
theorem s57 : Unification.sound p57 u57 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'Bag1:Bag =? 'union['box['k['Bag1:Bag]], 'Bag1:Bag, 'box['Box1:Box]] ;; 'union['Bag1:Bag, 'Bag1:Bag, 'box['k['Bag1:Bag]], 'a.Bag] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag]
def p58 : Problem Sys2 (Bag × Box) := .bind fun ((v_Bag1, v_Box1) : Bag × Box) => (⟨v_Bag1, (union v_Bag1 (union v_Bag1 (union (box (k v_Bag1)) a)))⟩, ⟨(union (box (k v_Bag1)) (union v_Bag1 (box v_Box1))), (union v_Bag1 (union v_Bag1 v_Bag1))⟩)
def u58 : UnifierSet.{0, 0} (Bag × Box) := []
theorem c58 : Unification.complete p58 u58 := by certify_comp
theorem s58 : Unification.sound p58 u58 := by certify_sound
end FuzzBOXED

namespace FuzzTWO
open Proc Choice
-- 'par['Proc1:Proc, 'choice['plus['tau.Choice, 'Choice3:Choice, 'tau.Choice, 'tau.Choice]], 'Proc2:Proc] =? 'par['Proc2:Proc, 'stop.Proc] ;; 'par['Proc2:Proc, 'choice['plus['Choice3:Choice, 'pre['Proc2:Proc], 'pre['Proc2:Proc]]], 'choice['plus['Choice3:Choice, 'pre['Proc2:Proc], 'Choice2:Choice, 'Choice2:Choice]]] =? 'par['choice['plus['Choice3:Choice, 'Choice1:Choice, 'pre['Proc1:Proc], 'Choice3:Choice]], 'Proc2:Proc, 'stop.Proc]
def p59 : Problem Sys2 (Choice × Choice × Choice × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Choice3, v_Proc1, v_Proc2) : Choice × Choice × Choice × Proc × Proc) => (⟨(par v_Proc1 (par (choice (plus tau (plus v_Choice3 (plus tau tau)))) v_Proc2)), (par v_Proc2 (par (choice (plus v_Choice3 (plus (pre v_Proc2) (pre v_Proc2)))) (choice (plus v_Choice3 (plus (pre v_Proc2) (plus v_Choice2 v_Choice2))))))⟩, ⟨(par v_Proc2 stop), (par (choice (plus v_Choice3 (plus v_Choice1 (plus (pre v_Proc1) v_Choice3)))) (par v_Proc2 stop))⟩)
def u59 : UnifierSet.{0, 0} (Choice × Choice × Choice × Proc × Proc) := []
theorem c59 : Unification.complete p59 u59 := by certify_comp
theorem s59 : Unification.sound p59 u59 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'union['b.Bag, 'Bag2:Bag, 'a.Bag, 'Bag1:Bag] =? 'Bag3:Bag ;; 'union['Bag1:Bag, 'b.Bag, 'b.Bag] =? 'b.Bag
def p60 : Problem Sys2 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union b (union v_Bag2 (union a v_Bag1))), (union v_Bag1 (union b b))⟩, ⟨v_Bag3, b⟩)
def u60 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c60 : Unification.complete p60 u60 := by certify_comp
theorem s60 : Unification.sound p60 u60 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'Bag3:Bag =? 'union['Bag2:Bag, 'c['s['z.Num], 'z.Num], 'w['z.Num], 'w['z.Num]]
def p61 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag2, v_Bag3) : Bag × Bag) => (v_Bag3, (union v_Bag2 (union (c (0 + 1) 0) (union (w 0) (w 0)))))
def u61 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => (v_y0, (union (c (0 + 1) 0) (union (w 0) (union (w 0) v_y0))))]
theorem c61 : Unification.complete p61 u61 := by certify_comp
theorem s61 : Unification.sound p61 u61 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['Bag2:Bag, 'c['z.Num, 's['z.Num]], 'c['s['z.Num], 'z.Num]] =? 'union['c['z.Num, 'z.Num], 'Bag2:Bag, 'Bag1:Bag, 'Bag3:Bag] ;; 'union['Bag3:Bag, 'Bag3:Bag] =? 'union['c['z.Num, 'z.Num], 'w['z.Num], 'Bag2:Bag, 'Bag3:Bag] ;; 'union['w['z.Num], 'Bag1:Bag, 'w['z.Num], 'w['s['z.Num]]] =? 'Bag1:Bag
def p62 : Problem Sys3 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union v_Bag2 (union (c 0 (0 + 1)) (c (0 + 1) 0))), (union v_Bag3 v_Bag3), (union (w 0) (union v_Bag1 (union (w 0) (w (0 + 1)))))⟩, ⟨(union (c 0 0) (union v_Bag2 (union v_Bag1 v_Bag3))), (union (c 0 0) (union (w 0) (union v_Bag2 v_Bag3))), v_Bag1⟩)
def u62 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c62 : Unification.complete p62 u62 := by certify_comp
theorem s62 : Unification.sound p62 u62 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['Bag1:Bag, 'c.Bag] =? 'union['c.Bag, 'a.Bag, 'Bag1:Bag, 'a.Bag] ;; 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'union['b.Bag, 'a.Bag, 'b.Bag]
def p63 : Problem Sys2 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 c), (union v_Bag1 (union v_Bag1 v_Bag1))⟩, ⟨(union c (union a (union v_Bag1 a))), (union b (union a b))⟩)
def u63 : UnifierSet.{0, 0} (Bag) := []
theorem c63 : Unification.complete p63 u63 := by certify_comp
theorem s63 : Unification.sound p63 u63 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'Sol1:Sol =? 'union['Sol1:Sol, 'cell['union['Sol1:Sol, 'Sol1:Sol]], 'tok.Sol]
def p64 : Problem Sol (Sol) := .bind fun (v_Sol1 : Sol) => (v_Sol1, (union v_Sol1 (union (cell (union v_Sol1 v_Sol1)) tok)))
def u64 : UnifierSet.{0, 0} (Sol) := []
theorem c64 : Unification.complete p64 u64 := by certify_comp
theorem s64 : Unification.sound p64 u64 := by certify_sound
end FuzzCHAM

namespace FuzzFLAT
open Bag
-- 'Bag1:Bag =? 'union['Bag1:Bag, 'Bag1:Bag] ;; 'Bag1:Bag =? 'union['a.Bag, 'Bag1:Bag, 'Bag1:Bag] ;; 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'Bag1:Bag
def p65 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨v_Bag1, v_Bag1, (union v_Bag1 (union v_Bag1 (union v_Bag1 v_Bag1)))⟩, ⟨(union v_Bag1 v_Bag1), (union a (union v_Bag1 v_Bag1)), v_Bag1⟩)
def u65 : UnifierSet.{0, 0} (Bag) := []
theorem c65 : Unification.complete p65 u65 := by certify_comp
theorem s65 : Unification.sound p65 u65 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'Sol2:Sol =? 'union['Sol1:Sol, 'cell['union['Sol2:Sol, 'Sol1:Sol, 'cell['Sol1:Sol], 'Sol1:Sol]]] ;; 'union['cell['union['Sol1:Sol, 'Sol1:Sol, 'Sol2:Sol, 'tok.Sol]], 'Sol2:Sol, 'tok.Sol] =? 'tok.Sol
def p66 : Problem Sys2 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨v_Sol2, (union (cell (union v_Sol1 (union v_Sol1 (union v_Sol2 tok)))) (union v_Sol2 tok))⟩, ⟨(union v_Sol1 (cell (union v_Sol2 (union v_Sol1 (union (cell v_Sol1) v_Sol1))))), tok⟩)
def u66 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c66 : Unification.complete p66 u66 := by certify_comp
theorem s66 : Unification.sound p66 u66 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'union['Bag2:Bag, 'a.Bag] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag3:Bag, 'a.Bag] ;; 'Bag2:Bag =? 'union['a.Bag, 'Bag1:Bag]
def p67 : Problem Sys2 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union v_Bag2 a), v_Bag2⟩, ⟨(union v_Bag1 (union v_Bag1 (union v_Bag3 a))), (union a v_Bag1)⟩)
def u67 : UnifierSet.{0, 0} (Bag × Bag × Bag) := [.bind fun (_ : Unit) => (a, (union a a), empty), .bind fun (_ : Unit) => (empty, a, a)]
theorem c67 : Unification.complete p67 u67 := by certify_comp
theorem s67 : Unification.sound p67 u67 := by certify_sound
end FuzzBOXED

namespace FuzzBOXED
open Bag Box
-- 'union['Bag1:Bag, 'Bag1:Bag, 'box['k['Bag1:Bag]]] =? 'a.Bag ;; 'union['box['k['Bag1:Bag]], 'Bag1:Bag, 'Bag1:Bag, 'a.Bag] =? 'union['Bag1:Bag, 'box['k['Bag1:Bag]], 'Bag1:Bag, 'box['Box1:Box]] ;; 'Bag1:Bag =? 'Bag1:Bag
def p68 : Problem Sys3 (Bag × Box) := .bind fun ((v_Bag1, v_Box1) : Bag × Box) => (⟨(union v_Bag1 (union v_Bag1 (box (k v_Bag1)))), (union (box (k v_Bag1)) (union v_Bag1 (union v_Bag1 a))), v_Bag1⟩, ⟨a, (union v_Bag1 (union (box (k v_Bag1)) (union v_Bag1 (box v_Box1)))), v_Bag1⟩)
def u68 : UnifierSet.{0, 0} (Bag × Box) := []
theorem c68 : Unification.complete p68 u68 := by certify_comp
theorem s68 : Unification.sound p68 u68 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'union['Bag2:Bag, 'a.Bag, 'b.Bag, 'Bag2:Bag] =? 'union['a.Bag, 'c.Bag, 'b.Bag, 'a.Bag]
def p69 : Problem Bag (Bag) := .bind fun (v_Bag2 : Bag) => ((union v_Bag2 (union a (union b v_Bag2))), (union a (union c (union b a))))
def u69 : UnifierSet.{0, 0} (Bag) := []
theorem c69 : Unification.complete p69 u69 := by certify_comp
theorem s69 : Unification.sound p69 u69 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'Sol1:Sol =? 'Sol3:Sol ;; 'tok.Sol =? 'union['Sol3:Sol, 'cell['union['tok.Sol, 'Sol2:Sol, 'cell['Sol3:Sol], 'cell['tok.Sol]]], 'tok.Sol, 'Sol2:Sol] ;; 'union['cell['union['Sol3:Sol, 'Sol1:Sol, 'cell['tok.Sol]]], 'Sol3:Sol] =? 'union['Sol2:Sol, 'Sol2:Sol, 'tok.Sol, 'tok.Sol]
def p70 : Problem Sys3 (Sol × Sol × Sol) := .bind fun ((v_Sol1, v_Sol2, v_Sol3) : Sol × Sol × Sol) => (⟨v_Sol1, tok, (union (cell (union v_Sol3 (union v_Sol1 (cell tok)))) v_Sol3)⟩, ⟨v_Sol3, (union v_Sol3 (union (cell (union tok (union v_Sol2 (union (cell v_Sol3) (cell tok))))) (union tok v_Sol2))), (union v_Sol2 (union v_Sol2 (union tok tok)))⟩)
def u70 : UnifierSet.{0, 0} (Sol × Sol × Sol) := []
theorem c70 : Unification.complete p70 u70 := by certify_comp
theorem s70 : Unification.sound p70 u70 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'a.Bag =? 'union['Bag2:Bag, 'Bag2:Bag]
def p71 : Problem Bag (Bag) := .bind fun (v_Bag2 : Bag) => (a, (union v_Bag2 v_Bag2))
def u71 : UnifierSet.{0, 0} (Bag) := []
theorem c71 : Unification.complete p71 u71 := by certify_comp
theorem s71 : Unification.sound p71 u71 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'Bag1:Bag
def p72 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union v_Bag1 (union v_Bag1 (union v_Bag1 v_Bag1))), v_Bag1)
def u72 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => empty]
theorem c72 : Unification.complete p72 u72 := by certify_comp
theorem s72 : Unification.sound p72 u72 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'union['Sol2:Sol, 'cell['union['cell['Sol2:Sol], 'tok.Sol, 'Sol1:Sol, 'tok.Sol]]] =? 'union['cell['tok.Sol], 'cell['tok.Sol], 'Sol2:Sol]
def p73 : Problem Sol (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => ((union v_Sol2 (cell (union (cell v_Sol2) (union tok (union v_Sol1 tok))))), (union (cell tok) (union (cell tok) v_Sol2)))
def u73 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c73 : Unification.complete p73 u73 := by certify_comp
theorem s73 : Unification.sound p73 u73 := by certify_sound
end FuzzCHAM

namespace FuzzFLAT
open Bag
-- 'Bag3:Bag =? 'union['b.Bag, 'c.Bag]
def p74 : Problem Bag (Bag) := .bind fun (v_Bag3 : Bag) => (v_Bag3, (union b c))
def u74 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => (union b c)]
theorem c74 : Unification.complete p74 u74 := by certify_comp
theorem s74 : Unification.sound p74 u74 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'tok.Sol =? 'tok.Sol ;; 'Sol2:Sol =? 'Sol2:Sol ;; 'union['Sol1:Sol, 'cell['union['tok.Sol, 'Sol1:Sol, 'Sol2:Sol]], 'tok.Sol, 'Sol1:Sol] =? 'union['Sol2:Sol, 'Sol2:Sol, 'Sol1:Sol]
def p75 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨tok, v_Sol2, (union v_Sol1 (union (cell (union tok (union v_Sol1 v_Sol2))) (union tok v_Sol1)))⟩, ⟨tok, v_Sol2, (union v_Sol2 (union v_Sol2 v_Sol1))⟩)
def u75 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c75 : Unification.complete p75 u75 := by certify_comp
theorem s75 : Unification.sound p75 u75 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'par['choice['plus['pre['stop.Proc], 'pre['Proc2:Proc], 'Choice3:Choice, 'Choice3:Choice]], 'choice['plus['Choice2:Choice, 'Choice2:Choice, 'Choice3:Choice]], 'Proc2:Proc] =? 'stop.Proc
def p76 : Problem Proc (Choice × Choice × Proc) := .bind fun ((v_Choice2, v_Choice3, v_Proc2) : Choice × Choice × Proc) => ((par (choice (plus (pre stop) (plus (pre v_Proc2) (plus v_Choice3 v_Choice3)))) (par (choice (plus v_Choice2 (plus v_Choice2 v_Choice3))) v_Proc2)), stop)
def u76 : UnifierSet.{0, 0} (Choice × Choice × Proc) := []
theorem c76 : Unification.complete p76 u76 := by certify_comp
theorem s76 : Unification.sound p76 u76 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'Bag2:Bag =? 'c.Bag ;; 'union['Bag2:Bag, 'Bag2:Bag, 'a.Bag, 'Bag2:Bag] =? 'union['b.Bag, 'b.Bag, 'b.Bag, 'Bag2:Bag] ;; 'union['b.Bag, 'a.Bag, 'b.Bag] =? 'union['c.Bag, 'Bag2:Bag, 'Bag1:Bag, 'Bag2:Bag]
def p77 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨v_Bag2, (union v_Bag2 (union v_Bag2 (union a v_Bag2))), (union b (union a b))⟩, ⟨c, (union b (union b (union b v_Bag2))), (union c (union v_Bag2 (union v_Bag1 v_Bag2)))⟩)
def u77 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c77 : Unification.complete p77 u77 := by certify_comp
theorem s77 : Unification.sound p77 u77 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['Bag3:Bag, 'w['s['Num1:Num]], 'w['Num1:Num]] =? 'union['c['Num1:Num, 's['z.Num]], 'c['s['z.Num], 's['Num2:Num]]]
def p78 : Problem Bag (Bag × Nat × Nat) := .bind fun ((v_Bag3, v_Num1, v_Num2) : Bag × Nat × Nat) => ((union v_Bag3 (union (w (v_Num1 + 1)) (w v_Num1))), (union (c v_Num1 (0 + 1)) (c (0 + 1) (v_Num2 + 1))))
def u78 : UnifierSet.{0, 0} (Bag × Nat × Nat) := []
theorem c78 : Unification.complete p78 u78 := by certify_comp
theorem s78 : Unification.sound p78 u78 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['w['s['z.Num]], 'w['z.Num], 'c['z.Num, 'z.Num], 'w['z.Num]] =? 'union['Bag3:Bag, 'w['z.Num], 'c['s['z.Num], 's['z.Num]], 'w['z.Num]]
def p79 : Problem Bag (Bag) := .bind fun (v_Bag3 : Bag) => ((union (w (0 + 1)) (union (w 0) (union (c 0 0) (w 0)))), (union v_Bag3 (union (w 0) (union (c (0 + 1) (0 + 1)) (w 0)))))
def u79 : UnifierSet.{0, 0} (Bag) := []
theorem c79 : Unification.complete p79 u79 := by certify_comp
theorem s79 : Unification.sound p79 u79 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'cell['Sol2:Sol], 'Sol1:Sol] =? 'Sol3:Sol ;; 'Sol1:Sol =? 'union['tok.Sol, 'Sol3:Sol, 'cell['union['Sol2:Sol, 'Sol2:Sol, 'tok.Sol, 'Sol2:Sol]]] ;; 'union['tok.Sol, 'cell['union['cell['Sol3:Sol], 'tok.Sol, 'Sol3:Sol]]] =? 'Sol3:Sol
def p80 : Problem Sys3 (Sol × Sol × Sol) := .bind fun ((v_Sol1, v_Sol2, v_Sol3) : Sol × Sol × Sol) => (⟨(union tok (union (cell v_Sol2) v_Sol1)), v_Sol1, (union tok (cell (union (cell v_Sol3) (union tok v_Sol3))))⟩, ⟨v_Sol3, (union tok (union v_Sol3 (cell (union v_Sol2 (union v_Sol2 (union tok v_Sol2)))))), v_Sol3⟩)
def u80 : UnifierSet.{0, 0} (Sol × Sol × Sol) := []
theorem c80 : Unification.complete p80 u80 := by certify_comp
theorem s80 : Unification.sound p80 u80 := by certify_sound
end FuzzCHAM

namespace FuzzCHAM
open Sol
-- 'tok.Sol =? 'union['Sol1:Sol, 'tok.Sol, 'tok.Sol]
def p81 : Problem Sol (Sol) := .bind fun (v_Sol1 : Sol) => (tok, (union v_Sol1 (union tok tok)))
def u81 : UnifierSet.{0, 0} (Sol) := []
theorem c81 : Unification.complete p81 u81 := by certify_comp
theorem s81 : Unification.sound p81 u81 := by certify_sound
end FuzzCHAM

namespace FuzzFLAT
open Bag
-- 'union['Bag1:Bag, 'c.Bag] =? 'union['a.Bag, 'a.Bag, 'a.Bag, 'c.Bag] ;; 'union['c.Bag, 'a.Bag, 'Bag1:Bag] =? 'union['b.Bag, 'Bag1:Bag]
def p82 : Problem Sys2 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 c), (union c (union a v_Bag1))⟩, ⟨(union a (union a (union a c))), (union b v_Bag1)⟩)
def u82 : UnifierSet.{0, 0} (Bag) := []
theorem c82 : Unification.complete p82 u82 := by certify_comp
theorem s82 : Unification.sound p82 u82 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'union['Sol1:Sol, 'Sol1:Sol, 'tok.Sol, 'tok.Sol] =? 'union['cell['union['Sol1:Sol, 'tok.Sol, 'cell['Sol2:Sol], 'Sol1:Sol]], 'Sol1:Sol, 'Sol2:Sol]
def p83 : Problem Sol (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => ((union v_Sol1 (union v_Sol1 (union tok tok))), (union (cell (union v_Sol1 (union tok (union (cell v_Sol2) v_Sol1)))) (union v_Sol1 v_Sol2)))
def u83 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c83 : Unification.complete p83 u83 := by certify_comp
theorem s83 : Unification.sound p83 u83 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'Bag1:Bag =? 'a.Bag
def p84 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => (v_Bag1, a)
def u84 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => a]
theorem c84 : Unification.complete p84 u84 := by certify_comp
theorem s84 : Unification.sound p84 u84 := by certify_sound
end FuzzBOXED

namespace FuzzTWO
open Proc Choice
-- 'Proc3:Proc =? 'par['Proc1:Proc, 'Proc3:Proc, 'Proc2:Proc, 'Proc3:Proc] ;; 'par['Proc3:Proc, 'Proc3:Proc, 'stop.Proc, 'Proc2:Proc] =? 'par['stop.Proc, 'Proc2:Proc]
def p85 : Problem Sys2 (Proc × Proc × Proc) := .bind fun ((v_Proc1, v_Proc2, v_Proc3) : Proc × Proc × Proc) => (⟨v_Proc3, (par v_Proc3 (par v_Proc3 (par stop v_Proc2)))⟩, ⟨(par v_Proc1 (par v_Proc3 (par v_Proc2 v_Proc3))), (par stop v_Proc2)⟩)
def u85 : UnifierSet.{0, 0} (Proc × Proc × Proc) := [.bind fun (_ : Unit) => (nil, nil, nil)]
theorem c85 : Unification.complete p85 u85 := by certify_comp
theorem s85 : Unification.sound p85 u85 := by certify_sound
end FuzzTWO

namespace FuzzTWO
open Proc Choice
-- 'par['stop.Proc, 'Proc1:Proc] =? 'Proc1:Proc ;; 'par['choice['tau.Choice], 'stop.Proc] =? 'par['Proc1:Proc, 'choice['Choice1:Choice]] ;; 'stop.Proc =? 'par['stop.Proc, 'Proc1:Proc, 'Proc1:Proc]
def p86 : Problem Sys3 (Choice × Proc) := .bind fun ((v_Choice1, v_Proc1) : Choice × Proc) => (⟨(par stop v_Proc1), (par (choice tau) stop), stop⟩, ⟨v_Proc1, (par v_Proc1 (choice v_Choice1)), (par stop (par v_Proc1 v_Proc1))⟩)
def u86 : UnifierSet.{0, 0} (Choice × Proc) := []
theorem c86 : Unification.complete p86 u86 := by certify_comp
theorem s86 : Unification.sound p86 u86 := by certify_sound
end FuzzTWO

namespace FuzzCHAM
open Sol
-- 'union['cell['union['Sol2:Sol, 'cell['tok.Sol], 'tok.Sol, 'Sol2:Sol]], 'Sol1:Sol, 'tok.Sol, 'cell['union['tok.Sol, 'cell['Sol2:Sol]]]] =? 'union['tok.Sol, 'Sol2:Sol, 'tok.Sol]
def p87 : Problem Sol (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => ((union (cell (union v_Sol2 (union (cell tok) (union tok v_Sol2)))) (union v_Sol1 (union tok (cell (union tok (cell v_Sol2)))))), (union tok (union v_Sol2 tok)))
def u87 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c87 : Unification.complete p87 u87 := by certify_comp
theorem s87 : Unification.sound p87 u87 := by certify_sound
end FuzzCHAM

namespace FuzzFLAT
open Bag
-- 'union['Bag2:Bag, 'Bag2:Bag] =? 'union['Bag2:Bag, 'c.Bag] ;; 'a.Bag =? 'union['Bag1:Bag, 'Bag1:Bag, 'c.Bag, 'Bag1:Bag] ;; 'a.Bag =? 'union['b.Bag, 'b.Bag]
def p88 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union v_Bag2 v_Bag2), a, a⟩, ⟨(union v_Bag2 c), (union v_Bag1 (union v_Bag1 (union c v_Bag1))), (union b b)⟩)
def u88 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c88 : Unification.complete p88 u88 := by certify_comp
theorem s88 : Unification.sound p88 u88 := by certify_sound
end FuzzFLAT

namespace FuzzBOXED
open Bag Box
-- 'union['a.Bag, 'a.Bag, 'Bag1:Bag, 'box['k['Bag1:Bag]]] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag2:Bag, 'box['k['a.Bag]]]
def p89 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => ((union a (union a (union v_Bag1 (box (k v_Bag1))))), (union v_Bag1 (union v_Bag1 (union v_Bag2 (box (k a))))))
def u89 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (_ : Unit) => (a, a)]
theorem c89 : Unification.complete p89 u89 := by certify_comp
theorem s89 : Unification.sound p89 u89 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'Bag1:Bag =? 'Bag1:Bag
def p90 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => (v_Bag1, v_Bag1)
def u90 : UnifierSet.{0, 0} (Bag) := [.bind fun (v_y0 : Bag) => v_y0]
theorem c90 : Unification.complete p90 u90 := by certify_comp
theorem s90 : Unification.sound p90 u90 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['c['z.Num, 's['z.Num]], 'Bag2:Bag, 'c['z.Num, 's['z.Num]]] =? 'union['Bag2:Bag, 'Bag1:Bag, 'Bag2:Bag, 'c['z.Num, 's['z.Num]]] ;; 'union['c['z.Num, 'z.Num], 'w['s['z.Num]], 'w['s['z.Num]], 'Bag1:Bag] =? 'union['c['z.Num, 'z.Num], 'w['z.Num]]
def p91 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union (c 0 (0 + 1)) (union v_Bag2 (c 0 (0 + 1)))), (union (c 0 0) (union (w (0 + 1)) (union (w (0 + 1)) v_Bag1)))⟩, ⟨(union v_Bag2 (union v_Bag1 (union v_Bag2 (c 0 (0 + 1))))), (union (c 0 0) (w 0))⟩)
def u91 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c91 : Unification.complete p91 u91 := by certify_comp
theorem s91 : Unification.sound p91 u91 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'Sol3:Sol =? 'tok.Sol
def p92 : Problem Sol (Sol) := .bind fun (v_Sol3 : Sol) => (v_Sol3, tok)
def u92 : UnifierSet.{0, 0} (Sol) := [.bind fun (_ : Unit) => tok]
theorem c92 : Unification.complete p92 u92 := by certify_comp
theorem s92 : Unification.sound p92 u92 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'union['w['s['z.Num]], 'w['z.Num]] =? 'union['w['s['z.Num]], 'w['z.Num]] ;; 'Bag1:Bag =? 'union['w['s['z.Num]], 'w['z.Num], 'Bag1:Bag, 'c['s['z.Num], 'z.Num]]
def p93 : Problem Sys2 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union (w (0 + 1)) (w 0)), v_Bag1⟩, ⟨(union (w (0 + 1)) (w 0)), (union (w (0 + 1)) (union (w 0) (union v_Bag1 (c (0 + 1) 0))))⟩)
def u93 : UnifierSet.{0, 0} (Bag) := []
theorem c93 : Unification.complete p93 u93 := by certify_comp
theorem s93 : Unification.sound p93 u93 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'union['cell['union['cell['tok.Sol], 'cell['Sol1:Sol], 'tok.Sol, 'cell['Sol1:Sol]]], 'Sol1:Sol, 'tok.Sol, 'cell['union['Sol1:Sol, 'tok.Sol, 'cell['Sol1:Sol], 'Sol1:Sol]]] =? 'union['cell['union['Sol1:Sol, 'tok.Sol, 'Sol1:Sol]], 'Sol1:Sol, 'Sol1:Sol] ;; 'union['Sol1:Sol, 'Sol1:Sol, 'cell['union['tok.Sol, 'Sol1:Sol, 'Sol1:Sol, 'tok.Sol]]] =? 'union['Sol1:Sol, 'cell['union['cell['Sol1:Sol], 'tok.Sol, 'cell['tok.Sol]]]] ;; 'Sol1:Sol =? 'union['Sol1:Sol, 'cell['union['Sol1:Sol, 'tok.Sol, 'cell['Sol1:Sol], 'Sol1:Sol]], 'tok.Sol]
def p94 : Problem Sys3 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨(union (cell (union (cell tok) (union (cell v_Sol1) (union tok (cell v_Sol1))))) (union v_Sol1 (union tok (cell (union v_Sol1 (union tok (union (cell v_Sol1) v_Sol1))))))), (union v_Sol1 (union v_Sol1 (cell (union tok (union v_Sol1 (union v_Sol1 tok)))))), v_Sol1⟩, ⟨(union (cell (union v_Sol1 (union tok v_Sol1))) (union v_Sol1 v_Sol1)), (union v_Sol1 (cell (union (cell v_Sol1) (union tok (cell tok))))), (union v_Sol1 (union (cell (union v_Sol1 (union tok (union (cell v_Sol1) v_Sol1)))) tok))⟩)
def u94 : UnifierSet.{0, 0} (Sol) := []
theorem c94 : Unification.complete p94 u94 := by certify_comp
theorem s94 : Unification.sound p94 u94 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'Proc2:Proc =? 'Proc1:Proc ;; 'par['choice['tau.Choice], 'choice['plus['Choice2:Choice, 'tau.Choice, 'pre['Proc1:Proc]]], 'stop.Proc, 'choice['plus['Choice2:Choice, 'pre['Proc2:Proc], 'Choice2:Choice]]] =? 'par['choice['plus['Choice1:Choice, 'pre['stop.Proc], 'tau.Choice, 'tau.Choice]], 'Proc1:Proc, 'Proc2:Proc, 'stop.Proc] ;; 'par['Proc1:Proc, 'Proc2:Proc, 'Proc1:Proc, 'Proc1:Proc] =? 'Proc2:Proc
def p95 : Problem Sys3 (Choice × Choice × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1, v_Proc2) : Choice × Choice × Proc × Proc) => (⟨v_Proc2, (par (choice tau) (par (choice (plus v_Choice2 (plus tau (pre v_Proc1)))) (par stop (choice (plus v_Choice2 (plus (pre v_Proc2) v_Choice2)))))), (par v_Proc1 (par v_Proc2 (par v_Proc1 v_Proc1)))⟩, ⟨v_Proc1, (par (choice (plus v_Choice1 (plus (pre stop) (plus tau tau)))) (par v_Proc1 (par v_Proc2 stop))), v_Proc2⟩)
def u95 : UnifierSet.{0, 0} (Choice × Choice × Proc × Proc) := []
theorem c95 : Unification.complete p95 u95 := by certify_comp
theorem s95 : Unification.sound p95 u95 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'Bag1:Bag =? 'union['a.Bag, 'c.Bag, 'Bag3:Bag] ;; 'union['b.Bag, 'Bag1:Bag] =? 'Bag2:Bag
def p96 : Problem Sys2 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨v_Bag1, (union b v_Bag1)⟩, ⟨(union a (union c v_Bag3)), v_Bag2⟩)
def u96 : UnifierSet.{0, 0} (Bag × Bag × Bag) := [.bind fun (v_y0 : Bag) => ((union a (union c v_y0)), (union a (union b (union c v_y0))), v_y0)]
theorem c96 : Unification.complete p96 u96 := by certify_comp
theorem s96 : Unification.sound p96 u96 := by certify_sound
end FuzzFLAT

namespace FuzzFLAT
open Bag
-- 'union['c.Bag, 'Bag2:Bag] =? 'Bag2:Bag ;; 'union['b.Bag, 'Bag1:Bag] =? 'union['Bag1:Bag, 'a.Bag, 'Bag2:Bag, 'b.Bag] ;; 'union['Bag1:Bag, 'a.Bag, 'Bag2:Bag, 'a.Bag] =? 'Bag2:Bag
def p97 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union c v_Bag2), (union b v_Bag1), (union v_Bag1 (union a (union v_Bag2 a)))⟩, ⟨v_Bag2, (union v_Bag1 (union a (union v_Bag2 b))), v_Bag2⟩)
def u97 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c97 : Unification.complete p97 u97 := by certify_comp
theorem s97 : Unification.sound p97 u97 := by certify_sound
end FuzzFLAT

namespace FuzzBOXED
open Bag Box
-- 'union['box['Box1:Box], 'Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'union['Bag1:Bag, 'box['k['a.Bag]], 'a.Bag, 'Bag1:Bag] ;; 'union['Bag1:Bag, 'Bag1:Bag, 'box['Box1:Box]] =? 'union['box['k['Bag1:Bag]], 'Bag1:Bag, 'Bag1:Bag]
def p98 : Problem Sys2 (Bag × Box) := .bind fun ((v_Bag1, v_Box1) : Bag × Box) => (⟨(union (box v_Box1) (union v_Bag1 (union v_Bag1 v_Bag1))), (union v_Bag1 (union v_Bag1 (box v_Box1)))⟩, ⟨(union v_Bag1 (union (box (k a)) (union a v_Bag1))), (union (box (k v_Bag1)) (union v_Bag1 v_Bag1))⟩)
def u98 : UnifierSet.{0, 0} (Bag × Box) := [.bind fun (_ : Unit) => (a, (k a))]
theorem c98 : Unification.complete p98 u98 := by certify_comp
theorem s98 : Unification.sound p98 u98 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'Bag3:Bag] =? 'union['Bag2:Bag, 'c.Bag] ;; 'union['Bag1:Bag, 'c.Bag, 'Bag1:Bag, 'Bag3:Bag] =? 'union['Bag2:Bag, 'Bag1:Bag, 'Bag1:Bag, 'a.Bag]
def p99 : Problem Sys2 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union a v_Bag3), (union v_Bag1 (union c (union v_Bag1 v_Bag3)))⟩, ⟨(union v_Bag2 c), (union v_Bag2 (union v_Bag1 (union v_Bag1 a)))⟩)
def u99 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c99 : Unification.complete p99 u99 := by certify_comp
theorem s99 : Unification.sound p99 u99 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'Sol1:Sol =? 'union['cell['Sol1:Sol], 'cell['union['Sol1:Sol, 'Sol1:Sol]], 'cell['union['tok.Sol, 'tok.Sol, 'Sol1:Sol]]]
def p100 : Problem Sol (Sol) := .bind fun (v_Sol1 : Sol) => (v_Sol1, (union (cell v_Sol1) (union (cell (union v_Sol1 v_Sol1)) (cell (union tok (union tok v_Sol1))))))
def u100 : UnifierSet.{0, 0} (Sol) := []
theorem c100 : Unification.complete p100 u100 := by certify_comp
theorem s100 : Unification.sound p100 u100 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'union['Bag3:Bag, 'Bag2:Bag, 'c['z.Num, 's['z.Num]], 'w['z.Num]] =? 'union['w['z.Num], 'w['z.Num], 'w['z.Num], 'w['z.Num]]
def p101 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag2, v_Bag3) : Bag × Bag) => ((union v_Bag3 (union v_Bag2 (union (c 0 (0 + 1)) (w 0)))), (union (w 0) (union (w 0) (union (w 0) (w 0)))))
def u101 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c101 : Unification.complete p101 u101 := by certify_comp
theorem s101 : Unification.sound p101 u101 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'union['a.Bag, 'box['k['Bag1:Bag]]] =? 'union['box['k['Bag1:Bag]], 'box['k['a.Bag]], 'box['k['a.Bag]], 'box['k['Bag1:Bag]]] ;; 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'union['Bag1:Bag, 'box['k['Bag1:Bag]], 'box['Box1:Box]]
def p102 : Problem Sys2 (Bag × Box) := .bind fun ((v_Bag1, v_Box1) : Bag × Box) => (⟨(union a (box (k v_Bag1))), (union v_Bag1 (union v_Bag1 (union v_Bag1 v_Bag1)))⟩, ⟨(union (box (k v_Bag1)) (union (box (k a)) (union (box (k a)) (box (k v_Bag1))))), (union v_Bag1 (union (box (k v_Bag1)) (box v_Box1)))⟩)
def u102 : UnifierSet.{0, 0} (Bag × Box) := []
theorem c102 : Unification.complete p102 u102 := by certify_comp
theorem s102 : Unification.sound p102 u102 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'w['z.Num], 'c['z.Num, 's['z.Num]]] =? 'union['w['z.Num], 'Bag1:Bag, 'c['z.Num, 's['z.Num]]] ;; 'Bag1:Bag =? 'union['w['z.Num], 'w['z.Num], 'c['z.Num, 'z.Num], 'w['z.Num]] ;; 'union['w['s['z.Num]], 'c['s['z.Num], 'z.Num], 'Bag1:Bag] =? 'union['c['z.Num, 's['z.Num]], 'c['z.Num, 'z.Num], 'w['s['z.Num]], 'Bag1:Bag]
def p103 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 (union (w 0) (c 0 (0 + 1)))), v_Bag1, (union (w (0 + 1)) (union (c (0 + 1) 0) v_Bag1))⟩, ⟨(union (w 0) (union v_Bag1 (c 0 (0 + 1)))), (union (w 0) (union (w 0) (union (c 0 0) (w 0)))), (union (c 0 (0 + 1)) (union (c 0 0) (union (w (0 + 1)) v_Bag1)))⟩)
def u103 : UnifierSet.{0, 0} (Bag) := []
theorem c103 : Unification.complete p103 u103 := by certify_comp
theorem s103 : Unification.sound p103 u103 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'union['a.Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'Bag1:Bag
def p104 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union a (union v_Bag1 v_Bag1)), v_Bag1)
def u104 : UnifierSet.{0, 0} (Bag) := []
theorem c104 : Unification.complete p104 u104 := by certify_comp
theorem s104 : Unification.sound p104 u104 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'Bag1:Bag, 'a.Bag] =? 'union['b.Bag, 'Bag1:Bag, 'Bag1:Bag] ;; 'Bag1:Bag =? 'Bag1:Bag ;; 'union['Bag1:Bag, 'b.Bag] =? 'Bag1:Bag
def p105 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union a (union v_Bag1 a)), v_Bag1, (union v_Bag1 b)⟩, ⟨(union b (union v_Bag1 v_Bag1)), v_Bag1, v_Bag1⟩)
def u105 : UnifierSet.{0, 0} (Bag) := []
theorem c105 : Unification.complete p105 u105 := by certify_comp
theorem s105 : Unification.sound p105 u105 := by certify_sound
end FuzzFLAT

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'par['stop.Proc, 'choice['plus['tau.Choice, 'pre['stop.Proc]]]] ;; 'par['Proc1:Proc, 'stop.Proc] =? 'par['Proc1:Proc, 'Proc1:Proc]
def p106 : Problem Sys2 (Proc) := .bind fun (v_Proc1 : Proc) => (⟨v_Proc1, (par v_Proc1 stop)⟩, ⟨(par stop (choice (plus tau (pre stop)))), (par v_Proc1 v_Proc1)⟩)
def u106 : UnifierSet.{0, 0} (Proc) := []
theorem c106 : Unification.complete p106 u106 := by certify_comp
theorem s106 : Unification.sound p106 u106 := by certify_sound
end FuzzTWO

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'par['Proc1:Proc, 'choice['plus['tau.Choice, 'pre['stop.Proc]]], 'stop.Proc, 'Proc1:Proc]
def p107 : Problem Proc (Proc) := .bind fun (v_Proc1 : Proc) => (v_Proc1, (par v_Proc1 (par (choice (plus tau (pre stop))) (par stop v_Proc1))))
def u107 : UnifierSet.{0, 0} (Proc) := []
theorem c107 : Unification.complete p107 u107 := by certify_comp
theorem s107 : Unification.sound p107 u107 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'union['Bag2:Bag, 'b.Bag] =? 'union['Bag1:Bag, 'c.Bag, 'a.Bag] ;; 'union['Bag2:Bag, 'b.Bag, 'a.Bag, 'b.Bag] =? 'union['a.Bag, 'b.Bag, 'c.Bag]
def p108 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union v_Bag2 b), (union v_Bag2 (union b (union a b)))⟩, ⟨(union v_Bag1 (union c a)), (union a (union b c))⟩)
def u108 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c108 : Unification.complete p108 u108 := by certify_comp
theorem s108 : Unification.sound p108 u108 := by certify_sound
end FuzzFLAT

namespace FuzzTWO
open Proc Choice
-- 'Proc2:Proc =? 'Proc1:Proc
def p109 : Problem Proc (Proc × Proc) := .bind fun ((v_Proc1, v_Proc2) : Proc × Proc) => (v_Proc2, v_Proc1)
def u109 : UnifierSet.{0, 0} (Proc × Proc) := [.bind fun (v_y0 : Proc) => (v_y0, v_y0)]
theorem c109 : Unification.complete p109 u109 := by certify_comp
theorem s109 : Unification.sound p109 u109 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'union['w['z.Num], 'Bag1:Bag, 'c['z.Num, 's['z.Num]]] =? 'union['Bag1:Bag, 'Bag1:Bag] ;; 'Bag1:Bag =? 'Bag1:Bag ;; 'union['Bag1:Bag, 'Bag1:Bag, 'c['z.Num, 'z.Num], 'Bag1:Bag] =? 'union['w['z.Num], 'w['s['z.Num]], 'Bag1:Bag, 'w['z.Num]]
def p110 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union (w 0) (union v_Bag1 (c 0 (0 + 1)))), v_Bag1, (union v_Bag1 (union v_Bag1 (union (c 0 0) v_Bag1)))⟩, ⟨(union v_Bag1 v_Bag1), v_Bag1, (union (w 0) (union (w (0 + 1)) (union v_Bag1 (w 0))))⟩)
def u110 : UnifierSet.{0, 0} (Bag) := []
theorem c110 : Unification.complete p110 u110 := by certify_comp
theorem s110 : Unification.sound p110 u110 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'Bag1:Bag ;; 'union['w['s['z.Num]], 'c['z.Num, 'z.Num]] =? 'Bag1:Bag
def p111 : Problem Sys2 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨v_Bag1, (union (w (0 + 1)) (c 0 0))⟩, ⟨v_Bag1, v_Bag1⟩)
def u111 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => (union (c 0 0) (w (0 + 1)))]
theorem c111 : Unification.complete p111 u111 := by certify_comp
theorem s111 : Unification.sound p111 u111 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['b.Bag, 'Bag1:Bag, 'c.Bag, 'Bag1:Bag] =? 'Bag1:Bag
def p112 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union b (union v_Bag1 (union c v_Bag1))), v_Bag1)
def u112 : UnifierSet.{0, 0} (Bag) := []
theorem c112 : Unification.complete p112 u112 := by certify_comp
theorem s112 : Unification.sound p112 u112 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['c['s['Num3:Num], 'z.Num], 'Bag1:Bag, 'c['z.Num, 'Num2:Num], 'w['z.Num]] =? 'union['c['s['Num1:Num], 'Num3:Num], 'w['s['z.Num]], 'c['s['Num3:Num], 'z.Num]] ;; 'union['w['s['Num1:Num]], 'w['z.Num], 'Bag3:Bag, 'Bag2:Bag] =? 'Bag1:Bag ;; 'union['c['z.Num, 's['Num1:Num]], 'c['z.Num, 's['Num3:Num]]] =? 'union['w['z.Num], 'c['s['Num2:Num], 'Num2:Num], 'c['z.Num, 'z.Num]]
def p113 : Problem Sys3 (Bag × Bag × Bag × Nat × Nat × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Num1, v_Num2, v_Num3) : Bag × Bag × Bag × Nat × Nat × Nat) => (⟨(union (c (v_Num3 + 1) 0) (union v_Bag1 (union (c 0 v_Num2) (w 0)))), (union (w (v_Num1 + 1)) (union (w 0) (union v_Bag3 v_Bag2))), (union (c 0 (v_Num1 + 1)) (c 0 (v_Num3 + 1)))⟩, ⟨(union (c (v_Num1 + 1) v_Num3) (union (w (0 + 1)) (c (v_Num3 + 1) 0))), v_Bag1, (union (w 0) (union (c (v_Num2 + 1) v_Num2) (c 0 0)))⟩)
def u113 : UnifierSet.{0, 0} (Bag × Bag × Bag × Nat × Nat × Nat) := []
theorem c113 : Unification.complete p113 u113 := by certify_comp
theorem s113 : Unification.sound p113 u113 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'union['box['k['Bag2:Bag]], 'box['k['a.Bag]], 'Bag1:Bag] =? 'Bag2:Bag ;; 'union['a.Bag, 'a.Bag] =? 'union['Bag1:Bag, 'Bag2:Bag, 'a.Bag]
def p114 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union (box (k v_Bag2)) (union (box (k a)) v_Bag1)), (union a a)⟩, ⟨v_Bag2, (union v_Bag1 (union v_Bag2 a))⟩)
def u114 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c114 : Unification.complete p114 u114 := by certify_comp
theorem s114 : Unification.sound p114 u114 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'c['s['z.Num], 'z.Num], 'c['z.Num, 'z.Num]] =? 'Bag1:Bag ;; 'union['Bag1:Bag, 'w['s['z.Num]]] =? 'Bag1:Bag ;; 'Bag1:Bag =? 'union['Bag1:Bag, 'Bag1:Bag]
def p115 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 (union (c (0 + 1) 0) (c 0 0))), (union v_Bag1 (w (0 + 1))), v_Bag1⟩, ⟨v_Bag1, v_Bag1, (union v_Bag1 v_Bag1)⟩)
def u115 : UnifierSet.{0, 0} (Bag) := []
theorem c115 : Unification.complete p115 u115 := by certify_comp
theorem s115 : Unification.sound p115 u115 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['c['z.Num, 's['z.Num]], 'Bag1:Bag, 'w['z.Num], 'c['z.Num, 's['Num1:Num]]] =? 'union['Bag2:Bag, 'c['s['Num2:Num], 'z.Num], 'w['s['Num1:Num]]] ;; 'union['Bag2:Bag, 'Bag2:Bag, 'c['s['Num2:Num], 'z.Num], 'c['s['z.Num], 'Num1:Num]] =? 'union['w['s['Num1:Num]], 'c['z.Num, 's['Num1:Num]]] ;; 'Bag1:Bag =? 'union['w['z.Num], 'Bag1:Bag]
def p116 : Problem Sys3 (Bag × Bag × Nat × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Num1, v_Num2) : Bag × Bag × Nat × Nat) => (⟨(union (c 0 (0 + 1)) (union v_Bag1 (union (w 0) (c 0 (v_Num1 + 1))))), (union v_Bag2 (union v_Bag2 (union (c (v_Num2 + 1) 0) (c (0 + 1) v_Num1)))), v_Bag1⟩, ⟨(union v_Bag2 (union (c (v_Num2 + 1) 0) (w (v_Num1 + 1)))), (union (w (v_Num1 + 1)) (c 0 (v_Num1 + 1))), (union (w 0) v_Bag1)⟩)
def u116 : UnifierSet.{0, 0} (Bag × Bag × Nat × Nat) := []
theorem c116 : Unification.complete p116 u116 := by certify_comp
theorem s116 : Unification.sound p116 u116 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'union['box['k['a.Bag]], 'a.Bag, 'a.Bag, 'a.Bag] =? 'union['box['k['Bag3:Bag]], 'Bag1:Bag] ;; 'union['a.Bag, 'Bag3:Bag, 'a.Bag] =? 'union['box['k['Bag2:Bag]], 'Bag2:Bag, 'Bag3:Bag, 'box['k['a.Bag]]]
def p117 : Problem Sys2 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union (box (k a)) (union a (union a a))), (union a (union v_Bag3 a))⟩, ⟨(union (box (k v_Bag3)) v_Bag1), (union (box (k v_Bag2)) (union v_Bag2 (union v_Bag3 (box (k a)))))⟩)
def u117 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c117 : Unification.complete p117 u117 := by certify_comp
theorem s117 : Unification.sound p117 u117 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'Bag1:Bag ;; 'union['w['s['Num1:Num]], 'w['s['Num1:Num]]] =? 'union['w['z.Num], 'c['z.Num, 's['Num1:Num]], 'w['s['Num1:Num]], 'Bag1:Bag] ;; 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'c['z.Num, 's['Num1:Num]]] =? 'union['Bag1:Bag, 'w['Num1:Num], 'Bag1:Bag, 'Bag1:Bag]
def p118 : Problem Sys3 (Bag × Nat) := .bind fun ((v_Bag1, v_Num1) : Bag × Nat) => (⟨v_Bag1, (union (w (v_Num1 + 1)) (w (v_Num1 + 1))), (union v_Bag1 (union v_Bag1 (union v_Bag1 (c 0 (v_Num1 + 1)))))⟩, ⟨v_Bag1, (union (w 0) (union (c 0 (v_Num1 + 1)) (union (w (v_Num1 + 1)) v_Bag1))), (union v_Bag1 (union (w v_Num1) (union v_Bag1 v_Bag1)))⟩)
def u118 : UnifierSet.{0, 0} (Bag × Nat) := []
theorem c118 : Unification.complete p118 u118 := by certify_comp
theorem s118 : Unification.sound p118 u118 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'a.Bag =? 'Bag1:Bag ;; 'union['box['k['Bag1:Bag]], 'Bag1:Bag, 'box['k['a.Bag]], 'Bag1:Bag] =? 'a.Bag ;; 'union['box['Box2:Box], 'box['Box2:Box]] =? 'union['Bag1:Bag, 'box['k['Bag1:Bag]]]
def p119 : Problem Sys3 (Bag × Box) := .bind fun ((v_Bag1, v_Box2) : Bag × Box) => (⟨a, (union (box (k v_Bag1)) (union v_Bag1 (union (box (k a)) v_Bag1))), (union (box v_Box2) (box v_Box2))⟩, ⟨v_Bag1, a, (union v_Bag1 (box (k v_Bag1)))⟩)
def u119 : UnifierSet.{0, 0} (Bag × Box) := []
theorem c119 : Unification.complete p119 u119 := by certify_comp
theorem s119 : Unification.sound p119 u119 := by certify_sound
end FuzzBOXED

namespace FuzzTWO
open Proc Choice
-- 'par['Proc1:Proc, 'stop.Proc, 'choice['Choice1:Choice], 'Proc2:Proc] =? 'par['choice['plus['tau.Choice, 'Choice1:Choice]], 'stop.Proc, 'choice['plus['tau.Choice, 'tau.Choice, 'tau.Choice]], 'choice['plus['tau.Choice, 'Choice1:Choice, 'pre['Proc2:Proc], 'Choice1:Choice]]]
def p120 : Problem Proc (Choice × Proc × Proc) := .bind fun ((v_Choice1, v_Proc1, v_Proc2) : Choice × Proc × Proc) => ((par v_Proc1 (par stop (par (choice v_Choice1) v_Proc2))), (par (choice (plus tau v_Choice1)) (par stop (par (choice (plus tau (plus tau tau))) (choice (plus tau (plus v_Choice1 (plus (pre v_Proc2) v_Choice1))))))))
def u120 : UnifierSet.{0, 0} (Choice × Proc × Proc) := [.bind fun (_ : Unit) => ((plus tau (plus tau tau)), (par (choice (plus (pre nil) (plus tau (plus tau (plus tau (plus tau (plus tau (plus tau tau)))))))) (choice (plus tau (plus tau (plus tau tau))))), nil), .bind fun (_ : Unit) => ((plus tau (plus tau tau)), (choice (plus (pre (choice (plus tau (plus tau (plus tau tau))))) (plus tau (plus tau (plus tau (plus tau (plus tau (plus tau tau)))))))), (choice (plus tau (plus tau (plus tau tau)))))]
theorem c120 : Unification.complete p120 u120 := by certify_comp
theorem s120 : Unification.sound p120 u120 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'union['Bag2:Bag, 'w['z.Num], 'c['z.Num, 'z.Num], 'c['z.Num, 'z.Num]] =? 'union['Bag2:Bag, 'Bag2:Bag, 'Bag2:Bag, 'Bag1:Bag]
def p121 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => ((union v_Bag2 (union (w 0) (union (c 0 0) (c 0 0)))), (union v_Bag2 (union v_Bag2 (union v_Bag2 v_Bag1))))
def u121 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (_ : Unit) => ((w 0), (c 0 0)), .bind fun (_ : Unit) => ((union (c 0 0) (union (c 0 0) (w 0))), empty)]
theorem c121 : Unification.complete p121 u121 := by certify_comp
theorem s121 : Unification.sound p121 u121 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'c.Bag] =? 'union['b.Bag, 'b.Bag, 'Bag2:Bag] ;; 'union['c.Bag, 'c.Bag] =? 'union['a.Bag, 'a.Bag, 'a.Bag] ;; 'union['Bag1:Bag, 'Bag3:Bag, 'Bag1:Bag] =? 'b.Bag
def p122 : Problem Sys3 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union a c), (union c c), (union v_Bag1 (union v_Bag3 v_Bag1))⟩, ⟨(union b (union b v_Bag2)), (union a (union a a)), b⟩)
def u122 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c122 : Unification.complete p122 u122 := by certify_comp
theorem s122 : Unification.sound p122 u122 := by certify_sound
end FuzzFLAT

namespace FuzzTWO
open Proc Choice
-- 'par['choice['plus['tau.Choice, 'Choice1:Choice, 'Choice1:Choice]], 'stop.Proc, 'stop.Proc, 'choice['plus['tau.Choice, 'Choice1:Choice, 'tau.Choice, 'Choice1:Choice]]] =? 'Proc1:Proc ;; 'par['choice['plus['Choice1:Choice, 'tau.Choice, 'tau.Choice]], 'stop.Proc] =? 'par['choice['plus['pre['Proc1:Proc], 'tau.Choice]], 'Proc1:Proc, 'choice['plus['tau.Choice, 'Choice1:Choice, 'pre['stop.Proc]]], 'choice['plus['tau.Choice, 'tau.Choice, 'pre['Proc1:Proc], 'tau.Choice]]] ;; 'par['stop.Proc, 'Proc1:Proc, 'choice['plus['Choice1:Choice, 'pre['Proc1:Proc], 'Choice1:Choice]]] =? 'stop.Proc
def p123 : Problem Sys3 (Choice × Proc) := .bind fun ((v_Choice1, v_Proc1) : Choice × Proc) => (⟨(par (choice (plus tau (plus v_Choice1 v_Choice1))) (par stop (par stop (choice (plus tau (plus v_Choice1 (plus tau v_Choice1))))))), (par (choice (plus v_Choice1 (plus tau tau))) stop), (par stop (par v_Proc1 (choice (plus v_Choice1 (plus (pre v_Proc1) v_Choice1)))))⟩, ⟨v_Proc1, (par (choice (plus (pre v_Proc1) tau)) (par v_Proc1 (par (choice (plus tau (plus v_Choice1 (pre stop)))) (choice (plus tau (plus tau (plus (pre v_Proc1) tau))))))), stop⟩)
def u123 : UnifierSet.{0, 0} (Choice × Proc) := []
theorem c123 : Unification.complete p123 u123 := by certify_comp
theorem s123 : Unification.sound p123 u123 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'union['c['z.Num, 'z.Num], 'w['s['z.Num]], 'Bag2:Bag] =? 'union['Bag2:Bag, 'Bag1:Bag] ;; 'union['Bag1:Bag, 'w['z.Num], 'w['s['z.Num]]] =? 'union['w['z.Num], 'c['z.Num, 'z.Num]] ;; 'union['w['s['z.Num]], 'Bag3:Bag, 'w['z.Num], 'Bag1:Bag] =? 'union['Bag3:Bag, 'w['s['z.Num]], 'c['z.Num, 'z.Num]]
def p124 : Problem Sys3 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union (c 0 0) (union (w (0 + 1)) v_Bag2)), (union v_Bag1 (union (w 0) (w (0 + 1)))), (union (w (0 + 1)) (union v_Bag3 (union (w 0) v_Bag1)))⟩, ⟨(union v_Bag2 v_Bag1), (union (w 0) (c 0 0)), (union v_Bag3 (union (w (0 + 1)) (c 0 0)))⟩)
def u124 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c124 : Unification.complete p124 u124 := by certify_comp
theorem s124 : Unification.sound p124 u124 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'Bag1:Bag, 'Bag2:Bag, 'Bag1:Bag] =? 'union['a.Bag, 'b.Bag, 'Bag1:Bag, 'c.Bag] ;; 'union['Bag1:Bag, 'Bag2:Bag] =? 'Bag1:Bag ;; 'union['a.Bag, 'c.Bag] =? 'Bag1:Bag
def p125 : Problem Sys3 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union a (union v_Bag1 (union v_Bag2 v_Bag1))), (union v_Bag1 v_Bag2), (union a c)⟩, ⟨(union a (union b (union v_Bag1 c))), v_Bag1, v_Bag1⟩)
def u125 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c125 : Unification.complete p125 u125 := by certify_comp
theorem s125 : Unification.sound p125 u125 := by certify_sound
end FuzzFLAT

namespace FuzzFLAT
open Bag
-- 'Bag3:Bag =? 'Bag3:Bag
def p126 : Problem Bag (Bag) := .bind fun (v_Bag3 : Bag) => (v_Bag3, v_Bag3)
def u126 : UnifierSet.{0, 0} (Bag) := [.bind fun (v_y0 : Bag) => v_y0]
theorem c126 : Unification.complete p126 u126 := by certify_comp
theorem s126 : Unification.sound p126 u126 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'union['cell['union['Sol2:Sol, 'Sol1:Sol]], 'Sol2:Sol, 'Sol1:Sol, 'tok.Sol] =? 'union['tok.Sol, 'Sol2:Sol, 'Sol2:Sol, 'tok.Sol] ;; 'union['Sol2:Sol, 'Sol2:Sol] =? 'union['cell['union['cell['Sol1:Sol], 'Sol1:Sol, 'cell['Sol1:Sol]]], 'Sol2:Sol, 'tok.Sol] ;; 'union['cell['union['cell['Sol2:Sol], 'Sol1:Sol, 'cell['Sol2:Sol], 'tok.Sol]], 'Sol1:Sol] =? 'union['cell['union['Sol2:Sol, 'Sol2:Sol, 'tok.Sol, 'cell['tok.Sol]]], 'Sol2:Sol, 'tok.Sol]
def p127 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union (cell (union v_Sol2 v_Sol1)) (union v_Sol2 (union v_Sol1 tok))), (union v_Sol2 v_Sol2), (union (cell (union (cell v_Sol2) (union v_Sol1 (union (cell v_Sol2) tok)))) v_Sol1)⟩, ⟨(union tok (union v_Sol2 (union v_Sol2 tok))), (union (cell (union (cell v_Sol1) (union v_Sol1 (cell v_Sol1)))) (union v_Sol2 tok)), (union (cell (union v_Sol2 (union v_Sol2 (union tok (cell tok))))) (union v_Sol2 tok))⟩)
def u127 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c127 : Unification.complete p127 u127 := by certify_comp
theorem s127 : Unification.sound p127 u127 := by certify_sound
end FuzzCHAM

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'tok.Sol, 'tok.Sol, 'Sol1:Sol] =? 'Sol1:Sol
def p128 : Problem Sol (Sol) := .bind fun (v_Sol1 : Sol) => ((union tok (union tok (union tok v_Sol1))), v_Sol1)
def u128 : UnifierSet.{0, 0} (Sol) := []
theorem c128 : Unification.complete p128 u128 := by certify_comp
theorem s128 : Unification.sound p128 u128 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'union['box['k['Bag1:Bag]], 'Bag3:Bag] =? 'union['Bag1:Bag, 'Bag3:Bag, 'a.Bag]
def p129 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag3) : Bag × Bag) => ((union (box (k v_Bag1)) v_Bag3), (union v_Bag1 (union v_Bag3 a)))
def u129 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c129 : Unification.complete p129 u129 := by certify_comp
theorem s129 : Unification.sound p129 u129 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'union['Bag3:Bag, 'a.Bag, 'c.Bag] =? 'union['a.Bag, 'c.Bag, 'Bag1:Bag, 'a.Bag]
def p130 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag3) : Bag × Bag) => ((union v_Bag3 (union a c)), (union a (union c (union v_Bag1 a))))
def u130 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => (v_y0, (union a v_y0))]
theorem c130 : Unification.complete p130 u130 := by certify_comp
theorem s130 : Unification.sound p130 u130 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'w['z.Num], 'w['s['z.Num]], 'w['z.Num]] =? 'union['w['s['z.Num]], 'w['z.Num], 'Bag1:Bag, 'Bag1:Bag]
def p131 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union v_Bag1 (union (w 0) (union (w (0 + 1)) (w 0)))), (union (w (0 + 1)) (union (w 0) (union v_Bag1 v_Bag1))))
def u131 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => (w 0)]
theorem c131 : Unification.complete p131 u131 := by certify_comp
theorem s131 : Unification.sound p131 u131 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'Bag1:Bag, 'a.Bag] =? 'a.Bag ;; 'union['Bag3:Bag, 'a.Bag, 'Bag2:Bag] =? 'union['b.Bag, 'Bag2:Bag, 'a.Bag]
def p132 : Problem Sys2 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union a (union v_Bag1 a)), (union v_Bag3 (union a v_Bag2))⟩, ⟨a, (union b (union v_Bag2 a))⟩)
def u132 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c132 : Unification.complete p132 u132 := by certify_comp
theorem s132 : Unification.sound p132 u132 := by certify_sound
end FuzzFLAT

namespace FuzzBOXED
open Bag Box
-- 'union['Bag1:Bag, 'box['k['a.Bag]], 'a.Bag, 'Bag1:Bag] =? 'Bag1:Bag ;; 'union['Bag1:Bag, 'a.Bag] =? 'union['Bag1:Bag, 'Bag1:Bag]
def p133 : Problem Sys2 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 (union (box (k a)) (union a v_Bag1))), (union v_Bag1 a)⟩, ⟨v_Bag1, (union v_Bag1 v_Bag1)⟩)
def u133 : UnifierSet.{0, 0} (Bag) := []
theorem c133 : Unification.complete p133 u133 := by certify_comp
theorem s133 : Unification.sound p133 u133 := by certify_sound
end FuzzBOXED

namespace FuzzCHAM
open Sol
-- 'tok.Sol =? 'union['Sol1:Sol, 'Sol1:Sol]
def p134 : Problem Sol (Sol) := .bind fun (v_Sol1 : Sol) => (tok, (union v_Sol1 v_Sol1))
def u134 : UnifierSet.{0, 0} (Sol) := []
theorem c134 : Unification.complete p134 u134 := by certify_comp
theorem s134 : Unification.sound p134 u134 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'par['Proc2:Proc, 'Proc1:Proc, 'Proc1:Proc] =? 'par['stop.Proc, 'stop.Proc, 'choice['plus['Choice1:Choice, 'tau.Choice, 'Choice1:Choice]], 'stop.Proc]
def p135 : Problem Proc (Choice × Proc × Proc) := .bind fun ((v_Choice1, v_Proc1, v_Proc2) : Choice × Proc × Proc) => ((par v_Proc2 (par v_Proc1 v_Proc1)), (par stop (par stop (par (choice (plus v_Choice1 (plus tau v_Choice1))) stop))))
def u135 : UnifierSet.{0, 0} (Choice × Proc × Proc) := [.bind fun (v_y0 : Choice) => (v_y0, nil, (par (choice (plus tau (plus v_y0 v_y0))) (par stop (par stop stop)))), .bind fun (v_y0 : Choice) => (v_y0, stop, (par (choice (plus tau (plus v_y0 v_y0))) stop))]
theorem c135 : Unification.complete p135 u135 := by certify_comp
theorem s135 : Unification.sound p135 u135 := by certify_sound
end FuzzTWO

namespace FuzzCHAM
open Sol
-- 'union['cell['union['cell['Sol3:Sol], 'cell['Sol1:Sol], 'Sol2:Sol, 'tok.Sol]], 'tok.Sol, 'cell['union['Sol2:Sol, 'cell['tok.Sol], 'Sol3:Sol]], 'cell['union['cell['Sol2:Sol], 'tok.Sol, 'cell['Sol1:Sol]]]] =? 'union['tok.Sol, 'cell['union['cell['Sol2:Sol], 'tok.Sol, 'tok.Sol]], 'tok.Sol, 'tok.Sol] ;; 'Sol2:Sol =? 'union['cell['union['Sol2:Sol, 'cell['tok.Sol]]], 'cell['Sol2:Sol], 'tok.Sol, 'cell['union['cell['Sol1:Sol], 'tok.Sol, 'Sol1:Sol, 'tok.Sol]]] ;; 'union['Sol1:Sol, 'cell['union['Sol3:Sol, 'Sol2:Sol, 'Sol1:Sol]], 'Sol3:Sol] =? 'Sol2:Sol
def p136 : Problem Sys3 (Sol × Sol × Sol) := .bind fun ((v_Sol1, v_Sol2, v_Sol3) : Sol × Sol × Sol) => (⟨(union (cell (union (cell v_Sol3) (union (cell v_Sol1) (union v_Sol2 tok)))) (union tok (union (cell (union v_Sol2 (union (cell tok) v_Sol3))) (cell (union (cell v_Sol2) (union tok (cell v_Sol1))))))), v_Sol2, (union v_Sol1 (union (cell (union v_Sol3 (union v_Sol2 v_Sol1))) v_Sol3))⟩, ⟨(union tok (union (cell (union (cell v_Sol2) (union tok tok))) (union tok tok))), (union (cell (union v_Sol2 (cell tok))) (union (cell v_Sol2) (union tok (cell (union (cell v_Sol1) (union tok (union v_Sol1 tok))))))), v_Sol2⟩)
def u136 : UnifierSet.{0, 0} (Sol × Sol × Sol) := []
theorem c136 : Unification.complete p136 u136 := by certify_comp
theorem s136 : Unification.sound p136 u136 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'union['Bag1:Bag, 'box['k['Bag1:Bag]]] =? 'Bag1:Bag ;; 'union['box['k['a.Bag]], 'a.Bag, 'Bag1:Bag] =? 'union['box['k['a.Bag]], 'box['k['Bag1:Bag]], 'a.Bag, 'Bag1:Bag] ;; 'Bag1:Bag =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'a.Bag]
def p137 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 (box (k v_Bag1))), (union (box (k a)) (union a v_Bag1)), v_Bag1⟩, ⟨v_Bag1, (union (box (k a)) (union (box (k v_Bag1)) (union a v_Bag1))), (union v_Bag1 (union v_Bag1 (union v_Bag1 a)))⟩)
def u137 : UnifierSet.{0, 0} (Bag) := []
theorem c137 : Unification.complete p137 u137 := by certify_comp
theorem s137 : Unification.sound p137 u137 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'Bag2:Bag =? 'union['c.Bag, 'Bag3:Bag, 'b.Bag, 'Bag2:Bag] ;; 'union['Bag2:Bag, 'Bag3:Bag, 'c.Bag, 'c.Bag] =? 'union['Bag3:Bag, 'a.Bag, 'a.Bag, 'Bag2:Bag]
def p138 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag2, v_Bag3) : Bag × Bag) => (⟨v_Bag2, (union v_Bag2 (union v_Bag3 (union c c)))⟩, ⟨(union c (union v_Bag3 (union b v_Bag2))), (union v_Bag3 (union a (union a v_Bag2)))⟩)
def u138 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c138 : Unification.complete p138 u138 := by certify_comp
theorem s138 : Unification.sound p138 u138 := by certify_sound
end FuzzFLAT

namespace FuzzFLAT
open Bag
-- 'Bag1:Bag =? 'union['a.Bag, 'a.Bag] ;; 'union['c.Bag, 'b.Bag, 'Bag1:Bag] =? 'union['c.Bag, 'b.Bag, 'b.Bag, 'a.Bag] ;; 'Bag1:Bag =? 'union['a.Bag, 'a.Bag, 'Bag1:Bag]
def p139 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨v_Bag1, (union c (union b v_Bag1)), v_Bag1⟩, ⟨(union a a), (union c (union b (union b a))), (union a (union a v_Bag1))⟩)
def u139 : UnifierSet.{0, 0} (Bag) := []
theorem c139 : Unification.complete p139 u139 := by certify_comp
theorem s139 : Unification.sound p139 u139 := by certify_sound
end FuzzFLAT

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'Proc1:Proc
def p140 : Problem Proc (Proc) := .bind fun (v_Proc1 : Proc) => (v_Proc1, v_Proc1)
def u140 : UnifierSet.{0, 0} (Proc) := [.bind fun (v_y0 : Proc) => v_y0]
theorem c140 : Unification.complete p140 u140 := by certify_comp
theorem s140 : Unification.sound p140 u140 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'c.Bag, 'c.Bag, 'a.Bag] =? 'union['Bag1:Bag, 'c.Bag, 'a.Bag] ;; 'b.Bag =? 'Bag2:Bag
def p141 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union a (union c (union c a))), b⟩, ⟨(union v_Bag1 (union c a)), v_Bag2⟩)
def u141 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (_ : Unit) => ((union a c), b)]
theorem c141 : Unification.complete p141 u141 := by certify_comp
theorem s141 : Unification.sound p141 u141 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'c['z.Num, 'z.Num]] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'c['s['Num1:Num], 'Num1:Num]] ;; 'Bag1:Bag =? 'Bag1:Bag
def p142 : Problem Sys2 (Bag × Nat) := .bind fun ((v_Bag1, v_Num1) : Bag × Nat) => (⟨(union v_Bag1 (c 0 0)), v_Bag1⟩, ⟨(union v_Bag1 (union v_Bag1 (union v_Bag1 (c (v_Num1 + 1) v_Num1)))), v_Bag1⟩)
def u142 : UnifierSet.{0, 0} (Bag × Nat) := []
theorem c142 : Unification.complete p142 u142 := by certify_comp
theorem s142 : Unification.sound p142 u142 := by certify_sound
end FuzzNUMS

namespace FuzzCHAM
open Sol
-- 'union['Sol1:Sol, 'tok.Sol, 'Sol1:Sol] =? 'union['cell['union['tok.Sol, 'tok.Sol, 'Sol1:Sol, 'Sol1:Sol]], 'cell['union['tok.Sol, 'tok.Sol, 'tok.Sol, 'Sol1:Sol]], 'tok.Sol] ;; 'tok.Sol =? 'Sol1:Sol ;; 'union['Sol1:Sol, 'Sol1:Sol, 'tok.Sol, 'cell['union['tok.Sol, 'Sol1:Sol, 'cell['Sol1:Sol]]]] =? 'union['Sol1:Sol, 'tok.Sol]
def p143 : Problem Sys3 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨(union v_Sol1 (union tok v_Sol1)), tok, (union v_Sol1 (union v_Sol1 (union tok (cell (union tok (union v_Sol1 (cell v_Sol1)))))))⟩, ⟨(union (cell (union tok (union tok (union v_Sol1 v_Sol1)))) (union (cell (union tok (union tok (union tok v_Sol1)))) tok)), v_Sol1, (union v_Sol1 tok)⟩)
def u143 : UnifierSet.{0, 0} (Sol) := []
theorem c143 : Unification.complete p143 u143 := by certify_comp
theorem s143 : Unification.sound p143 u143 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'par['Proc1:Proc, 'Proc3:Proc, 'choice['plus['Choice3:Choice, 'tau.Choice]], 'Proc2:Proc] =? 'par['Proc3:Proc, 'choice['Choice3:Choice], 'choice['plus['Choice2:Choice, 'tau.Choice]], 'choice['plus['tau.Choice, 'Choice2:Choice, 'tau.Choice, 'pre['Proc2:Proc]]]] ;; 'par['choice['plus['Choice2:Choice, 'pre['stop.Proc], 'pre['Proc3:Proc], 'Choice3:Choice]], 'choice['plus['Choice2:Choice, 'tau.Choice]]] =? 'Proc2:Proc ;; 'par['stop.Proc, 'Proc2:Proc, 'stop.Proc, 'Proc3:Proc] =? 'par['Proc3:Proc, 'Proc1:Proc, 'choice['plus['Choice3:Choice, 'Choice3:Choice]], 'Proc2:Proc]
def p144 : Problem Sys3 (Choice × Choice × Proc × Proc × Proc) := .bind fun ((v_Choice2, v_Choice3, v_Proc1, v_Proc2, v_Proc3) : Choice × Choice × Proc × Proc × Proc) => (⟨(par v_Proc1 (par v_Proc3 (par (choice (plus v_Choice3 tau)) v_Proc2))), (par (choice (plus v_Choice2 (plus (pre stop) (plus (pre v_Proc3) v_Choice3)))) (choice (plus v_Choice2 tau))), (par stop (par v_Proc2 (par stop v_Proc3)))⟩, ⟨(par v_Proc3 (par (choice v_Choice3) (par (choice (plus v_Choice2 tau)) (choice (plus tau (plus v_Choice2 (plus tau (pre v_Proc2)))))))), v_Proc2, (par v_Proc3 (par v_Proc1 (par (choice (plus v_Choice3 v_Choice3)) v_Proc2)))⟩)
def u144 : UnifierSet.{0, 0} (Choice × Choice × Proc × Proc × Proc) := []
theorem c144 : Unification.complete p144 u144 := by certify_comp
theorem s144 : Unification.sound p144 u144 := by certify_sound
end FuzzTWO

namespace FuzzTWO
open Proc Choice
-- 'par['Proc2:Proc, 'Proc2:Proc, 'Proc1:Proc, 'Proc3:Proc] =? 'Proc2:Proc ;; 'par['Proc2:Proc, 'choice['Choice3:Choice]] =? 'par['Proc3:Proc, 'stop.Proc, 'stop.Proc, 'Proc1:Proc] ;; 'par['stop.Proc, 'choice['plus['Choice2:Choice, 'Choice2:Choice, 'pre['Proc1:Proc]]], 'choice['Choice1:Choice]] =? 'par['Proc1:Proc, 'stop.Proc, 'stop.Proc, 'Proc2:Proc]
def p145 : Problem Sys3 (Choice × Choice × Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Choice3, v_Proc1, v_Proc2, v_Proc3) : Choice × Choice × Choice × Proc × Proc × Proc) => (⟨(par v_Proc2 (par v_Proc2 (par v_Proc1 v_Proc3))), (par v_Proc2 (choice v_Choice3)), (par stop (par (choice (plus v_Choice2 (plus v_Choice2 (pre v_Proc1)))) (choice v_Choice1)))⟩, ⟨v_Proc2, (par v_Proc3 (par stop (par stop v_Proc1))), (par v_Proc1 (par stop (par stop v_Proc2)))⟩)
def u145 : UnifierSet.{0, 0} (Choice × Choice × Choice × Proc × Proc × Proc) := []
theorem c145 : Unification.complete p145 u145 := by certify_comp
theorem s145 : Unification.sound p145 u145 := by certify_sound
end FuzzTWO

namespace FuzzTWO
open Proc Choice
-- 'par['stop.Proc, 'stop.Proc, 'Proc1:Proc] =? 'Proc1:Proc ;; 'par['stop.Proc, 'choice['plus['pre['Proc1:Proc], 'tau.Choice, 'pre['stop.Proc]]]] =? 'par['Proc1:Proc, 'Proc1:Proc, 'stop.Proc] ;; 'Proc1:Proc =? 'par['choice['plus['Choice1:Choice, 'pre['Proc1:Proc]]], 'Proc1:Proc, 'choice['plus['pre['Proc1:Proc], 'tau.Choice, 'tau.Choice, 'pre['Proc1:Proc]]]]
def p146 : Problem Sys3 (Choice × Proc) := .bind fun ((v_Choice1, v_Proc1) : Choice × Proc) => (⟨(par stop (par stop v_Proc1)), (par stop (choice (plus (pre v_Proc1) (plus tau (pre stop))))), v_Proc1⟩, ⟨v_Proc1, (par v_Proc1 (par v_Proc1 stop)), (par (choice (plus v_Choice1 (pre v_Proc1))) (par v_Proc1 (choice (plus (pre v_Proc1) (plus tau (plus tau (pre v_Proc1)))))))⟩)
def u146 : UnifierSet.{0, 0} (Choice × Proc) := []
theorem c146 : Unification.complete p146 u146 := by certify_comp
theorem s146 : Unification.sound p146 u146 := by certify_sound
end FuzzTWO

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'par['Proc1:Proc, 'Proc1:Proc, 'choice['plus['pre['Proc1:Proc], 'pre['stop.Proc], 'pre['Proc1:Proc]]], 'stop.Proc] ;; 'stop.Proc =? 'stop.Proc
def p147 : Problem Sys2 (Proc) := .bind fun (v_Proc1 : Proc) => (⟨v_Proc1, stop⟩, ⟨(par v_Proc1 (par v_Proc1 (par (choice (plus (pre v_Proc1) (plus (pre stop) (pre v_Proc1)))) stop))), stop⟩)
def u147 : UnifierSet.{0, 0} (Proc) := []
theorem c147 : Unification.complete p147 u147 := by certify_comp
theorem s147 : Unification.sound p147 u147 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'Bag2:Bag =? 'union['c['s['z.Num], 'z.Num], 'Bag2:Bag, 'Bag2:Bag, 'Bag2:Bag] ;; 'union['Bag2:Bag, 'Bag1:Bag] =? 'union['c['s['z.Num], 'z.Num], 'Bag1:Bag, 'c['z.Num, 's['z.Num]], 'Bag1:Bag]
def p148 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨v_Bag2, (union v_Bag2 v_Bag1)⟩, ⟨(union (c (0 + 1) 0) (union v_Bag2 (union v_Bag2 v_Bag2))), (union (c (0 + 1) 0) (union v_Bag1 (union (c 0 (0 + 1)) v_Bag1)))⟩)
def u148 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c148 : Unification.complete p148 u148 := by certify_comp
theorem s148 : Unification.sound p148 u148 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'a.Bag =? 'union['box['k['Bag2:Bag]], 'a.Bag, 'Bag1:Bag]
def p149 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (a, (union (box (k v_Bag2)) (union a v_Bag1)))
def u149 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c149 : Unification.complete p149 u149 := by certify_comp
theorem s149 : Unification.sound p149 u149 := by certify_sound
end FuzzBOXED
