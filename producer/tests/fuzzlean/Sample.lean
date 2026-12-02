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
-- 'union['tok.Sol, 'cell['union['Sol1:Sol, 'tok.Sol, 'Sol2:Sol, 'Sol1:Sol]], 'tok.Sol] =? 'union['cell['union['cell['Sol2:Sol], 'Sol1:Sol]], 'Sol1:Sol, 'cell['union['Sol1:Sol, 'tok.Sol]], 'Sol1:Sol] ;; 'tok.Sol =? 'Sol2:Sol ;; 'tok.Sol =? 'tok.Sol
def p0 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union tok (union (cell (union v_Sol1 (union tok (union v_Sol2 v_Sol1)))) tok)), tok, tok⟩, ⟨(union (cell (union (cell v_Sol2) v_Sol1)) (union v_Sol1 (union (cell (union v_Sol1 tok)) v_Sol1))), v_Sol2, tok⟩)
def u0 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c0 : Unification.complete p0 u0 := by certify_comp
theorem s0 : Unification.sound p0 u0 := by certify_sound
end FuzzCHAM

namespace FuzzBOXED
open Bag Box
-- 'a.Bag =? 'Bag1:Bag
def p1 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => (a, v_Bag1)
def u1 : UnifierSet.{0, 0} (Bag) := [.bind fun (_ : Unit) => a]
theorem c1 : Unification.complete p1 u1 := by certify_comp
theorem s1 : Unification.sound p1 u1 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'Bag2:Bag =? 'union['Bag3:Bag, 'w['Num1:Num], 'c['Num3:Num, 'z.Num]]
def p2 : Problem Bag (Bag × Bag × Nat × Nat) := .bind fun ((v_Bag2, v_Bag3, v_Num1, v_Num3) : Bag × Bag × Nat × Nat) => (v_Bag2, (union v_Bag3 (union (w v_Num1) (c v_Num3 0))))
def u2 : UnifierSet.{0, 0} (Bag × Bag × Nat × Nat) := [.bind fun ((v_y0, v_y1, v_y2) : Bag × Nat × Nat) => ((union (c v_y2 0) (union (w v_y1) v_y0)), v_y0, v_y1, v_y2)]
theorem c2 : Unification.complete p2 u2 := by certify_comp
theorem s2 : Unification.sound p2 u2 := by certify_sound
end FuzzNUMS

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'par['Proc1:Proc, 'Proc1:Proc] ;; 'par['Proc1:Proc, 'Proc1:Proc, 'stop.Proc] =? 'par['Proc1:Proc, 'stop.Proc] ;; 'par['stop.Proc, 'Proc1:Proc, 'Proc1:Proc, 'choice['plus['pre['Proc1:Proc], 'Choice3:Choice, 'tau.Choice]]] =? 'par['Proc1:Proc, 'stop.Proc]
def p3 : Problem Sys3 (Choice × Proc) := .bind fun ((v_Choice3, v_Proc1) : Choice × Proc) => (⟨v_Proc1, (par v_Proc1 (par v_Proc1 stop)), (par stop (par v_Proc1 (par v_Proc1 (choice (plus (pre v_Proc1) (plus v_Choice3 tau))))))⟩, ⟨(par v_Proc1 v_Proc1), (par v_Proc1 stop), (par v_Proc1 stop)⟩)
def u3 : UnifierSet.{0, 0} (Choice × Proc) := []
theorem c3 : Unification.complete p3 u3 := by certify_comp
theorem s3 : Unification.sound p3 u3 := by certify_sound
end FuzzTWO

namespace FuzzBOXED
open Bag Box
-- 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'Bag2:Bag] =? 'union['box['Box1:Box], 'Bag1:Bag] ;; 'union['Bag2:Bag, 'Bag3:Bag] =? 'union['a.Bag, 'a.Bag] ;; 'union['Bag3:Bag, 'Bag3:Bag] =? 'a.Bag
def p4 : Problem Sys3 (Bag × Bag × Bag × Box) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Box1) : Bag × Bag × Bag × Box) => (⟨(union v_Bag1 (union v_Bag1 (union v_Bag1 v_Bag2))), (union v_Bag2 v_Bag3), (union v_Bag3 v_Bag3)⟩, ⟨(union (box v_Box1) v_Bag1), (union a a), a⟩)
def u4 : UnifierSet.{0, 0} (Bag × Bag × Bag × Box) := []
theorem c4 : Unification.complete p4 u4 := by certify_comp
theorem s4 : Unification.sound p4 u4 := by certify_sound
end FuzzBOXED

namespace FuzzFLAT
open Bag
-- 'b.Bag =? 'union['c.Bag, 'Bag1:Bag, 'c.Bag, 'Bag1:Bag] ;; 'Bag1:Bag =? 'a.Bag
def p5 : Problem Sys2 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨b, v_Bag1⟩, ⟨(union c (union v_Bag1 (union c v_Bag1))), a⟩)
def u5 : UnifierSet.{0, 0} (Bag) := []
theorem c5 : Unification.complete p5 u5 := by certify_comp
theorem s5 : Unification.sound p5 u5 := by certify_sound
end FuzzFLAT

namespace FuzzBOXED
open Bag Box
-- 'union['Bag1:Bag, 'a.Bag, 'box['k['a.Bag]], 'Bag1:Bag] =? 'union['Bag1:Bag, 'box['k['Bag1:Bag]]]
def p6 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union v_Bag1 (union a (union (box (k a)) v_Bag1))), (union v_Bag1 (box (k v_Bag1))))
def u6 : UnifierSet.{0, 0} (Bag) := []
theorem c6 : Unification.complete p6 u6 := by certify_comp
theorem s6 : Unification.sound p6 u6 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'w['z.Num]] =? 'Bag1:Bag ;; 'Bag1:Bag =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'w['z.Num]]
def p7 : Problem Sys2 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 (w 0)), v_Bag1⟩, ⟨v_Bag1, (union v_Bag1 (union v_Bag1 (union v_Bag1 (w 0))))⟩)
def u7 : UnifierSet.{0, 0} (Bag) := []
theorem c7 : Unification.complete p7 u7 := by certify_comp
theorem s7 : Unification.sound p7 u7 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'c['s['z.Num], 'z.Num], 'c['z.Num, 's['z.Num]]] =? 'union['Bag1:Bag, 'w['z.Num]]
def p8 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union v_Bag1 (union (c (0 + 1) 0) (c 0 (0 + 1)))), (union v_Bag1 (w 0)))
def u8 : UnifierSet.{0, 0} (Bag) := []
theorem c8 : Unification.complete p8 u8 := by certify_comp
theorem s8 : Unification.sound p8 u8 := by certify_sound
end FuzzNUMS

namespace FuzzTWO
open Proc Choice
-- 'par['stop.Proc, 'stop.Proc, 'choice['Choice1:Choice]] =? 'Proc2:Proc ;; 'par['stop.Proc, 'Proc2:Proc, 'Proc2:Proc] =? 'par['choice['plus['Choice1:Choice, 'Choice1:Choice]], 'stop.Proc, 'stop.Proc, 'stop.Proc]
def p9 : Problem Sys2 (Choice × Proc) := .bind fun ((v_Choice1, v_Proc2) : Choice × Proc) => (⟨(par stop (par stop (choice v_Choice1))), (par stop (par v_Proc2 v_Proc2))⟩, ⟨v_Proc2, (par (choice (plus v_Choice1 v_Choice1)) (par stop (par stop stop)))⟩)
def u9 : UnifierSet.{0, 0} (Choice × Proc) := []
theorem c9 : Unification.complete p9 u9 := by certify_comp
theorem s9 : Unification.sound p9 u9 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'union['Bag1:Bag, 'Bag1:Bag, 'b.Bag, 'a.Bag] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag] ;; 'b.Bag =? 'union['c.Bag, 'Bag1:Bag, 'Bag1:Bag] ;; 'c.Bag =? 'b.Bag
def p10 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 (union v_Bag1 (union b a))), b, c⟩, ⟨(union v_Bag1 (union v_Bag1 v_Bag1)), (union c (union v_Bag1 v_Bag1)), b⟩)
def u10 : UnifierSet.{0, 0} (Bag) := []
theorem c10 : Unification.complete p10 u10 := by certify_comp
theorem s10 : Unification.sound p10 u10 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'union['cell['union['Sol1:Sol, 'cell['Sol2:Sol]]], 'tok.Sol, 'tok.Sol, 'Sol2:Sol] =? 'union['tok.Sol, 'cell['union['tok.Sol, 'tok.Sol]], 'cell['Sol1:Sol]]
def p11 : Problem Sol (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => ((union (cell (union v_Sol1 (cell v_Sol2))) (union tok (union tok v_Sol2))), (union tok (union (cell (union tok tok)) (cell v_Sol1))))
def u11 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c11 : Unification.complete p11 u11 := by certify_comp
theorem s11 : Unification.sound p11 u11 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'union['Bag1:Bag, 'c['Num2:Num, 'z.Num], 'w['s['Num3:Num]], 'c['z.Num, 's['Num2:Num]]] ;; 'union['w['z.Num], 'Bag1:Bag, 'w['z.Num], 'Bag1:Bag] =? 'union['Bag1:Bag, 'w['Num1:Num], 'Bag1:Bag]
def p12 : Problem Sys2 (Bag × Nat × Nat × Nat) := .bind fun ((v_Bag1, v_Num1, v_Num2, v_Num3) : Bag × Nat × Nat × Nat) => (⟨v_Bag1, (union (w 0) (union v_Bag1 (union (w 0) v_Bag1)))⟩, ⟨(union v_Bag1 (union (c v_Num2 0) (union (w (v_Num3 + 1)) (c 0 (v_Num2 + 1))))), (union v_Bag1 (union (w v_Num1) v_Bag1))⟩)
def u12 : UnifierSet.{0, 0} (Bag × Nat × Nat × Nat) := []
theorem c12 : Unification.complete p12 u12 := by certify_comp
theorem s12 : Unification.sound p12 u12 := by certify_sound
end FuzzNUMS

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'Proc1:Proc ;; 'stop.Proc =? 'par['choice['tau.Choice], 'Proc2:Proc] ;; 'par['Proc1:Proc, 'Proc1:Proc, 'Proc1:Proc] =? 'stop.Proc
def p13 : Problem Sys3 (Proc × Proc) := .bind fun ((v_Proc1, v_Proc2) : Proc × Proc) => (⟨v_Proc1, stop, (par v_Proc1 (par v_Proc1 v_Proc1))⟩, ⟨v_Proc1, (par (choice tau) v_Proc2), stop⟩)
def u13 : UnifierSet.{0, 0} (Proc × Proc) := []
theorem c13 : Unification.complete p13 u13 := by certify_comp
theorem s13 : Unification.sound p13 u13 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'union['Bag2:Bag, 'b.Bag, 'Bag3:Bag] =? 'union['b.Bag, 'Bag2:Bag]
def p14 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag2, v_Bag3) : Bag × Bag) => ((union v_Bag2 (union b v_Bag3)), (union b v_Bag2))
def u14 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => (v_y0, empty)]
theorem c14 : Unification.complete p14 u14 := by certify_comp
theorem s14 : Unification.sound p14 u14 := by certify_sound
end FuzzFLAT

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'tok.Sol, 'cell['union['tok.Sol, 'tok.Sol, 'cell['tok.Sol]]], 'tok.Sol] =? 'union['cell['union['tok.Sol, 'cell['Sol2:Sol], 'cell['Sol1:Sol]]], 'tok.Sol] ;; 'union['Sol2:Sol, 'Sol2:Sol, 'cell['union['tok.Sol, 'Sol1:Sol, 'cell['Sol2:Sol]]]] =? 'union['tok.Sol, 'cell['Sol1:Sol], 'Sol1:Sol] ;; 'Sol1:Sol =? 'union['Sol1:Sol, 'Sol1:Sol, 'Sol1:Sol, 'cell['union['tok.Sol, 'Sol2:Sol]]]
def p15 : Problem Sys3 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union tok (union tok (union (cell (union tok (union tok (cell tok)))) tok))), (union v_Sol2 (union v_Sol2 (cell (union tok (union v_Sol1 (cell v_Sol2)))))), v_Sol1⟩, ⟨(union (cell (union tok (union (cell v_Sol2) (cell v_Sol1)))) tok), (union tok (union (cell v_Sol1) v_Sol1)), (union v_Sol1 (union v_Sol1 (union v_Sol1 (cell (union tok v_Sol2)))))⟩)
def u15 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c15 : Unification.complete p15 u15 := by certify_comp
theorem s15 : Unification.sound p15 u15 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'par['choice['plus['Choice2:Choice, 'Choice2:Choice, 'tau.Choice, 'tau.Choice]], 'choice['plus['tau.Choice, 'Choice2:Choice, 'pre['stop.Proc], 'pre['stop.Proc]]], 'stop.Proc] =? 'par['stop.Proc, 'stop.Proc]
def p16 : Problem Proc (Choice) := .bind fun (v_Choice2 : Choice) => ((par (choice (plus v_Choice2 (plus v_Choice2 (plus tau tau)))) (par (choice (plus tau (plus v_Choice2 (plus (pre stop) (pre stop))))) stop)), (par stop stop))
def u16 : UnifierSet.{0, 0} (Choice) := []
theorem c16 : Unification.complete p16 u16 := by certify_comp
theorem s16 : Unification.sound p16 u16 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'union['Bag2:Bag, 'Bag3:Bag, 'b.Bag] =? 'union['Bag2:Bag, 'a.Bag, 'Bag1:Bag]
def p17 : Problem Bag (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => ((union v_Bag2 (union v_Bag3 b)), (union v_Bag2 (union a v_Bag1)))
def u17 : UnifierSet.{0, 0} (Bag × Bag × Bag) := [.bind fun ((v_y0, v_y1) : Bag × Bag) => ((union b v_y1), v_y0, (union a v_y1))]
theorem c17 : Unification.complete p17 u17 := by certify_comp
theorem s17 : Unification.sound p17 u17 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['w['z.Num], 'Bag1:Bag] =? 'union['w['z.Num], 'c['z.Num, 'z.Num], 'Bag2:Bag, 'w['z.Num]] ;; 'Bag2:Bag =? 'Bag2:Bag
def p18 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union (w 0) v_Bag1), v_Bag2⟩, ⟨(union (w 0) (union (c 0 0) (union v_Bag2 (w 0)))), v_Bag2⟩)
def u18 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => ((union (c 0 0) (union (w 0) v_y0)), v_y0)]
theorem c18 : Unification.complete p18 u18 := by certify_comp
theorem s18 : Unification.sound p18 u18 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'union['Bag1:Bag, 'Bag1:Bag] =? 'union['box['k['Bag1:Bag]], 'Bag1:Bag, 'Bag1:Bag]
def p19 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union v_Bag1 v_Bag1), (union (box (k v_Bag1)) (union v_Bag1 v_Bag1)))
def u19 : UnifierSet.{0, 0} (Bag) := []
theorem c19 : Unification.complete p19 u19 := by certify_comp
theorem s19 : Unification.sound p19 u19 := by certify_sound
end FuzzBOXED

namespace FuzzTWO
open Proc Choice
-- 'par['stop.Proc, 'Proc1:Proc, 'choice['Choice2:Choice]] =? 'stop.Proc ;; 'par['stop.Proc, 'Proc2:Proc, 'choice['plus['tau.Choice, 'tau.Choice]]] =? 'par['choice['plus['Choice1:Choice, 'tau.Choice, 'tau.Choice]], 'Proc1:Proc, 'Proc2:Proc] ;; 'par['Proc1:Proc, 'stop.Proc, 'Proc2:Proc, 'choice['tau.Choice]] =? 'Proc1:Proc
def p20 : Problem Sys3 (Choice × Choice × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1, v_Proc2) : Choice × Choice × Proc × Proc) => (⟨(par stop (par v_Proc1 (choice v_Choice2))), (par stop (par v_Proc2 (choice (plus tau tau)))), (par v_Proc1 (par stop (par v_Proc2 (choice tau))))⟩, ⟨stop, (par (choice (plus v_Choice1 (plus tau tau))) (par v_Proc1 v_Proc2)), v_Proc1⟩)
def u20 : UnifierSet.{0, 0} (Choice × Choice × Proc × Proc) := []
theorem c20 : Unification.complete p20 u20 := by certify_comp
theorem s20 : Unification.sound p20 u20 := by certify_sound
end FuzzTWO

namespace FuzzTWO
open Proc Choice
-- 'Proc2:Proc =? 'par['Proc2:Proc, 'Proc3:Proc]
def p21 : Problem Proc (Proc × Proc) := .bind fun ((v_Proc2, v_Proc3) : Proc × Proc) => (v_Proc2, (par v_Proc2 v_Proc3))
def u21 : UnifierSet.{0, 0} (Proc × Proc) := [.bind fun (v_y0 : Proc) => (v_y0, nil)]
theorem c21 : Unification.complete p21 u21 := by certify_comp
theorem s21 : Unification.sound p21 u21 := by certify_sound
end FuzzTWO

namespace FuzzFLAT
open Bag
-- 'Bag2:Bag =? 'union['Bag1:Bag, 'b.Bag]
def p22 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (v_Bag2, (union v_Bag1 b))
def u22 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => (v_y0, (union b v_y0))]
theorem c22 : Unification.complete p22 u22 := by certify_comp
theorem s22 : Unification.sound p22 u22 := by certify_sound
end FuzzFLAT

namespace FuzzBOXED
open Bag Box
-- 'a.Bag =? 'union['Bag1:Bag, 'box['Box1:Box], 'a.Bag] ;; 'a.Bag =? 'union['Bag1:Bag, 'box['Box1:Box], 'Bag1:Bag]
def p23 : Problem Sys2 (Bag × Box) := .bind fun ((v_Bag1, v_Box1) : Bag × Box) => (⟨a, a⟩, ⟨(union v_Bag1 (union (box v_Box1) a)), (union v_Bag1 (union (box v_Box1) v_Bag1))⟩)
def u23 : UnifierSet.{0, 0} (Bag × Box) := []
theorem c23 : Unification.complete p23 u23 := by certify_comp
theorem s23 : Unification.sound p23 u23 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'union['w['s['z.Num]], 'Bag2:Bag, 'w['z.Num], 'c['z.Num, 'z.Num]] =? 'Bag1:Bag ;; 'union['Bag2:Bag, 'Bag1:Bag] =? 'union['w['z.Num], 'c['z.Num, 's['z.Num]], 'Bag1:Bag, 'c['z.Num, 'z.Num]]
def p24 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union (w (0 + 1)) (union v_Bag2 (union (w 0) (c 0 0)))), (union v_Bag2 v_Bag1)⟩, ⟨v_Bag1, (union (w 0) (union (c 0 (0 + 1)) (union v_Bag1 (c 0 0))))⟩)
def u24 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (_ : Unit) => ((union (c 0 (0 + 1)) (union (c 0 0) (union (c 0 0) (union (w (0 + 1)) (union (w 0) (w 0)))))), (union (c 0 (0 + 1)) (union (c 0 0) (w 0))))]
theorem c24 : Unification.complete p24 u24 := by certify_comp
theorem s24 : Unification.sound p24 u24 := by certify_sound
end FuzzNUMS

namespace FuzzTWO
open Proc Choice
-- 'par['Proc1:Proc, 'Proc2:Proc] =? 'Proc3:Proc ;; 'par['choice['plus['tau.Choice, 'Choice1:Choice, 'tau.Choice]], 'choice['Choice1:Choice]] =? 'par['choice['plus['Choice1:Choice, 'Choice1:Choice]], 'Proc3:Proc, 'choice['plus['pre['stop.Proc], 'Choice1:Choice, 'tau.Choice]]] ;; 'par['Proc1:Proc, 'stop.Proc, 'choice['Choice1:Choice]] =? 'par['Proc3:Proc, 'Proc1:Proc]
def p25 : Problem Sys3 (Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Proc1, v_Proc2, v_Proc3) : Choice × Proc × Proc × Proc) => (⟨(par v_Proc1 v_Proc2), (par (choice (plus tau (plus v_Choice1 tau))) (choice v_Choice1)), (par v_Proc1 (par stop (choice v_Choice1)))⟩, ⟨v_Proc3, (par (choice (plus v_Choice1 v_Choice1)) (par v_Proc3 (choice (plus (pre stop) (plus v_Choice1 tau))))), (par v_Proc3 v_Proc1)⟩)
def u25 : UnifierSet.{0, 0} (Choice × Proc × Proc × Proc) := []
theorem c25 : Unification.complete p25 u25 := by certify_comp
theorem s25 : Unification.sound p25 u25 := by certify_sound
end FuzzTWO

namespace FuzzCHAM
open Sol
-- 'Sol3:Sol =? 'union['cell['tok.Sol], 'cell['tok.Sol], 'tok.Sol] ;; 'union['cell['union['cell['Sol2:Sol], 'cell['tok.Sol], 'Sol2:Sol, 'cell['Sol2:Sol]]], 'Sol3:Sol, 'Sol3:Sol, 'tok.Sol] =? 'union['tok.Sol, 'Sol1:Sol, 'tok.Sol] ;; 'union['Sol3:Sol, 'cell['union['Sol1:Sol, 'cell['Sol1:Sol], 'cell['tok.Sol]]], 'tok.Sol] =? 'tok.Sol
def p26 : Problem Sys3 (Sol × Sol × Sol) := .bind fun ((v_Sol1, v_Sol2, v_Sol3) : Sol × Sol × Sol) => (⟨v_Sol3, (union (cell (union (cell v_Sol2) (union (cell tok) (union v_Sol2 (cell v_Sol2))))) (union v_Sol3 (union v_Sol3 tok))), (union v_Sol3 (union (cell (union v_Sol1 (union (cell v_Sol1) (cell tok)))) tok))⟩, ⟨(union (cell tok) (union (cell tok) tok)), (union tok (union v_Sol1 tok)), tok⟩)
def u26 : UnifierSet.{0, 0} (Sol × Sol × Sol) := []
theorem c26 : Unification.complete p26 u26 := by certify_comp
theorem s26 : Unification.sound p26 u26 := by certify_sound
end FuzzCHAM

namespace FuzzFLAT
open Bag
-- 'union['Bag1:Bag, 'c.Bag, 'b.Bag] =? 'Bag1:Bag
def p27 : Problem Bag (Bag) := .bind fun (v_Bag1 : Bag) => ((union v_Bag1 (union c b)), v_Bag1)
def u27 : UnifierSet.{0, 0} (Bag) := []
theorem c27 : Unification.complete p27 u27 := by certify_comp
theorem s27 : Unification.sound p27 u27 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'union['w['z.Num], 'Bag1:Bag, 'w['Num1:Num]] ;; 'Bag1:Bag =? 'union['c['Num1:Num, 'Num1:Num], 'w['z.Num], 'Bag1:Bag]
def p28 : Problem Sys2 (Bag × Nat) := .bind fun ((v_Bag1, v_Num1) : Bag × Nat) => (⟨v_Bag1, v_Bag1⟩, ⟨(union (w 0) (union v_Bag1 (w v_Num1))), (union (c v_Num1 v_Num1) (union (w 0) v_Bag1))⟩)
def u28 : UnifierSet.{0, 0} (Bag × Nat) := []
theorem c28 : Unification.complete p28 u28 := by certify_comp
theorem s28 : Unification.sound p28 u28 := by certify_sound
end FuzzNUMS

namespace FuzzNUMS
open Bag
-- 'union['Bag1:Bag, 'Bag2:Bag, 'c['z.Num, 'z.Num]] =? 'Bag2:Bag ;; 'Bag2:Bag =? 'union['w['z.Num], 'w['s['z.Num]], 'w['s['z.Num]]]
def p29 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union v_Bag1 (union v_Bag2 (c 0 0))), v_Bag2⟩, ⟨v_Bag2, (union (w 0) (union (w (0 + 1)) (w (0 + 1))))⟩)
def u29 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c29 : Unification.complete p29 u29 := by certify_comp
theorem s29 : Unification.sound p29 u29 := by certify_sound
end FuzzNUMS
