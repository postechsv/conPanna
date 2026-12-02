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

namespace FuzzBOXED
open Bag Box
-- 'union['box['k['a.Bag]], 'a.Bag, 'box['k['Bag1:Bag]], 'a.Bag, 'box['k['a.Bag]]] =? 'Bag1:Bag ;; 'union['Bag1:Bag, 'box['Box2:Box], 'box['k['union['Bag1:Bag, 'box['Box1:Box], 'a.Bag, 'Bag1:Bag]]], 'a.Bag] =? 'union['a.Bag, 'Bag1:Bag, 'box['k['union['box['Box2:Box], 'a.Bag, 'Bag1:Bag, 'a.Bag, 'Bag1:Bag, 'Bag1:Bag]]]] ;; 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'a.Bag
def p0 : Problem Sys3 (Bag × Box × Box) := .bind fun ((v_Bag1, v_Box1, v_Box2) : Bag × Box × Box) => (⟨(union (box (k a)) (union a (union (box (k v_Bag1)) (union a (box (k a)))))), (union v_Bag1 (union (box v_Box2) (union (box (k (union v_Bag1 (union (box v_Box1) (union a v_Bag1))))) a))), (union v_Bag1 (union v_Bag1 (union v_Bag1 (union v_Bag1 (union v_Bag1 v_Bag1)))))⟩, ⟨v_Bag1, (union a (union v_Bag1 (box (k (union (box v_Box2) (union a (union v_Bag1 (union a (union v_Bag1 v_Bag1))))))))), a⟩)
def u0 : UnifierSet.{0, 0} (Bag × Box × Box) := []
theorem c0 : Unification.complete p0 u0 := by certify_comp
theorem s0 : Unification.sound p0 u0 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'Bag2:Bag =? 'union['w['s['z.Num]], 'Bag2:Bag]
def p1 : Problem Bag (Bag) := .bind fun (v_Bag2 : Bag) => (v_Bag2, (union (w (0 + 1)) v_Bag2))
def u1 : UnifierSet.{0, 0} (Bag) := []
theorem c1 : Unification.complete p1 u1 := by certify_comp
theorem s1 : Unification.sound p1 u1 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['Bag3:Bag, 'c.Bag, 'c.Bag, 'Bag2:Bag, 'Bag1:Bag, 'b.Bag] =? 'union['b.Bag, 'a.Bag, 'a.Bag, 'c.Bag] ;; 'union['Bag3:Bag, 'a.Bag] =? 'union['b.Bag, 'a.Bag, 'Bag2:Bag, 'Bag1:Bag]
def p2 : Problem Sys2 (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => (⟨(union v_Bag3 (union c (union c (union v_Bag2 (union v_Bag1 b))))), (union v_Bag3 a)⟩, ⟨(union b (union a (union a c))), (union b (union a (union v_Bag2 v_Bag1)))⟩)
def u2 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c2 : Unification.complete p2 u2 := by certify_comp
theorem s2 : Unification.sound p2 u2 := by certify_sound
end FuzzFLAT

namespace FuzzNUMS
open Bag
-- 'union['w['s['z.Num]], 'c['z.Num, 's['s['z.Num]]]] =? 'union['w['z.Num], 'c['s['s['z.Num]], 'z.Num], 'c['s['z.Num], 's['z.Num]]] ;; 'Bag1:Bag =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'c['s['z.Num], 'z.Num], 'Bag1:Bag] ;; 'union['c['z.Num, 's['s['z.Num]]], 'c['z.Num, 'z.Num], 'c['z.Num, 's['z.Num]]] =? 'union['Bag1:Bag, 'c['z.Num, 'z.Num], 'Bag1:Bag, 'Bag1:Bag, 'w['s['z.Num]], 'Bag1:Bag]
def p3 : Problem Sys3 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union (w (0 + 1)) (c 0 ((0 + 1) + 1))), v_Bag1, (union (c 0 ((0 + 1) + 1)) (union (c 0 0) (c 0 (0 + 1))))⟩, ⟨(union (w 0) (union (c ((0 + 1) + 1) 0) (c (0 + 1) (0 + 1)))), (union v_Bag1 (union v_Bag1 (union v_Bag1 (union (c (0 + 1) 0) v_Bag1)))), (union v_Bag1 (union (c 0 0) (union v_Bag1 (union v_Bag1 (union (w (0 + 1)) v_Bag1)))))⟩)
def u3 : UnifierSet.{0, 0} (Bag) := []
theorem c3 : Unification.complete p3 u3 := by certify_comp
theorem s3 : Unification.sound p3 u3 := by certify_sound
end FuzzNUMS

namespace FuzzTWO
open Proc Choice
-- 'par['choice['plus['Choice1:Choice, 'Choice1:Choice]], 'Proc1:Proc, 'stop.Proc] =? 'par['stop.Proc, 'stop.Proc, 'Proc1:Proc, 'stop.Proc] ;; 'par['Proc2:Proc, 'choice['plus['Choice1:Choice, 'tau.Choice]], 'stop.Proc, 'Proc3:Proc, 'Proc1:Proc] =? 'Proc2:Proc ;; 'par['choice['plus['pre['par['Proc1:Proc, 'stop.Proc, 'stop.Proc, 'choice['Choice1:Choice]]], 'pre['par['choice['Choice1:Choice], 'Proc2:Proc, 'choice['tau.Choice], 'Proc2:Proc, 'Proc1:Proc]], 'Choice1:Choice]], 'choice['plus['tau.Choice, 'tau.Choice, 'Choice1:Choice, 'pre['par['stop.Proc, 'Proc3:Proc, 'Proc3:Proc]], 'tau.Choice, 'Choice1:Choice]]] =? 'par['stop.Proc, 'Proc2:Proc, 'choice['plus['Choice1:Choice, 'pre['par['Proc3:Proc, 'choice['Choice1:Choice], 'Proc1:Proc, 'Proc2:Proc]], 'Choice1:Choice, 'Choice1:Choice]], 'Proc1:Proc] ;; 'par['choice['Choice1:Choice], 'choice['plus['Choice1:Choice, 'Choice1:Choice, 'pre['par['Proc1:Proc, 'choice['Choice1:Choice], 'stop.Proc]], 'Choice1:Choice]]] =? 'par['stop.Proc, 'Proc3:Proc, 'choice['plus['Choice1:Choice, 'pre['par['choice['Choice1:Choice], 'Proc2:Proc]], 'pre['par['choice['Choice1:Choice], 'choice['Choice1:Choice], 'Proc3:Proc, 'stop.Proc]], 'Choice1:Choice, 'Choice1:Choice]], 'Proc3:Proc, 'Proc3:Proc, 'Proc3:Proc]
def p4 : Problem Sys4 (Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Proc1, v_Proc2, v_Proc3) : Choice × Proc × Proc × Proc) => (⟨(par (choice (plus v_Choice1 v_Choice1)) (par v_Proc1 stop)), (par v_Proc2 (par (choice (plus v_Choice1 tau)) (par stop (par v_Proc3 v_Proc1)))), (par (choice (plus (pre (par v_Proc1 (par stop (par stop (choice v_Choice1))))) (plus (pre (par (choice v_Choice1) (par v_Proc2 (par (choice tau) (par v_Proc2 v_Proc1))))) v_Choice1))) (choice (plus tau (plus tau (plus v_Choice1 (plus (pre (par stop (par v_Proc3 v_Proc3))) (plus tau v_Choice1))))))), (par (choice v_Choice1) (choice (plus v_Choice1 (plus v_Choice1 (plus (pre (par v_Proc1 (par (choice v_Choice1) stop))) v_Choice1)))))⟩, ⟨(par stop (par stop (par v_Proc1 stop))), v_Proc2, (par stop (par v_Proc2 (par (choice (plus v_Choice1 (plus (pre (par v_Proc3 (par (choice v_Choice1) (par v_Proc1 v_Proc2)))) (plus v_Choice1 v_Choice1)))) v_Proc1))), (par stop (par v_Proc3 (par (choice (plus v_Choice1 (plus (pre (par (choice v_Choice1) v_Proc2)) (plus (pre (par (choice v_Choice1) (par (choice v_Choice1) (par v_Proc3 stop)))) (plus v_Choice1 v_Choice1))))) (par v_Proc3 (par v_Proc3 v_Proc3)))))⟩)
def u4 : UnifierSet.{0, 0} (Choice × Proc × Proc × Proc) := []
theorem c4 : Unification.complete p4 u4 := by certify_comp
theorem s4 : Unification.sound p4 u4 := by certify_sound
end FuzzTWO

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['Bag1:Bag, 'Pot1:Pot, 'z.Num] =? 'conf['bu['q['su['m['z.Num], 'm['z.Num], 'r['Bag2:Bag], 'r['Bag2:Bag], 'm['z.Num], 'r['Bag2:Bag]]], 'Bag2:Bag, 'q['su['Pot3:Pot, 'Pot2:Pot, 'Pot3:Pot, 'Pot1:Pot, 'Pot3:Pot]], 'q['su['m['z.Num], 'Pot3:Pot, 'r['Bag2:Bag], 'Pot2:Pot, 'Pot3:Pot, 'Pot3:Pot]], 'p['z.Num]], 'su['Pot1:Pot, 'r['Bag1:Bag], 'm['s['z.Num]], 'm['s['z.Num]], 'm['z.Num], 'm['z.Num]], 'z.Num] ;; 'conf['bu['p['z.Num], 'q['su['Pot3:Pot, 'r['Bag2:Bag]]], 'p['z.Num], 'p['s['z.Num]], 'Bag2:Bag, 'Bag2:Bag], 'su['Pot2:Pot, 'r['bu['Bag2:Bag, 'Bag1:Bag, 'p['z.Num], 'Bag1:Bag, 'q['Pot2:Pot], 'p['z.Num]]], 'm['s['z.Num]]], 'z.Num] =? 'conf['Bag1:Bag, 'Pot3:Pot, 's['z.Num]] ;; 'conf['bu['p['z.Num], 'Bag2:Bag, 'q['su['r['Bag2:Bag], 'Pot1:Pot, 'r['Bag2:Bag], 'r['Bag1:Bag]]]], 'su['r['bu['q['Pot3:Pot], 'Bag2:Bag, 'Bag1:Bag]], 'Pot1:Pot, 'm['z.Num], 'Pot1:Pot, 'r['bu['q['Pot1:Pot], 'q['Pot1:Pot], 'Bag2:Bag, 'p['z.Num], 'q['Pot3:Pot], 'Bag1:Bag]]], 'z.Num] =? 'conf['Bag2:Bag, 'su['r['bu['q['Pot1:Pot], 'Bag1:Bag, 'Bag2:Bag]], 'm['z.Num], 'm['z.Num], 'Pot1:Pot], 'z.Num]
def p5 : Problem Sys3 (Bag × Bag × Pot × Pot × Pot) := .bind fun ((v_Bag1, v_Bag2, v_Pot1, v_Pot2, v_Pot3) : Bag × Bag × Pot × Pot × Pot) => (⟨(conf v_Bag1 v_Pot1 0), (conf (bu (p 0) (bu (q (su v_Pot3 (r v_Bag2))) (bu (p 0) (bu (p (0 + 1)) (bu v_Bag2 v_Bag2))))) (su v_Pot2 (su (r (bu v_Bag2 (bu v_Bag1 (bu (p 0) (bu v_Bag1 (bu (q v_Pot2) (p 0))))))) (m (0 + 1)))) 0), (conf (bu (p 0) (bu v_Bag2 (q (su (r v_Bag2) (su v_Pot1 (su (r v_Bag2) (r v_Bag1))))))) (su (r (bu (q v_Pot3) (bu v_Bag2 v_Bag1))) (su v_Pot1 (su (m 0) (su v_Pot1 (r (bu (q v_Pot1) (bu (q v_Pot1) (bu v_Bag2 (bu (p 0) (bu (q v_Pot3) v_Bag1)))))))))) 0)⟩, ⟨(conf (bu (q (su (m 0) (su (m 0) (su (r v_Bag2) (su (r v_Bag2) (su (m 0) (r v_Bag2))))))) (bu v_Bag2 (bu (q (su v_Pot3 (su v_Pot2 (su v_Pot3 (su v_Pot1 v_Pot3))))) (bu (q (su (m 0) (su v_Pot3 (su (r v_Bag2) (su v_Pot2 (su v_Pot3 v_Pot3)))))) (p 0))))) (su v_Pot1 (su (r v_Bag1) (su (m (0 + 1)) (su (m (0 + 1)) (su (m 0) (m 0)))))) 0), (conf v_Bag1 v_Pot3 (0 + 1)), (conf v_Bag2 (su (r (bu (q v_Pot1) (bu v_Bag1 v_Bag2))) (su (m 0) (su (m 0) v_Pot1))) 0)⟩)
def u5 : UnifierSet.{0, 0} (Bag × Bag × Pot × Pot × Pot) := []
theorem c5 : Unification.complete p5 u5 := by certify_comp
theorem s5 : Unification.sound p5 u5 := by certify_sound
end FuzzCONF

namespace FuzzCHAM
open Sol
-- 'tok.Sol =? 'Sol1:Sol
def p6 : Problem Sol (Sol) := .bind fun (v_Sol1 : Sol) => (tok, v_Sol1)
def u6 : UnifierSet.{0, 0} (Sol) := [.bind fun (_ : Unit) => tok]
theorem c6 : Unification.complete p6 u6 := by certify_comp
theorem s6 : Unification.sound p6 u6 := by certify_sound
end FuzzCHAM

namespace FuzzCHAM
open Sol
-- 'union['Sol3:Sol, 'cell['tok.Sol], 'cell['union['Sol2:Sol, 'cell['Sol3:Sol]]]] =? 'Sol1:Sol ;; 'Sol2:Sol =? 'union['tok.Sol, 'Sol1:Sol, 'cell['tok.Sol], 'Sol2:Sol]
def p7 : Problem Sys2 (Sol × Sol × Sol) := .bind fun ((v_Sol1, v_Sol2, v_Sol3) : Sol × Sol × Sol) => (⟨(union v_Sol3 (union (cell tok) (cell (union v_Sol2 (cell v_Sol3))))), v_Sol2⟩, ⟨v_Sol1, (union tok (union v_Sol1 (union (cell tok) v_Sol2)))⟩)
def u7 : UnifierSet.{0, 0} (Sol × Sol × Sol) := []
theorem c7 : Unification.complete p7 u7 := by certify_comp
theorem s7 : Unification.sound p7 u7 := by certify_sound
end FuzzCHAM

namespace FuzzTWO
open Proc Choice
-- 'par['choice['plus['Choice2:Choice, 'tau.Choice, 'pre['Proc1:Proc], 'Choice2:Choice, 'tau.Choice]], 'Proc1:Proc] =? 'Proc1:Proc ;; 'Proc1:Proc =? 'par['choice['plus['Choice1:Choice, 'tau.Choice, 'Choice2:Choice]], 'Proc2:Proc, 'Proc2:Proc, 'Proc1:Proc, 'choice['plus['pre['Proc2:Proc], 'tau.Choice]]] ;; 'par['Proc1:Proc, 'Proc1:Proc, 'Proc2:Proc] =? 'Proc1:Proc
def p8 : Problem Sys3 (Choice × Choice × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1, v_Proc2) : Choice × Choice × Proc × Proc) => (⟨(par (choice (plus v_Choice2 (plus tau (plus (pre v_Proc1) (plus v_Choice2 tau))))) v_Proc1), v_Proc1, (par v_Proc1 (par v_Proc1 v_Proc2))⟩, ⟨v_Proc1, (par (choice (plus v_Choice1 (plus tau v_Choice2))) (par v_Proc2 (par v_Proc2 (par v_Proc1 (choice (plus (pre v_Proc2) tau)))))), v_Proc1⟩)
def u8 : UnifierSet.{0, 0} (Choice × Choice × Proc × Proc) := []
theorem c8 : Unification.complete p8 u8 := by certify_comp
theorem s8 : Unification.sound p8 u8 := by certify_sound
end FuzzTWO

namespace FuzzCHAM
open Sol
-- 'union['tok.Sol, 'tok.Sol, 'Sol1:Sol, 'cell['union['cell['union['Sol1:Sol, 'tok.Sol]], 'tok.Sol]], 'tok.Sol] =? 'union['tok.Sol, 'tok.Sol, 'Sol1:Sol, 'Sol1:Sol, 'tok.Sol] ;; 'union['cell['Sol1:Sol], 'Sol1:Sol, 'tok.Sol] =? 'union['Sol1:Sol, 'cell['Sol1:Sol]]
def p9 : Problem Sys2 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨(union tok (union tok (union v_Sol1 (union (cell (union (cell (union v_Sol1 tok)) tok)) tok)))), (union (cell v_Sol1) (union v_Sol1 tok))⟩, ⟨(union tok (union tok (union v_Sol1 (union v_Sol1 tok)))), (union v_Sol1 (cell v_Sol1))⟩)
def u9 : UnifierSet.{0, 0} (Sol) := []
theorem c9 : Unification.complete p9 u9 := by certify_comp
theorem s9 : Unification.sound p9 u9 := by certify_sound
end FuzzCHAM

