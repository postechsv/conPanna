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
structure Sys4 where
  p : Bag
  q : Bag
  r : Bag
  s : Bag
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
structure Sys4 where
  p : Sol
  q : Sol
  r : Sol
  s : Sol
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
structure Sys4 where
  p : Bag
  q : Bag
  r : Bag
  s : Bag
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
structure Sys4 where
  p : Proc
  q : Proc
  r : Proc
  s : Proc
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
structure Sys4 where
  p : Bag
  q : Bag
  r : Bag
  s : Bag
end FuzzNUMS

namespace FuzzCONF
namespace Ctor
mutual
inductive Bag where
  | none | p (n : Nat) | q (P : Pot) | bu (x y : Bag)
inductive Pot where
  | nil | m (n : Nat) | r (B : Bag) | su (x y : Pot)
end
end Ctor
attribute [assoc, comm, id Ctor.Bag.none] Ctor.Bag.bu
attribute [assoc, comm, id Ctor.Pot.nil] Ctor.Pot.su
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

namespace FuzzNUMS
open Bag
-- 'union['c['s['z.Num], 'z.Num], 'w['s['z.Num]], 'w['z.Num], 'Bag1:Bag, 'c['s['z.Num], 's['z.Num]], 'w['z.Num]] =? 'Bag3:Bag
def p40 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag3) : Bag × Bag) => ((union (c (0 + 1) 0) (union (w (0 + 1)) (union (w 0) (union v_Bag1 (union (c (0 + 1) (0 + 1)) (w 0)))))), v_Bag3)
def u40 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (v_y0 : Bag) => (v_y0, (union (c (0 + 1) (0 + 1)) (union (c (0 + 1) 0) (union (w (0 + 1)) (union (w 0) (union (w 0) v_y0))))))]
theorem c40 : Unification.complete p40 u40 := by certify_comp
theorem s40 : Unification.sound p40 u40 := by certify_sound
end FuzzNUMS

namespace FuzzBOXED
open Bag Box
-- 'union['box['k['Bag1:Bag]], 'Bag1:Bag, 'box['k['Bag1:Bag]], 'Bag1:Bag, 'Bag1:Bag, 'Bag2:Bag] =? 'a.Bag
def p41 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => ((union (box (k v_Bag1)) (union v_Bag1 (union (box (k v_Bag1)) (union v_Bag1 (union v_Bag1 v_Bag2))))), a)
def u41 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c41 : Unification.complete p41 u41 := by certify_comp
theorem s41 : Unification.sound p41 u41 := by certify_sound
end FuzzBOXED

namespace FuzzNUMS
open Bag
-- 'union['Bag2:Bag, 'Bag3:Bag, 'c['z.Num, 'z.Num], 'Bag1:Bag, 'Bag3:Bag, 'Bag3:Bag] =? 'Bag2:Bag
def p42 : Problem Bag (Bag × Bag × Bag) := .bind fun ((v_Bag1, v_Bag2, v_Bag3) : Bag × Bag × Bag) => ((union v_Bag2 (union v_Bag3 (union (c 0 0) (union v_Bag1 (union v_Bag3 v_Bag3))))), v_Bag2)
def u42 : UnifierSet.{0, 0} (Bag × Bag × Bag) := []
theorem c42 : Unification.complete p42 u42 := by certify_comp
theorem s42 : Unification.sound p42 u42 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['a.Bag, 'b.Bag, 'c.Bag, 'Bag2:Bag, 'a.Bag, 'c.Bag] =? 'union['a.Bag, 'Bag2:Bag, 'b.Bag] ;; 'union['Bag2:Bag, 'a.Bag, 'Bag1:Bag, 'c.Bag, 'Bag1:Bag] =? 'union['Bag2:Bag, 'Bag1:Bag, 'c.Bag, 'Bag2:Bag] ;; 'union['Bag1:Bag, 'a.Bag, 'a.Bag, 'a.Bag, 'c.Bag] =? 'union['b.Bag, 'a.Bag, 'a.Bag, 'Bag2:Bag] ;; 'union['Bag2:Bag, 'c.Bag, 'a.Bag, 'c.Bag, 'a.Bag, 'c.Bag] =? 'union['Bag2:Bag, 'Bag2:Bag]
def p43 : Problem Sys4 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union a (union b (union c (union v_Bag2 (union a c))))), (union v_Bag2 (union a (union v_Bag1 (union c v_Bag1)))), (union v_Bag1 (union a (union a (union a c)))), (union v_Bag2 (union c (union a (union c (union a c)))))⟩, ⟨(union a (union v_Bag2 b)), (union v_Bag2 (union v_Bag1 (union c v_Bag2))), (union b (union a (union a v_Bag2))), (union v_Bag2 v_Bag2)⟩)
def u43 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c43 : Unification.complete p43 u43 := by certify_comp
theorem s43 : Unification.sound p43 u43 := by certify_sound
end FuzzFLAT

namespace FuzzBOXED
open Bag Box
-- 'union['a.Bag, 'box['k['union['Bag1:Bag, 'box['Box2:Box]]]], 'box['k['union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag]]], 'a.Bag, 'box['k['union['a.Bag, 'Bag1:Bag, 'a.Bag, 'a.Bag, 'a.Bag, 'Bag1:Bag]]], 'box['k['union['Bag1:Bag, 'Bag1:Bag, 'a.Bag, 'a.Bag, 'Bag1:Bag]]]] =? 'union['Bag1:Bag, 'Bag1:Bag, 'a.Bag, 'a.Bag, 'Bag1:Bag] ;; 'union['a.Bag, 'Bag1:Bag, 'a.Bag] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'box['k['Bag1:Bag]]] ;; 'a.Bag =? 'union['Bag1:Bag, 'box['k['Bag1:Bag]], 'a.Bag, 'a.Bag, 'a.Bag, 'a.Bag]
def p44 : Problem Sys3 (Bag × Box) := .bind fun ((v_Bag1, v_Box2) : Bag × Box) => (⟨(union a (union (box (k (union v_Bag1 (box v_Box2)))) (union (box (k (union v_Bag1 (union v_Bag1 v_Bag1)))) (union a (union (box (k (union a (union v_Bag1 (union a (union a (union a v_Bag1))))))) (box (k (union v_Bag1 (union v_Bag1 (union a (union a v_Bag1))))))))))), (union a (union v_Bag1 a)), a⟩, ⟨(union v_Bag1 (union v_Bag1 (union a (union a v_Bag1)))), (union v_Bag1 (union v_Bag1 (union v_Bag1 (union v_Bag1 (box (k v_Bag1)))))), (union v_Bag1 (union (box (k v_Bag1)) (union a (union a (union a a)))))⟩)
def u44 : UnifierSet.{0, 0} (Bag × Box) := []
theorem c44 : Unification.complete p44 u44 := by certify_comp
theorem s44 : Unification.sound p44 u44 := by certify_sound
end FuzzBOXED

namespace FuzzCONF
open Conf Bag Pot
-- 'Conf3:Conf =? 'conf['bu['Bag2:Bag, 'Bag3:Bag, 'Bag2:Bag, 'q['su['m['z.Num], 'm['Num2:Num]]], 'p['s['Num2:Num]], 'p['z.Num]], 'su['m['s['Num1:Num]], 'r['Bag1:Bag], 'm['s['Num1:Num]]], 's['z.Num]] ;; 'conf['bu['Bag3:Bag, 'q['su['r['Bag2:Bag], 'm['Num1:Num], 'm['z.Num], 'r['Bag2:Bag], 'r['Bag1:Bag]]], 'q['Pot1:Pot], 'Bag3:Bag, 'Bag3:Bag], 'su['r['bu['p['z.Num], 'Bag1:Bag, 'q['Pot2:Pot]]], 'Pot2:Pot, 'Pot1:Pot, 'r['bu['p['z.Num], 'p['Num1:Num]]], 'Pot1:Pot, 'Pot2:Pot], 'z.Num] =? 'conf['bu['Bag2:Bag, 'q['su['r['Bag2:Bag], 'Pot1:Pot, 'Pot2:Pot, 'r['Bag3:Bag]]], 'q['su['r['Bag1:Bag], 'Pot2:Pot, 'Pot1:Pot, 'm['z.Num], 'Pot1:Pot]], 'p['s['Num1:Num]], 'p['Num2:Num], 'p['z.Num]], 'su['r['bu['p['Num2:Num], 'Bag3:Bag]], 'r['Bag3:Bag]], 'z.Num]
def p45 : Problem Sys2 (Bag × Bag × Bag × Conf × Nat × Nat × Pot × Pot) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Conf3, v_Num1, v_Num2, v_Pot1, v_Pot2) : Bag × Bag × Bag × Conf × Nat × Nat × Pot × Pot) => (⟨v_Conf3, (conf (bu v_Bag3 (bu (q (su (r v_Bag2) (su (m v_Num1) (su (m 0) (su (r v_Bag2) (r v_Bag1)))))) (bu (q v_Pot1) (bu v_Bag3 v_Bag3)))) (su (r (bu (p 0) (bu v_Bag1 (q v_Pot2)))) (su v_Pot2 (su v_Pot1 (su (r (bu (p 0) (p v_Num1))) (su v_Pot1 v_Pot2))))) 0)⟩, ⟨(conf (bu v_Bag2 (bu v_Bag3 (bu v_Bag2 (bu (q (su (m 0) (m v_Num2))) (bu (p (v_Num2 + 1)) (p 0)))))) (su (m (v_Num1 + 1)) (su (r v_Bag1) (m (v_Num1 + 1)))) (0 + 1)), (conf (bu v_Bag2 (bu (q (su (r v_Bag2) (su v_Pot1 (su v_Pot2 (r v_Bag3))))) (bu (q (su (r v_Bag1) (su v_Pot2 (su v_Pot1 (su (m 0) v_Pot1))))) (bu (p (v_Num1 + 1)) (bu (p v_Num2) (p 0)))))) (su (r (bu (p v_Num2) v_Bag3)) (r v_Bag3)) 0)⟩)
def u45 : UnifierSet.{0, 0} (Bag × Bag × Bag × Conf × Nat × Nat × Pot × Pot) := []
theorem c45 : Unification.complete p45 u45 := by certify_comp
theorem s45 : Unification.sound p45 u45 := by certify_sound
end FuzzCONF

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['bu['q['Pot1:Pot], 'q['Pot1:Pot], 'q['Pot1:Pot], 'p['z.Num], 'p['z.Num]], 'su['r['Bag1:Bag], 'r['Bag1:Bag]], 's['z.Num]] =? 'conf['Bag2:Bag, 'su['Pot1:Pot, 'Pot1:Pot, 'Pot1:Pot], 's['z.Num]] ;; 'conf['bu['q['Pot1:Pot], 'q['Pot1:Pot], 'p['z.Num], 'Bag2:Bag, 'p['z.Num]], 'su['m['z.Num], 'Pot1:Pot, 'r['Bag3:Bag], 'r['Bag1:Bag], 'r['Bag3:Bag], 'm['z.Num]], 'z.Num] =? 'conf['bu['q['Pot1:Pot], 'p['z.Num], 'q['Pot1:Pot], 'Bag1:Bag, 'Bag3:Bag], 'su['r['Bag2:Bag], 'Pot1:Pot, 'r['Bag3:Bag]], 'z.Num] ;; 'conf['bu['p['z.Num], 'Bag3:Bag, 'Bag3:Bag, 'Bag3:Bag], 'su['r['Bag1:Bag], 'Pot1:Pot], 's['z.Num]] =? 'conf['bu['p['z.Num], 'p['z.Num], 'p['z.Num], 'q['Pot1:Pot], 'q['Pot1:Pot]], 'su['r['Bag1:Bag], 'Pot1:Pot], 's['z.Num]] ;; 'conf['bu['p['z.Num], 'Bag1:Bag, 'Bag1:Bag], 'su['m['z.Num], 'r['Bag1:Bag], 'r['Bag3:Bag], 'Pot1:Pot, 'r['Bag2:Bag], 'Pot1:Pot], 'z.Num] =? 'conf['Bag3:Bag, 'su['m['z.Num], 'Pot1:Pot, 'Pot1:Pot, 'm['z.Num]], 's['z.Num]]
def p46 : Problem Sys4 (Bag × Bag × Bag × Pot) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Pot1) : Bag × Bag × Bag × Pot) => (⟨(conf (bu (q v_Pot1) (bu (q v_Pot1) (bu (q v_Pot1) (bu (p 0) (p 0))))) (su (r v_Bag1) (r v_Bag1)) (0 + 1)), (conf (bu (q v_Pot1) (bu (q v_Pot1) (bu (p 0) (bu v_Bag2 (p 0))))) (su (m 0) (su v_Pot1 (su (r v_Bag3) (su (r v_Bag1) (su (r v_Bag3) (m 0)))))) 0), (conf (bu (p 0) (bu v_Bag3 (bu v_Bag3 v_Bag3))) (su (r v_Bag1) v_Pot1) (0 + 1)), (conf (bu (p 0) (bu v_Bag1 v_Bag1)) (su (m 0) (su (r v_Bag1) (su (r v_Bag3) (su v_Pot1 (su (r v_Bag2) v_Pot1))))) 0)⟩, ⟨(conf v_Bag2 (su v_Pot1 (su v_Pot1 v_Pot1)) (0 + 1)), (conf (bu (q v_Pot1) (bu (p 0) (bu (q v_Pot1) (bu v_Bag1 v_Bag3)))) (su (r v_Bag2) (su v_Pot1 (r v_Bag3))) 0), (conf (bu (p 0) (bu (p 0) (bu (p 0) (bu (q v_Pot1) (q v_Pot1))))) (su (r v_Bag1) v_Pot1) (0 + 1)), (conf v_Bag3 (su (m 0) (su v_Pot1 (su v_Pot1 (m 0)))) (0 + 1))⟩)
def u46 : UnifierSet.{0, 0} (Bag × Bag × Bag × Pot) := []
theorem c46 : Unification.complete p46 u46 := by certify_comp
theorem s46 : Unification.sound p46 u46 := by certify_sound
end FuzzCONF

namespace FuzzBOXED
open Bag Box
-- 'union['a.Bag, 'box['k['Bag1:Bag]]] =? 'union['box['k['Bag2:Bag]], 'Bag2:Bag, 'box['k['a.Bag]], 'box['k['Bag1:Bag]], 'a.Bag] ;; 'union['Bag2:Bag, 'box['k['Bag1:Bag]], 'Bag2:Bag, 'Bag1:Bag, 'box['k['Bag1:Bag]]] =? 'Bag1:Bag ;; 'union['a.Bag, 'Bag1:Bag, 'box['k['a.Bag]], 'box['k['a.Bag]]] =? 'union['box['k['a.Bag]], 'box['k['a.Bag]]] ;; 'union['Bag2:Bag, 'box['k['Bag1:Bag]], 'a.Bag, 'Bag2:Bag] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag]
def p47 : Problem Sys4 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union a (box (k v_Bag1))), (union v_Bag2 (union (box (k v_Bag1)) (union v_Bag2 (union v_Bag1 (box (k v_Bag1)))))), (union a (union v_Bag1 (union (box (k a)) (box (k a))))), (union v_Bag2 (union (box (k v_Bag1)) (union a v_Bag2)))⟩, ⟨(union (box (k v_Bag2)) (union v_Bag2 (union (box (k a)) (union (box (k v_Bag1)) a)))), v_Bag1, (union (box (k a)) (box (k a))), (union v_Bag1 (union v_Bag1 (union v_Bag1 v_Bag1)))⟩)
def u47 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c47 : Unification.complete p47 u47 := by certify_comp
theorem s47 : Unification.sound p47 u47 := by certify_sound
end FuzzBOXED

namespace FuzzTWO
open Proc Choice
-- 'par['Proc1:Proc, 'Proc2:Proc, 'choice['plus['tau.Choice, 'Choice1:Choice, 'tau.Choice, 'Choice1:Choice, 'Choice1:Choice]]] =? 'par['Proc1:Proc, 'stop.Proc, 'Proc3:Proc, 'Proc1:Proc, 'Proc2:Proc]
def p48 : Problem Proc (Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Proc1, v_Proc2, v_Proc3) : Choice × Proc × Proc × Proc) => ((par v_Proc1 (par v_Proc2 (choice (plus tau (plus v_Choice1 (plus tau (plus v_Choice1 v_Choice1))))))), (par v_Proc1 (par stop (par v_Proc3 (par v_Proc1 v_Proc2)))))
def u48 : UnifierSet.{0, 0} (Choice × Proc × Proc × Proc) := []
theorem c48 : Unification.complete p48 u48 := by certify_comp
theorem s48 : Unification.sound p48 u48 := by certify_sound
end FuzzTWO

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['Bag2:Bag, 'su['Pot2:Pot, 'm['z.Num]], 's['z.Num]] =? 'conf['bu['q['Pot2:Pot], 'p['z.Num], 'p['Num1:Num], 'q['Pot1:Pot]], 'su['r['Bag1:Bag], 'r['Bag1:Bag], 'm['Num1:Num]], 's['Num1:Num]] ;; 'Conf3:Conf =? 'conf['bu['Bag2:Bag, 'p['Num1:Num], 'Bag1:Bag, 'Bag2:Bag, 'q['Pot2:Pot], 'q['Pot2:Pot]], 'Pot2:Pot, 's['Num2:Num]]
def p49 : Problem Sys2 (Bag × Bag × Conf × Nat × Nat × Pot × Pot) := .bind fun ((v_Bag1, v_Bag2, v_Conf3, v_Num1, v_Num2, v_Pot1, v_Pot2) : Bag × Bag × Conf × Nat × Nat × Pot × Pot) => (⟨(conf v_Bag2 (su v_Pot2 (m 0)) (0 + 1)), v_Conf3⟩, ⟨(conf (bu (q v_Pot2) (bu (p 0) (bu (p v_Num1) (q v_Pot1)))) (su (r v_Bag1) (su (r v_Bag1) (m v_Num1))) (v_Num1 + 1)), (conf (bu v_Bag2 (bu (p v_Num1) (bu v_Bag1 (bu v_Bag2 (bu (q v_Pot2) (q v_Pot2)))))) v_Pot2 (v_Num2 + 1))⟩)
def u49 : UnifierSet.{0, 0} (Bag × Bag × Conf × Nat × Nat × Pot × Pot) := [.bind fun ((v_y0, v_y1, v_y2) : Bag × Nat × Pot) => (v_y0, (bu (p 0) (bu (p 0) (bu (q (su (r v_y0) (r v_y0))) (q v_y2)))), (conf (bu (p 0) (bu (p 0) (bu (p 0) (bu (p 0) (bu (p 0) (bu (q (su (r v_y0) (r v_y0))) (bu (q (su (r v_y0) (r v_y0))) (bu (q (su (r v_y0) (r v_y0))) (bu (q (su (r v_y0) (r v_y0))) (bu (q v_y2) (bu (q v_y2) v_y0))))))))))) (su (r v_y0) (r v_y0)) (v_y1 + 1)), 0, v_y1, v_y2, (su (r v_y0) (r v_y0)))]
theorem c49 : Unification.complete p49 u49 := by certify_comp
theorem s49 : Unification.sound p49 u49 := by certify_sound
end FuzzCONF

