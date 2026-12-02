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

namespace FuzzTWO
open Proc Choice
-- 'par['choice['plus['Choice1:Choice, 'Choice1:Choice, 'pre['par['stop.Proc, 'stop.Proc, 'choice['Choice1:Choice], 'stop.Proc, 'Proc1:Proc, 'stop.Proc]], 'Choice1:Choice, 'Choice1:Choice, 'Choice1:Choice]], 'Proc3:Proc, 'Proc2:Proc, 'Proc2:Proc] =? 'par['Proc2:Proc, 'choice['plus['pre['par['stop.Proc, 'Proc1:Proc, 'stop.Proc, 'choice['Choice1:Choice]]], 'Choice1:Choice, 'pre['par['choice['Choice1:Choice], 'Proc2:Proc, 'Proc2:Proc, 'Proc1:Proc, 'choice['tau.Choice], 'Proc2:Proc]], 'pre['par['stop.Proc, 'Proc3:Proc, 'Proc3:Proc, 'Proc3:Proc]], 'pre['par['stop.Proc, 'choice['tau.Choice]]], 'Choice1:Choice]]] ;; 'par['Proc3:Proc, 'Proc2:Proc] =? 'par['choice['plus['pre['par['stop.Proc, 'choice['Choice1:Choice]]], 'Choice1:Choice, 'Choice1:Choice, 'pre['par['Proc3:Proc, 'choice['Choice1:Choice], 'Proc3:Proc, 'choice['Choice1:Choice], 'Proc1:Proc, 'choice['Choice1:Choice]]], 'Choice1:Choice, 'tau.Choice]], 'Proc3:Proc, 'stop.Proc, 'Proc1:Proc, 'stop.Proc, 'Proc1:Proc] ;; 'Proc3:Proc =? 'par['choice['plus['Choice1:Choice, 'Choice1:Choice, 'tau.Choice, 'tau.Choice, 'tau.Choice]], 'Proc1:Proc]
def p50 : Problem Sys3 (Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Proc1, v_Proc2, v_Proc3) : Choice × Proc × Proc × Proc) => (⟨(par (choice (plus v_Choice1 (plus v_Choice1 (plus (pre (par stop (par stop (par (choice v_Choice1) (par stop (par v_Proc1 stop)))))) (plus v_Choice1 (plus v_Choice1 v_Choice1)))))) (par v_Proc3 (par v_Proc2 v_Proc2))), (par v_Proc3 v_Proc2), v_Proc3⟩, ⟨(par v_Proc2 (choice (plus (pre (par stop (par v_Proc1 (par stop (choice v_Choice1))))) (plus v_Choice1 (plus (pre (par (choice v_Choice1) (par v_Proc2 (par v_Proc2 (par v_Proc1 (par (choice tau) v_Proc2)))))) (plus (pre (par stop (par v_Proc3 (par v_Proc3 v_Proc3)))) (plus (pre (par stop (choice tau))) v_Choice1))))))), (par (choice (plus (pre (par stop (choice v_Choice1))) (plus v_Choice1 (plus v_Choice1 (plus (pre (par v_Proc3 (par (choice v_Choice1) (par v_Proc3 (par (choice v_Choice1) (par v_Proc1 (choice v_Choice1))))))) (plus v_Choice1 tau)))))) (par v_Proc3 (par stop (par v_Proc1 (par stop v_Proc1))))), (par (choice (plus v_Choice1 (plus v_Choice1 (plus tau (plus tau tau))))) v_Proc1)⟩)
def u50 : UnifierSet.{0, 0} (Choice × Proc × Proc × Proc) := []
theorem c50 : Unification.complete p50 u50 := by certify_comp
theorem s50 : Unification.sound p50 u50 := by certify_sound
end FuzzTWO

namespace FuzzNUMS
open Bag
-- 'Bag1:Bag =? 'union['w['z.Num], 'c['z.Num, 's['Num1:Num]], 'Bag2:Bag, 'w['z.Num]] ;; 'union['Bag2:Bag, 'Bag2:Bag, 'w['Num1:Num], 'Bag1:Bag, 'c['s['Num3:Num], 's['Num2:Num]]] =? 'union['Bag1:Bag, 'c['Num3:Num, 's['z.Num]], 'Bag2:Bag, 'w['s['Num3:Num]], 'Bag1:Bag] ;; 'union['Bag2:Bag, 'Bag2:Bag] =? 'union['c['Num2:Num, 'Num2:Num], 'Bag2:Bag, 'w['Num2:Num], 'c['s['z.Num], 'Num2:Num], 'Bag2:Bag]
def p51 : Problem Sys3 (Bag × Bag × Nat × Nat × Nat) := .bind fun ((v_Bag1, v_Bag2, v_Num1, v_Num2, v_Num3) : Bag × Bag × Nat × Nat × Nat) => (⟨v_Bag1, (union v_Bag2 (union v_Bag2 (union (w v_Num1) (union v_Bag1 (c (v_Num3 + 1) (v_Num2 + 1)))))), (union v_Bag2 v_Bag2)⟩, ⟨(union (w 0) (union (c 0 (v_Num1 + 1)) (union v_Bag2 (w 0)))), (union v_Bag1 (union (c v_Num3 (0 + 1)) (union v_Bag2 (union (w (v_Num3 + 1)) v_Bag1)))), (union (c v_Num2 v_Num2) (union v_Bag2 (union (w v_Num2) (union (c (0 + 1) v_Num2) v_Bag2))))⟩)
def u51 : UnifierSet.{0, 0} (Bag × Bag × Nat × Nat × Nat) := []
theorem c51 : Unification.complete p51 u51 := by certify_comp
theorem s51 : Unification.sound p51 u51 := by certify_sound
end FuzzNUMS

namespace FuzzFLAT
open Bag
-- 'union['c.Bag, 'c.Bag] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag2:Bag, 'c.Bag, 'c.Bag]
def p52 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => ((union c c), (union v_Bag1 (union v_Bag1 (union v_Bag2 (union c c)))))
def u52 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (_ : Unit) => (empty, empty)]
theorem c52 : Unification.complete p52 u52 := by certify_comp
theorem s52 : Unification.sound p52 u52 := by certify_sound
end FuzzFLAT

namespace FuzzTWO
open Proc Choice
-- 'par['Proc1:Proc, 'choice['plus['tau.Choice, 'tau.Choice, 'Choice1:Choice, 'Choice1:Choice, 'pre['par['choice['Choice2:Choice], 'choice['Choice1:Choice]]]]], 'choice['plus['Choice2:Choice, 'pre['Proc3:Proc], 'Choice1:Choice, 'Choice2:Choice, 'Choice1:Choice]]] =? 'par['stop.Proc, 'Proc3:Proc, 'Proc1:Proc] ;; 'Proc3:Proc =? 'stop.Proc ;; 'par['choice['Choice2:Choice], 'Proc1:Proc, 'Proc3:Proc, 'stop.Proc, 'stop.Proc] =? 'par['Proc2:Proc, 'choice['plus['pre['par['Proc1:Proc, 'Proc3:Proc]], 'pre['Proc2:Proc], 'Choice1:Choice]], 'stop.Proc, 'stop.Proc, 'Proc2:Proc] ;; 'par['stop.Proc, 'Proc1:Proc, 'choice['plus['Choice1:Choice, 'Choice1:Choice, 'Choice1:Choice]], 'Proc1:Proc, 'stop.Proc, 'stop.Proc] =? 'par['choice['plus['Choice1:Choice, 'pre['par['choice['Choice1:Choice], 'Proc2:Proc]], 'Choice2:Choice, 'Choice1:Choice]], 'choice['Choice1:Choice], 'choice['plus['tau.Choice, 'Choice1:Choice, 'tau.Choice]], 'stop.Proc, 'stop.Proc, 'stop.Proc]
def p53 : Problem Sys4 (Choice × Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1, v_Proc2, v_Proc3) : Choice × Choice × Proc × Proc × Proc) => (⟨(par v_Proc1 (par (choice (plus tau (plus tau (plus v_Choice1 (plus v_Choice1 (pre (par (choice v_Choice2) (choice v_Choice1)))))))) (choice (plus v_Choice2 (plus (pre v_Proc3) (plus v_Choice1 (plus v_Choice2 v_Choice1))))))), v_Proc3, (par (choice v_Choice2) (par v_Proc1 (par v_Proc3 (par stop stop)))), (par stop (par v_Proc1 (par (choice (plus v_Choice1 (plus v_Choice1 v_Choice1))) (par v_Proc1 (par stop stop)))))⟩, ⟨(par stop (par v_Proc3 v_Proc1)), stop, (par v_Proc2 (par (choice (plus (pre (par v_Proc1 v_Proc3)) (plus (pre v_Proc2) v_Choice1))) (par stop (par stop v_Proc2)))), (par (choice (plus v_Choice1 (plus (pre (par (choice v_Choice1) v_Proc2)) (plus v_Choice2 v_Choice1)))) (par (choice v_Choice1) (par (choice (plus tau (plus v_Choice1 tau))) (par stop (par stop stop)))))⟩)
def u53 : UnifierSet.{0, 0} (Choice × Choice × Proc × Proc × Proc) := []
theorem c53 : Unification.complete p53 u53 := by certify_comp
theorem s53 : Unification.sound p53 u53 := by certify_sound
end FuzzTWO

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['Bag1:Bag, 'su['Pot2:Pot, 'Pot1:Pot], 'z.Num] =? 'conf['Bag3:Bag, 'su['r['Bag3:Bag], 'r['Bag1:Bag]], 'z.Num] ;; 'conf['bu['Bag3:Bag, 'Bag3:Bag, 'Bag3:Bag, 'Bag2:Bag], 'Pot2:Pot, 's['z.Num]] =? 'conf['Bag3:Bag, 'su['Pot1:Pot, 'Pot1:Pot, 'm['z.Num], 'Pot1:Pot, 'r['Bag2:Bag], 'r['Bag3:Bag]], 'z.Num]
def p54 : Problem Sys2 (Bag × Bag × Bag × Pot × Pot) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Pot1, v_Pot2) : Bag × Bag × Bag × Pot × Pot) => (⟨(conf v_Bag1 (su v_Pot2 v_Pot1) 0), (conf (bu v_Bag3 (bu v_Bag3 (bu v_Bag3 v_Bag2))) v_Pot2 (0 + 1))⟩, ⟨(conf v_Bag3 (su (r v_Bag3) (r v_Bag1)) 0), (conf v_Bag3 (su v_Pot1 (su v_Pot1 (su (m 0) (su v_Pot1 (su (r v_Bag2) (r v_Bag3)))))) 0)⟩)
def u54 : UnifierSet.{0, 0} (Bag × Bag × Bag × Pot × Pot) := []
theorem c54 : Unification.complete p54 u54 := by certify_comp
theorem s54 : Unification.sound p54 u54 := by certify_sound
end FuzzCONF

namespace FuzzTWO
open Proc Choice
-- 'par['choice['plus['Choice2:Choice, 'Choice2:Choice, 'Choice1:Choice, 'Choice1:Choice, 'tau.Choice, 'pre['Proc1:Proc]]], 'choice['plus['Choice1:Choice, 'Choice2:Choice]], 'stop.Proc, 'choice['plus['pre['par['Proc1:Proc, 'stop.Proc, 'choice['Choice2:Choice], 'choice['Choice1:Choice]]], 'tau.Choice, 'Choice1:Choice, 'Choice2:Choice]]] =? 'par['Proc2:Proc, 'choice['plus['tau.Choice, 'tau.Choice]]]
def p55 : Problem Proc (Choice × Choice × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1, v_Proc2) : Choice × Choice × Proc × Proc) => ((par (choice (plus v_Choice2 (plus v_Choice2 (plus v_Choice1 (plus v_Choice1 (plus tau (pre v_Proc1))))))) (par (choice (plus v_Choice1 v_Choice2)) (par stop (choice (plus (pre (par v_Proc1 (par stop (par (choice v_Choice2) (choice v_Choice1))))) (plus tau (plus v_Choice1 v_Choice2))))))), (par v_Proc2 (choice (plus tau tau))))
def u55 : UnifierSet.{0, 0} (Choice × Choice × Proc × Proc) := [.bind fun (v_y0 : Proc) => (zero, (plus tau tau), v_y0, (par (choice (plus (pre (par (choice (plus tau tau)) (par (choice zero) (par stop v_y0)))) (plus tau (plus tau tau)))) (par (choice (plus (pre v_y0) (plus tau (plus tau (plus tau (plus tau tau)))))) stop))), .bind fun (v_y0 : Proc) => (tau, tau, v_y0, (par (choice (plus (pre (par (choice tau) (par (choice tau) (par stop v_y0)))) (plus tau (plus tau tau)))) (par (choice (plus (pre v_y0) (plus tau (plus tau (plus tau (plus tau tau)))))) stop))), .bind fun (v_y0 : Proc) => ((plus tau tau), zero, v_y0, (par (choice (plus (pre (par (choice (plus tau tau)) (par (choice zero) (par stop v_y0)))) (plus tau (plus tau tau)))) (par (choice (plus (pre v_y0) (plus tau (plus tau (plus tau (plus tau tau)))))) stop)))]
theorem c55 : Unification.complete p55 u55 := by certify_comp
theorem s55 : Unification.sound p55 u55 := by certify_sound
end FuzzTWO

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['bu['q['su['Pot1:Pot, 'm['Num2:Num], 'm['Num3:Num], 'r['Bag1:Bag], 'Pot1:Pot]], 'q['Pot1:Pot]], 'su['r['Bag1:Bag], 'm['Num2:Num], 'Pot1:Pot], 'z.Num] =? 'Conf1:Conf ;; 'Conf1:Conf =? 'conf['bu['Bag1:Bag, 'q['su['m['Num1:Num], 'r['Bag1:Bag], 'm['Num2:Num], 'r['Bag1:Bag]]]], 'Pot1:Pot, 'z.Num] ;; 'conf['bu['Bag1:Bag, 'p['Num3:Num], 'p['z.Num], 'p['z.Num], 'p['s['Num3:Num]]], 'su['Pot1:Pot, 'r['bu['q['Pot1:Pot], 'q['Pot1:Pot], 'Bag1:Bag]], 'Pot1:Pot, 'Pot1:Pot], 'z.Num] =? 'conf['Bag1:Bag, 'su['Pot1:Pot, 'Pot1:Pot, 'm['s['z.Num]], 'm['s['z.Num]], 'Pot1:Pot, 'Pot1:Pot], 's['z.Num]] ;; 'conf['Bag1:Bag, 'Pot1:Pot, 's['s['z.Num]]] =? 'conf['bu['q['Pot1:Pot], 'p['Num3:Num]], 'su['Pot1:Pot, 'Pot1:Pot, 'm['z.Num], 'Pot1:Pot, 'm['s['Num1:Num]], 'r['bu['p['Num3:Num], 'Bag1:Bag]]], 'z.Num]
def p56 : Problem Sys4 (Bag × Conf × Nat × Nat × Nat × Pot) := .bind fun ((v_Bag1, v_Conf1, v_Num1, v_Num2, v_Num3, v_Pot1) : Bag × Conf × Nat × Nat × Nat × Pot) => (⟨(conf (bu (q (su v_Pot1 (su (m v_Num2) (su (m v_Num3) (su (r v_Bag1) v_Pot1))))) (q v_Pot1)) (su (r v_Bag1) (su (m v_Num2) v_Pot1)) 0), v_Conf1, (conf (bu v_Bag1 (bu (p v_Num3) (bu (p 0) (bu (p 0) (p (v_Num3 + 1)))))) (su v_Pot1 (su (r (bu (q v_Pot1) (bu (q v_Pot1) v_Bag1))) (su v_Pot1 v_Pot1))) 0), (conf v_Bag1 v_Pot1 ((0 + 1) + 1))⟩, ⟨v_Conf1, (conf (bu v_Bag1 (q (su (m v_Num1) (su (r v_Bag1) (su (m v_Num2) (r v_Bag1)))))) v_Pot1 0), (conf v_Bag1 (su v_Pot1 (su v_Pot1 (su (m (0 + 1)) (su (m (0 + 1)) (su v_Pot1 v_Pot1))))) (0 + 1)), (conf (bu (q v_Pot1) (p v_Num3)) (su v_Pot1 (su v_Pot1 (su (m 0) (su v_Pot1 (su (m (v_Num1 + 1)) (r (bu (p v_Num3) v_Bag1))))))) 0)⟩)
def u56 : UnifierSet.{0, 0} (Bag × Conf × Nat × Nat × Nat × Pot) := []
theorem c56 : Unification.complete p56 u56 := by certify_comp
theorem s56 : Unification.sound p56 u56 := by certify_sound
end FuzzCONF

namespace FuzzBOXED
open Bag Box
-- 'union['Bag1:Bag, 'Bag1:Bag, 'box['k['Bag1:Bag]], 'Bag1:Bag] =? 'union['box['Box1:Box], 'a.Bag, 'Bag1:Bag, 'box['k['a.Bag]], 'box['k['a.Bag]]] ;; 'union['Bag1:Bag, 'a.Bag, 'a.Bag] =? 'union['Bag1:Bag, 'Bag1:Bag, 'a.Bag] ;; 'a.Bag =? 'Bag1:Bag ;; 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'box['Box3:Box]] =? 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'box['Box1:Box], 'box['Box1:Box]]
def p57 : Problem Sys4 (Bag × Box × Box) := .bind fun ((v_Bag1, v_Box1, v_Box3) : Bag × Box × Box) => (⟨(union v_Bag1 (union v_Bag1 (union (box (k v_Bag1)) v_Bag1))), (union v_Bag1 (union a a)), a, (union v_Bag1 (union v_Bag1 (union v_Bag1 (box v_Box3))))⟩, ⟨(union (box v_Box1) (union a (union v_Bag1 (union (box (k a)) (box (k a)))))), (union v_Bag1 (union v_Bag1 a)), v_Bag1, (union v_Bag1 (union v_Bag1 (union v_Bag1 (union (box v_Box1) (box v_Box1)))))⟩)
def u57 : UnifierSet.{0, 0} (Bag × Box × Box) := []
theorem c57 : Unification.complete p57 u57 := by certify_comp
theorem s57 : Unification.sound p57 u57 := by certify_sound
end FuzzBOXED

namespace FuzzCHAM
open Sol
-- 'union['Sol1:Sol, 'Sol1:Sol, 'Sol1:Sol, 'Sol2:Sol, 'tok.Sol] =? 'tok.Sol ;; 'tok.Sol =? 'union['Sol1:Sol, 'tok.Sol, 'tok.Sol, 'cell['tok.Sol], 'tok.Sol, 'tok.Sol]
def p58 : Problem Sys2 (Sol × Sol) := .bind fun ((v_Sol1, v_Sol2) : Sol × Sol) => (⟨(union v_Sol1 (union v_Sol1 (union v_Sol1 (union v_Sol2 tok)))), tok⟩, ⟨tok, (union v_Sol1 (union tok (union tok (union (cell tok) (union tok tok)))))⟩)
def u58 : UnifierSet.{0, 0} (Sol × Sol) := []
theorem c58 : Unification.complete p58 u58 := by certify_comp
theorem s58 : Unification.sound p58 u58 := by certify_sound
end FuzzCHAM

namespace FuzzFLAT
open Bag
-- 'c.Bag =? 'union['Bag3:Bag, 'Bag2:Bag, 'c.Bag, 'Bag2:Bag, 'Bag2:Bag]
def p59 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag2, v_Bag3) : Bag × Bag) => (c, (union v_Bag3 (union v_Bag2 (union c (union v_Bag2 v_Bag2)))))
def u59 : UnifierSet.{0, 0} (Bag × Bag) := [.bind fun (_ : Unit) => (empty, empty)]
theorem c59 : Unification.complete p59 u59 := by certify_comp
theorem s59 : Unification.sound p59 u59 := by certify_sound
end FuzzFLAT

