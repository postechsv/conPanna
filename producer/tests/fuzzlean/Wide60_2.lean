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

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['bu['q['Pot1:Pot], 'q['Pot1:Pot], 'p['z.Num], 'Bag2:Bag, 'Bag2:Bag, 'Bag1:Bag], 'Pot1:Pot, 's['z.Num]] =? 'conf['bu['Bag2:Bag, 'Bag1:Bag, 'q['Pot1:Pot], 'q['Pot1:Pot]], 'su['Pot1:Pot, 'm['z.Num], 'Pot1:Pot], 'z.Num] ;; 'conf['bu['p['z.Num], 'q['Pot1:Pot], 'Bag2:Bag, 'p['z.Num], 'p['z.Num]], 'su['m['z.Num], 'Pot1:Pot, 'Pot1:Pot, 'Pot1:Pot, 'Pot1:Pot], 'z.Num] =? 'conf['Bag1:Bag, 'Pot1:Pot, 's['z.Num]] ;; 'conf['bu['Bag1:Bag, 'Bag1:Bag, 'Bag2:Bag, 'p['z.Num], 'Bag2:Bag], 'su['Pot1:Pot, 'm['z.Num], 'Pot1:Pot, 'r['Bag1:Bag], 'm['z.Num]], 's['z.Num]] =? 'conf['bu['Bag2:Bag, 'Bag2:Bag, 'Bag2:Bag, 'Bag2:Bag], 'su['r['Bag1:Bag], 'Pot1:Pot, 'm['z.Num], 'Pot1:Pot, 'm['z.Num], 'r['Bag1:Bag]], 's['z.Num]]
def p20 : Problem Sys3 (Bag × Bag × Pot) := .bind fun ((v_Bag1, v_Bag2, v_Pot1) : Bag × Bag × Pot) => (⟨(conf (bu (q v_Pot1) (bu (q v_Pot1) (bu (p 0) (bu v_Bag2 (bu v_Bag2 v_Bag1))))) v_Pot1 (0 + 1)), (conf (bu (p 0) (bu (q v_Pot1) (bu v_Bag2 (bu (p 0) (p 0))))) (su (m 0) (su v_Pot1 (su v_Pot1 (su v_Pot1 v_Pot1)))) 0), (conf (bu v_Bag1 (bu v_Bag1 (bu v_Bag2 (bu (p 0) v_Bag2)))) (su v_Pot1 (su (m 0) (su v_Pot1 (su (r v_Bag1) (m 0))))) (0 + 1))⟩, ⟨(conf (bu v_Bag2 (bu v_Bag1 (bu (q v_Pot1) (q v_Pot1)))) (su v_Pot1 (su (m 0) v_Pot1)) 0), (conf v_Bag1 v_Pot1 (0 + 1)), (conf (bu v_Bag2 (bu v_Bag2 (bu v_Bag2 v_Bag2))) (su (r v_Bag1) (su v_Pot1 (su (m 0) (su v_Pot1 (su (m 0) (r v_Bag1)))))) (0 + 1))⟩)
def u20 : UnifierSet.{0, 0} (Bag × Bag × Pot) := []
theorem c20 : Unification.complete p20 u20 := by certify_comp
theorem s20 : Unification.sound p20 u20 := by certify_sound
end FuzzCONF

namespace FuzzCHAM
open Sol
-- 'tok.Sol =? 'Sol1:Sol ;; 'union['tok.Sol, 'tok.Sol, 'tok.Sol, 'Sol1:Sol] =? 'union['tok.Sol, 'cell['tok.Sol], 'cell['union['Sol1:Sol, 'Sol1:Sol, 'Sol1:Sol, 'tok.Sol]], 'Sol1:Sol] ;; 'union['Sol1:Sol, 'Sol1:Sol, 'Sol1:Sol, 'tok.Sol, 'Sol1:Sol] =? 'union['Sol1:Sol, 'Sol1:Sol, 'tok.Sol, 'Sol1:Sol, 'cell['union['Sol1:Sol, 'Sol1:Sol, 'Sol1:Sol]]]
def p21 : Problem Sys3 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨tok, (union tok (union tok (union tok v_Sol1))), (union v_Sol1 (union v_Sol1 (union v_Sol1 (union tok v_Sol1))))⟩, ⟨v_Sol1, (union tok (union (cell tok) (union (cell (union v_Sol1 (union v_Sol1 (union v_Sol1 tok)))) v_Sol1))), (union v_Sol1 (union v_Sol1 (union tok (union v_Sol1 (cell (union v_Sol1 (union v_Sol1 v_Sol1)))))))⟩)
def u21 : UnifierSet.{0, 0} (Sol) := []
theorem c21 : Unification.complete p21 u21 := by certify_comp
theorem s21 : Unification.sound p21 u21 := by certify_sound
end FuzzCHAM

namespace FuzzCHAM
open Sol
-- 'tok.Sol =? 'union['tok.Sol, 'cell['Sol1:Sol], 'Sol1:Sol, 'Sol1:Sol] ;; 'union['Sol1:Sol, 'cell['Sol1:Sol], 'Sol1:Sol, 'Sol1:Sol] =? 'union['Sol1:Sol, 'cell['union['Sol1:Sol, 'Sol1:Sol, 'tok.Sol]], 'Sol1:Sol, 'Sol1:Sol, 'cell['Sol1:Sol], 'Sol1:Sol] ;; 'union['cell['union['cell['union['cell['tok.Sol], 'tok.Sol]], 'Sol1:Sol]], 'Sol1:Sol, 'tok.Sol, 'cell['union['cell['Sol1:Sol], 'Sol1:Sol, 'Sol1:Sol, 'Sol1:Sol, 'cell['tok.Sol]]], 'tok.Sol, 'Sol1:Sol] =? 'union['cell['union['cell['Sol1:Sol], 'Sol1:Sol, 'Sol1:Sol]], 'cell['union['tok.Sol, 'cell['union['Sol1:Sol, 'cell['Sol1:Sol], 'Sol1:Sol]]]], 'Sol1:Sol, 'tok.Sol] ;; 'union['cell['union['cell['union['tok.Sol, 'Sol1:Sol, 'tok.Sol, 'tok.Sol, 'Sol1:Sol]], 'tok.Sol, 'cell['union['Sol1:Sol, 'cell['Sol1:Sol], 'Sol1:Sol, 'cell['Sol1:Sol]]]]], 'cell['Sol1:Sol], 'tok.Sol, 'tok.Sol, 'Sol1:Sol, 'Sol1:Sol] =? 'tok.Sol
def p22 : Problem Sys4 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨tok, (union v_Sol1 (union (cell v_Sol1) (union v_Sol1 v_Sol1))), (union (cell (union (cell (union (cell tok) tok)) v_Sol1)) (union v_Sol1 (union tok (union (cell (union (cell v_Sol1) (union v_Sol1 (union v_Sol1 (union v_Sol1 (cell tok)))))) (union tok v_Sol1))))), (union (cell (union (cell (union tok (union v_Sol1 (union tok (union tok v_Sol1))))) (union tok (cell (union v_Sol1 (union (cell v_Sol1) (union v_Sol1 (cell v_Sol1)))))))) (union (cell v_Sol1) (union tok (union tok (union v_Sol1 v_Sol1)))))⟩, ⟨(union tok (union (cell v_Sol1) (union v_Sol1 v_Sol1))), (union v_Sol1 (union (cell (union v_Sol1 (union v_Sol1 tok))) (union v_Sol1 (union v_Sol1 (union (cell v_Sol1) v_Sol1))))), (union (cell (union (cell v_Sol1) (union v_Sol1 v_Sol1))) (union (cell (union tok (cell (union v_Sol1 (union (cell v_Sol1) v_Sol1))))) (union v_Sol1 tok))), tok⟩)
def u22 : UnifierSet.{0, 0} (Sol) := []
theorem c22 : Unification.complete p22 u22 := by certify_comp
theorem s22 : Unification.sound p22 u22 := by certify_sound
end FuzzCHAM

namespace FuzzNUMS
open Bag
-- 'union['c['s['Num1:Num], 's['Num1:Num]], 'w['s['Num1:Num]], 'c['s['Num1:Num], 's['z.Num]], 'c['Num1:Num, 'Num1:Num], 'Bag1:Bag] =? 'union['Bag1:Bag, 'c['Num1:Num, 'z.Num]] ;; 'union['Bag1:Bag, 'w['s['Num1:Num]], 'Bag1:Bag, 'Bag1:Bag, 'c['s['Num1:Num], 'z.Num], 'c['Num1:Num, 'Num1:Num]] =? 'union['Bag1:Bag, 'w['z.Num], 'Bag1:Bag] ;; 'union['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag] =? 'union['w['s['Num1:Num]], 'Bag1:Bag, 'w['z.Num], 'Bag1:Bag, 'w['Num1:Num], 'Bag1:Bag] ;; 'Bag1:Bag =? 'union['Bag1:Bag, 'c['z.Num, 's['z.Num]], 'Bag1:Bag]
def p23 : Problem Sys4 (Bag × Nat) := .bind fun ((v_Bag1, v_Num1) : Bag × Nat) => (⟨(union (c (v_Num1 + 1) (v_Num1 + 1)) (union (w (v_Num1 + 1)) (union (c (v_Num1 + 1) (0 + 1)) (union (c v_Num1 v_Num1) v_Bag1)))), (union v_Bag1 (union (w (v_Num1 + 1)) (union v_Bag1 (union v_Bag1 (union (c (v_Num1 + 1) 0) (c v_Num1 v_Num1)))))), (union v_Bag1 (union v_Bag1 v_Bag1)), v_Bag1⟩, ⟨(union v_Bag1 (c v_Num1 0)), (union v_Bag1 (union (w 0) v_Bag1)), (union (w (v_Num1 + 1)) (union v_Bag1 (union (w 0) (union v_Bag1 (union (w v_Num1) v_Bag1))))), (union v_Bag1 (union (c 0 (0 + 1)) v_Bag1))⟩)
def u23 : UnifierSet.{0, 0} (Bag × Nat) := []
theorem c23 : Unification.complete p23 u23 := by certify_comp
theorem s23 : Unification.sound p23 u23 := by certify_sound
end FuzzNUMS

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['bu['q['su['Pot1:Pot, 'Pot2:Pot, 'm['Num1:Num], 'r['Bag3:Bag], 'r['Bag3:Bag], 'm['Num2:Num]]], 'Bag1:Bag], 'Pot2:Pot, 's['s['z.Num]]] =? 'conf['bu['Bag3:Bag, 'p['Num1:Num]], 'su['r['bu['Bag2:Bag, 'Bag3:Bag, 'Bag2:Bag, 'q['Pot2:Pot], 'Bag2:Bag, 'p['Num1:Num]]], 'r['Bag3:Bag], 'Pot1:Pot, 'Pot2:Pot, 'Pot2:Pot, 'r['bu['q['Pot1:Pot], 'Bag3:Bag]]], 'Num1:Num] ;; 'conf['bu['p['s['Num1:Num]], 'Bag1:Bag], 'su['m['z.Num], 'm['z.Num]], 's['Num1:Num]] =? 'conf['Bag1:Bag, 'su['m['z.Num], 'm['z.Num], 'Pot1:Pot], 'Num1:Num]
def p24 : Problem Sys2 (Bag × Bag × Bag × Nat × Nat × Pot × Pot) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Num1, v_Num2, v_Pot1, v_Pot2) : Bag × Bag × Bag × Nat × Nat × Pot × Pot) => (⟨(conf (bu (q (su v_Pot1 (su v_Pot2 (su (m v_Num1) (su (r v_Bag3) (su (r v_Bag3) (m v_Num2))))))) v_Bag1) v_Pot2 ((0 + 1) + 1)), (conf (bu (p (v_Num1 + 1)) v_Bag1) (su (m 0) (m 0)) (v_Num1 + 1))⟩, ⟨(conf (bu v_Bag3 (p v_Num1)) (su (r (bu v_Bag2 (bu v_Bag3 (bu v_Bag2 (bu (q v_Pot2) (bu v_Bag2 (p v_Num1))))))) (su (r v_Bag3) (su v_Pot1 (su v_Pot2 (su v_Pot2 (r (bu (q v_Pot1) v_Bag3))))))) v_Num1), (conf v_Bag1 (su (m 0) (su (m 0) v_Pot1)) v_Num1)⟩)
def u24 : UnifierSet.{0, 0} (Bag × Bag × Bag × Nat × Nat × Pot × Pot) := []
theorem c24 : Unification.complete p24 u24 := by certify_comp
theorem s24 : Unification.sound p24 u24 := by certify_sound
end FuzzCONF

namespace FuzzFLAT
open Bag
-- 'union['Bag1:Bag, 'c.Bag, 'a.Bag] =? 'union['Bag1:Bag, 'b.Bag, 'c.Bag] ;; 'c.Bag =? 'Bag1:Bag
def p25 : Problem Sys2 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union v_Bag1 (union c a)), c⟩, ⟨(union v_Bag1 (union b c)), v_Bag1⟩)
def u25 : UnifierSet.{0, 0} (Bag) := []
theorem c25 : Unification.complete p25 u25 := by certify_comp
theorem s25 : Unification.sound p25 u25 := by certify_sound
end FuzzFLAT

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['bu['Bag1:Bag, 'q['Pot1:Pot], 'p['Num2:Num]], 'su['Pot1:Pot, 'm['z.Num]], 'Num2:Num] =? 'conf['bu['Bag2:Bag, 'p['Num2:Num], 'Bag3:Bag, 'p['z.Num], 'p['Num2:Num], 'Bag1:Bag], 'Pot1:Pot, 's['Num2:Num]] ;; 'conf['bu['p['Num2:Num], 'Bag1:Bag, 'q['Pot1:Pot], 'q['Pot1:Pot], 'p['z.Num], 'p['Num1:Num]], 'Pot1:Pot, 's['Num2:Num]] =? 'conf['bu['Bag3:Bag, 'p['Num1:Num], 'Bag3:Bag, 'q['Pot1:Pot], 'p['Num2:Num]], 'Pot1:Pot, 'Num2:Num]
def p26 : Problem Sys2 (Bag × Bag × Bag × Nat × Nat × Pot) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Num1, v_Num2, v_Pot1) : Bag × Bag × Bag × Nat × Nat × Pot) => (⟨(conf (bu v_Bag1 (bu (q v_Pot1) (p v_Num2))) (su v_Pot1 (m 0)) v_Num2), (conf (bu (p v_Num2) (bu v_Bag1 (bu (q v_Pot1) (bu (q v_Pot1) (bu (p 0) (p v_Num1)))))) v_Pot1 (v_Num2 + 1))⟩, ⟨(conf (bu v_Bag2 (bu (p v_Num2) (bu v_Bag3 (bu (p 0) (bu (p v_Num2) v_Bag1))))) v_Pot1 (v_Num2 + 1)), (conf (bu v_Bag3 (bu (p v_Num1) (bu v_Bag3 (bu (q v_Pot1) (p v_Num2))))) v_Pot1 v_Num2)⟩)
def u26 : UnifierSet.{0, 0} (Bag × Bag × Bag × Nat × Nat × Pot) := []
theorem c26 : Unification.complete p26 u26 := by certify_comp
theorem s26 : Unification.sound p26 u26 := by certify_sound
end FuzzCONF

namespace FuzzTWO
open Proc Choice
-- 'par['stop.Proc, 'stop.Proc, 'choice['tau.Choice], 'Proc2:Proc] =? 'stop.Proc ;; 'par['choice['Choice1:Choice], 'Proc1:Proc, 'stop.Proc, 'stop.Proc, 'Proc1:Proc, 'Proc2:Proc] =? 'Proc1:Proc ;; 'par['Proc2:Proc, 'Proc2:Proc, 'choice['plus['pre['par['choice['Choice2:Choice], 'choice['Choice1:Choice], 'Proc2:Proc, 'Proc2:Proc, 'choice['Choice1:Choice], 'choice['Choice1:Choice]]], 'tau.Choice, 'Choice2:Choice, 'Choice1:Choice]], 'Proc1:Proc, 'Proc1:Proc] =? 'par['stop.Proc, 'stop.Proc, 'stop.Proc, 'Proc1:Proc, 'choice['tau.Choice], 'Proc1:Proc]
def p27 : Problem Sys3 (Choice × Choice × Proc × Proc) := .bind fun ((v_Choice1, v_Choice2, v_Proc1, v_Proc2) : Choice × Choice × Proc × Proc) => (⟨(par stop (par stop (par (choice tau) v_Proc2))), (par (choice v_Choice1) (par v_Proc1 (par stop (par stop (par v_Proc1 v_Proc2))))), (par v_Proc2 (par v_Proc2 (par (choice (plus (pre (par (choice v_Choice2) (par (choice v_Choice1) (par v_Proc2 (par v_Proc2 (par (choice v_Choice1) (choice v_Choice1))))))) (plus tau (plus v_Choice2 v_Choice1)))) (par v_Proc1 v_Proc1))))⟩, ⟨stop, v_Proc1, (par stop (par stop (par stop (par v_Proc1 (par (choice tau) v_Proc1)))))⟩)
def u27 : UnifierSet.{0, 0} (Choice × Choice × Proc × Proc) := []
theorem c27 : Unification.complete p27 u27 := by certify_comp
theorem s27 : Unification.sound p27 u27 := by certify_sound
end FuzzTWO

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['bu['Bag1:Bag, 'p['Num1:Num], 'q['Pot1:Pot], 'Bag1:Bag, 'p['Num2:Num], 'Bag1:Bag], 'Pot1:Pot, 'Num2:Num] =? 'conf['Bag1:Bag, 'su['r['Bag1:Bag], 'r['Bag1:Bag]], 'Num2:Num] ;; 'conf['bu['Bag1:Bag, 'p['Num2:Num], 'q['Pot1:Pot], 'q['Pot1:Pot], 'p['z.Num], 'Bag1:Bag], 'su['Pot1:Pot, 'Pot1:Pot, 'Pot1:Pot, 'r['Bag1:Bag], 'm['Num1:Num], 'Pot1:Pot], 'z.Num] =? 'conf['bu['Bag1:Bag, 'Bag1:Bag, 'p['Num1:Num], 'Bag1:Bag, 'Bag1:Bag, 'p['Num2:Num]], 'su['r['Bag1:Bag], 'r['Bag1:Bag], 'm['Num2:Num], 'm['Num2:Num]], 'Num1:Num] ;; 'conf['Bag1:Bag, 'Pot1:Pot, 'z.Num] =? 'conf['bu['Bag1:Bag, 'q['Pot1:Pot], 'Bag1:Bag, 'Bag1:Bag, 'q['Pot1:Pot]], 'Pot1:Pot, 's['z.Num]]
def p28 : Problem Sys3 (Bag × Nat × Nat × Pot) := .bind fun ((v_Bag1, v_Num1, v_Num2, v_Pot1) : Bag × Nat × Nat × Pot) => (⟨(conf (bu v_Bag1 (bu (p v_Num1) (bu (q v_Pot1) (bu v_Bag1 (bu (p v_Num2) v_Bag1))))) v_Pot1 v_Num2), (conf (bu v_Bag1 (bu (p v_Num2) (bu (q v_Pot1) (bu (q v_Pot1) (bu (p 0) v_Bag1))))) (su v_Pot1 (su v_Pot1 (su v_Pot1 (su (r v_Bag1) (su (m v_Num1) v_Pot1))))) 0), (conf v_Bag1 v_Pot1 0)⟩, ⟨(conf v_Bag1 (su (r v_Bag1) (r v_Bag1)) v_Num2), (conf (bu v_Bag1 (bu v_Bag1 (bu (p v_Num1) (bu v_Bag1 (bu v_Bag1 (p v_Num2)))))) (su (r v_Bag1) (su (r v_Bag1) (su (m v_Num2) (m v_Num2)))) v_Num1), (conf (bu v_Bag1 (bu (q v_Pot1) (bu v_Bag1 (bu v_Bag1 (q v_Pot1))))) v_Pot1 (0 + 1))⟩)
def u28 : UnifierSet.{0, 0} (Bag × Nat × Nat × Pot) := []
theorem c28 : Unification.complete p28 u28 := by certify_comp
theorem s28 : Unification.sound p28 u28 := by certify_sound
end FuzzCONF

namespace FuzzFLAT
open Bag
-- 'union['Bag1:Bag, 'Bag2:Bag, 'a.Bag] =? 'union['c.Bag, 'a.Bag, 'b.Bag] ;; 'union['Bag2:Bag, 'a.Bag, 'Bag1:Bag, 'a.Bag, 'Bag2:Bag, 'a.Bag] =? 'a.Bag
def p29 : Problem Sys2 (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (⟨(union v_Bag1 (union v_Bag2 a)), (union v_Bag2 (union a (union v_Bag1 (union a (union v_Bag2 a)))))⟩, ⟨(union c (union a b)), a⟩)
def u29 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c29 : Unification.complete p29 u29 := by certify_comp
theorem s29 : Unification.sound p29 u29 := by certify_sound
end FuzzFLAT

