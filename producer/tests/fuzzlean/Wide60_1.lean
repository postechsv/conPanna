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

namespace FuzzNUMS
open Bag
-- 'union['c['z.Num, 'z.Num], 'c['s['z.Num], 'z.Num], 'w['s['s['z.Num]]], 'w['z.Num], 'w['s['z.Num]], 'Bag1:Bag] =? 'union['Bag1:Bag, 'Bag1:Bag] ;; 'union['w['z.Num], 'c['s['z.Num], 'z.Num], 'c['s['s['z.Num]], 'z.Num], 'Bag1:Bag, 'Bag1:Bag, 'w['s['z.Num]]] =? 'union['c['s['z.Num], 's['s['z.Num]]], 'Bag1:Bag, 'Bag1:Bag] ;; 'union['w['s['z.Num]], 'c['z.Num, 'z.Num]] =? 'union['w['z.Num], 'Bag1:Bag] ;; 'union['w['z.Num], 'w['z.Num]] =? 'union['Bag1:Bag, 'c['z.Num, 'z.Num]]
def p10 : Problem Sys4 (Bag) := .bind fun (v_Bag1 : Bag) => (⟨(union (c 0 0) (union (c (0 + 1) 0) (union (w ((0 + 1) + 1)) (union (w 0) (union (w (0 + 1)) v_Bag1))))), (union (w 0) (union (c (0 + 1) 0) (union (c ((0 + 1) + 1) 0) (union v_Bag1 (union v_Bag1 (w (0 + 1))))))), (union (w (0 + 1)) (c 0 0)), (union (w 0) (w 0))⟩, ⟨(union v_Bag1 v_Bag1), (union (c (0 + 1) ((0 + 1) + 1)) (union v_Bag1 v_Bag1)), (union (w 0) v_Bag1), (union v_Bag1 (c 0 0))⟩)
def u10 : UnifierSet.{0, 0} (Bag) := []
theorem c10 : Unification.complete p10 u10 := by certify_comp
theorem s10 : Unification.sound p10 u10 := by certify_sound
end FuzzNUMS

namespace FuzzTWO
open Proc Choice
-- 'par['Proc1:Proc, 'stop.Proc, 'Proc3:Proc] =? 'par['stop.Proc, 'choice['Choice1:Choice], 'Proc2:Proc, 'Proc2:Proc]
def p11 : Problem Proc (Choice × Proc × Proc × Proc) := .bind fun ((v_Choice1, v_Proc1, v_Proc2, v_Proc3) : Choice × Proc × Proc × Proc) => ((par v_Proc1 (par stop v_Proc3)), (par stop (par (choice v_Choice1) (par v_Proc2 v_Proc2))))
def u11 : UnifierSet.{0, 0} (Choice × Proc × Proc × Proc) := [.bind fun ((v_y0, v_y1, v_y2, v_y3) : Choice × Proc × Proc × Proc) => (v_y0, (par (choice v_y0) (par v_y1 (par v_y1 v_y2))), (par v_y1 (par v_y2 v_y3)), (par v_y2 (par v_y3 v_y3))), .bind fun ((v_y0, v_y1, v_y2, v_y3) : Choice × Proc × Proc × Proc) => (v_y0, (par v_y1 (par v_y1 v_y2)), (par v_y1 (par v_y2 v_y3)), (par (choice v_y0) (par v_y2 (par v_y3 v_y3))))]
theorem c11 : Unification.complete p11 u11 := by certify_comp
theorem s11 : Unification.sound p11 u11 := by certify_sound
end FuzzTWO

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['bu['q['Pot1:Pot], 'Bag1:Bag, 'p['z.Num], 'Bag1:Bag, 'p['z.Num], 'q['Pot2:Pot]], 'su['Pot2:Pot, 'm['z.Num]], 'z.Num] =? 'conf['bu['Bag1:Bag, 'q['Pot1:Pot], 'q['Pot2:Pot], 'p['z.Num], 'Bag1:Bag, 'Bag1:Bag], 'su['Pot2:Pot, 'm['z.Num], 'r['Bag1:Bag], 'm['z.Num]], 's['z.Num]] ;; 'conf['bu['q['Pot2:Pot], 'Bag2:Bag], 'su['Pot2:Pot, 'r['Bag1:Bag], 'Pot2:Pot, 'm['z.Num], 'Pot2:Pot, 'Pot1:Pot], 'z.Num] =? 'conf['Bag2:Bag, 'su['m['z.Num], 'Pot1:Pot, 'r['Bag2:Bag]], 'z.Num] ;; 'conf['bu['q['Pot1:Pot], 'p['z.Num], 'Bag3:Bag, 'Bag3:Bag, 'Bag1:Bag, 'Bag2:Bag], 'su['m['z.Num], 'm['z.Num], 'Pot1:Pot, 'Pot1:Pot, 'Pot1:Pot], 'z.Num] =? 'conf['bu['q['Pot1:Pot], 'p['z.Num]], 'su['r['Bag2:Bag], 'Pot2:Pot, 'Pot2:Pot, 'm['z.Num]], 'z.Num] ;; 'conf['bu['Bag3:Bag, 'Bag3:Bag], 'su['r['Bag2:Bag], 'm['z.Num], 'r['Bag1:Bag]], 'z.Num] =? 'conf['bu['p['z.Num], 'Bag2:Bag, 'Bag2:Bag, 'q['Pot2:Pot], 'Bag1:Bag], 'Pot2:Pot, 'z.Num]
def p12 : Problem Sys4 (Bag × Bag × Bag × Pot × Pot) := .bind fun ((v_Bag1, v_Bag2, v_Bag3, v_Pot1, v_Pot2) : Bag × Bag × Bag × Pot × Pot) => (⟨(conf (bu (q v_Pot1) (bu v_Bag1 (bu (p 0) (bu v_Bag1 (bu (p 0) (q v_Pot2)))))) (su v_Pot2 (m 0)) 0), (conf (bu (q v_Pot2) v_Bag2) (su v_Pot2 (su (r v_Bag1) (su v_Pot2 (su (m 0) (su v_Pot2 v_Pot1))))) 0), (conf (bu (q v_Pot1) (bu (p 0) (bu v_Bag3 (bu v_Bag3 (bu v_Bag1 v_Bag2))))) (su (m 0) (su (m 0) (su v_Pot1 (su v_Pot1 v_Pot1)))) 0), (conf (bu v_Bag3 v_Bag3) (su (r v_Bag2) (su (m 0) (r v_Bag1))) 0)⟩, ⟨(conf (bu v_Bag1 (bu (q v_Pot1) (bu (q v_Pot2) (bu (p 0) (bu v_Bag1 v_Bag1))))) (su v_Pot2 (su (m 0) (su (r v_Bag1) (m 0)))) (0 + 1)), (conf v_Bag2 (su (m 0) (su v_Pot1 (r v_Bag2))) 0), (conf (bu (q v_Pot1) (p 0)) (su (r v_Bag2) (su v_Pot2 (su v_Pot2 (m 0)))) 0), (conf (bu (p 0) (bu v_Bag2 (bu v_Bag2 (bu (q v_Pot2) v_Bag1)))) v_Pot2 0)⟩)
def u12 : UnifierSet.{0, 0} (Bag × Bag × Bag × Pot × Pot) := []
theorem c12 : Unification.complete p12 u12 := by certify_comp
theorem s12 : Unification.sound p12 u12 := by certify_sound
end FuzzCONF

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['bu['q['Pot2:Pot], 'Bag1:Bag, 'Bag1:Bag], 'Pot3:Pot, 's['Num1:Num]] =? 'conf['bu['Bag1:Bag, 'Bag1:Bag, 'Bag1:Bag, 'q['Pot2:Pot]], 'su['Pot3:Pot, 'm['z.Num], 'r['Bag1:Bag], 'r['Bag1:Bag], 'Pot2:Pot, 'm['Num1:Num]], 's['Num1:Num]] ;; 'conf['Bag1:Bag, 'Pot3:Pot, 'z.Num] =? 'conf['bu['p['Num1:Num], 'Bag1:Bag, 'Bag1:Bag, 'p['Num1:Num], 'q['Pot1:Pot]], 'Pot3:Pot, 'z.Num] ;; 'conf['bu['Bag1:Bag, 'Bag1:Bag, 'q['Pot2:Pot]], 'su['m['Num1:Num], 'm['Num1:Num], 'r['Bag1:Bag], 'r['Bag1:Bag], 'Pot2:Pot, 'm['Num1:Num]], 'z.Num] =? 'conf['bu['Bag1:Bag, 'q['Pot3:Pot], 'q['Pot3:Pot], 'q['Pot2:Pot], 'q['Pot2:Pot], 'Bag1:Bag], 'Pot1:Pot, 's['z.Num]]
def p13 : Problem Sys3 (Bag × Nat × Pot × Pot × Pot) := .bind fun ((v_Bag1, v_Num1, v_Pot1, v_Pot2, v_Pot3) : Bag × Nat × Pot × Pot × Pot) => (⟨(conf (bu (q v_Pot2) (bu v_Bag1 v_Bag1)) v_Pot3 (v_Num1 + 1)), (conf v_Bag1 v_Pot3 0), (conf (bu v_Bag1 (bu v_Bag1 (q v_Pot2))) (su (m v_Num1) (su (m v_Num1) (su (r v_Bag1) (su (r v_Bag1) (su v_Pot2 (m v_Num1)))))) 0)⟩, ⟨(conf (bu v_Bag1 (bu v_Bag1 (bu v_Bag1 (q v_Pot2)))) (su v_Pot3 (su (m 0) (su (r v_Bag1) (su (r v_Bag1) (su v_Pot2 (m v_Num1)))))) (v_Num1 + 1)), (conf (bu (p v_Num1) (bu v_Bag1 (bu v_Bag1 (bu (p v_Num1) (q v_Pot1))))) v_Pot3 0), (conf (bu v_Bag1 (bu (q v_Pot3) (bu (q v_Pot3) (bu (q v_Pot2) (bu (q v_Pot2) v_Bag1))))) v_Pot1 (0 + 1))⟩)
def u13 : UnifierSet.{0, 0} (Bag × Nat × Pot × Pot × Pot) := []
theorem c13 : Unification.complete p13 u13 := by certify_comp
theorem s13 : Unification.sound p13 u13 := by certify_sound
end FuzzCONF

namespace FuzzFLAT
open Bag
-- 'b.Bag =? 'union['c.Bag, 'Bag2:Bag, 'Bag1:Bag]
def p14 : Problem Bag (Bag × Bag) := .bind fun ((v_Bag1, v_Bag2) : Bag × Bag) => (b, (union c (union v_Bag2 v_Bag1)))
def u14 : UnifierSet.{0, 0} (Bag × Bag) := []
theorem c14 : Unification.complete p14 u14 := by certify_comp
theorem s14 : Unification.sound p14 u14 := by certify_sound
end FuzzFLAT

namespace FuzzTWO
open Proc Choice
-- 'Proc1:Proc =? 'par['stop.Proc, 'stop.Proc]
def p15 : Problem Proc (Proc) := .bind fun (v_Proc1 : Proc) => (v_Proc1, (par stop stop))
def u15 : UnifierSet.{0, 0} (Proc) := [.bind fun (_ : Unit) => (par stop stop)]
theorem c15 : Unification.complete p15 u15 := by certify_comp
theorem s15 : Unification.sound p15 u15 := by certify_sound
end FuzzTWO

namespace FuzzCHAM
open Sol
-- 'union['Sol1:Sol, 'cell['union['Sol1:Sol, 'tok.Sol, 'Sol1:Sol, 'cell['Sol1:Sol], 'Sol1:Sol, 'cell['Sol1:Sol]]], 'tok.Sol] =? 'union['tok.Sol, 'Sol1:Sol]
def p16 : Problem Sol (Sol) := .bind fun (v_Sol1 : Sol) => ((union v_Sol1 (union (cell (union v_Sol1 (union tok (union v_Sol1 (union (cell v_Sol1) (union v_Sol1 (cell v_Sol1))))))) tok)), (union tok v_Sol1))
def u16 : UnifierSet.{0, 0} (Sol) := []
theorem c16 : Unification.complete p16 u16 := by certify_comp
theorem s16 : Unification.sound p16 u16 := by certify_sound
end FuzzCHAM

namespace FuzzCONF
open Conf Bag Pot
-- 'conf['Bag1:Bag, 'su['r['Bag1:Bag], 'r['Bag1:Bag], 'Pot3:Pot, 'm['z.Num], 'r['Bag1:Bag], 'Pot1:Pot], 'Num2:Num] =? 'conf['bu['p['Num1:Num], 'Bag1:Bag, 'q['Pot2:Pot]], 'su['Pot1:Pot, 'm['z.Num], 'r['Bag1:Bag], 'Pot2:Pot], 's['Num1:Num]] ;; 'conf['Bag1:Bag, 'Pot1:Pot, 'z.Num] =? 'conf['Bag1:Bag, 'su['Pot2:Pot, 'Pot2:Pot], 's['Num3:Num]]
def p17 : Problem Sys2 (Bag × Nat × Nat × Nat × Pot × Pot × Pot) := .bind fun ((v_Bag1, v_Num1, v_Num2, v_Num3, v_Pot1, v_Pot2, v_Pot3) : Bag × Nat × Nat × Nat × Pot × Pot × Pot) => (⟨(conf v_Bag1 (su (r v_Bag1) (su (r v_Bag1) (su v_Pot3 (su (m 0) (su (r v_Bag1) v_Pot1))))) v_Num2), (conf v_Bag1 v_Pot1 0)⟩, ⟨(conf (bu (p v_Num1) (bu v_Bag1 (q v_Pot2))) (su v_Pot1 (su (m 0) (su (r v_Bag1) v_Pot2))) (v_Num1 + 1)), (conf v_Bag1 (su v_Pot2 v_Pot2) (v_Num3 + 1))⟩)
def u17 : UnifierSet.{0, 0} (Bag × Nat × Nat × Nat × Pot × Pot × Pot) := []
theorem c17 : Unification.complete p17 u17 := by certify_comp
theorem s17 : Unification.sound p17 u17 := by certify_sound
end FuzzCONF

namespace FuzzCHAM
open Sol
-- 'union['Sol1:Sol, 'tok.Sol, 'Sol1:Sol, 'Sol1:Sol] =? 'union['tok.Sol, 'Sol1:Sol, 'Sol1:Sol, 'cell['union['cell['Sol1:Sol], 'cell['Sol1:Sol], 'Sol1:Sol, 'Sol1:Sol, 'Sol1:Sol]], 'Sol1:Sol] ;; 'union['cell['tok.Sol], 'tok.Sol, 'tok.Sol, 'Sol1:Sol] =? 'union['Sol1:Sol, 'tok.Sol] ;; 'tok.Sol =? 'union['tok.Sol, 'cell['union['Sol1:Sol, 'Sol1:Sol, 'tok.Sol, 'cell['Sol1:Sol], 'tok.Sol]], 'Sol1:Sol, 'Sol1:Sol, 'cell['union['cell['tok.Sol], 'cell['tok.Sol], 'cell['tok.Sol]]], 'tok.Sol]
def p18 : Problem Sys3 (Sol) := .bind fun (v_Sol1 : Sol) => (⟨(union v_Sol1 (union tok (union v_Sol1 v_Sol1))), (union (cell tok) (union tok (union tok v_Sol1))), tok⟩, ⟨(union tok (union v_Sol1 (union v_Sol1 (union (cell (union (cell v_Sol1) (union (cell v_Sol1) (union v_Sol1 (union v_Sol1 v_Sol1))))) v_Sol1)))), (union v_Sol1 tok), (union tok (union (cell (union v_Sol1 (union v_Sol1 (union tok (union (cell v_Sol1) tok))))) (union v_Sol1 (union v_Sol1 (union (cell (union (cell tok) (union (cell tok) (cell tok)))) tok)))))⟩)
def u18 : UnifierSet.{0, 0} (Sol) := []
theorem c18 : Unification.complete p18 u18 := by certify_comp
theorem s18 : Unification.sound p18 u18 := by certify_sound
end FuzzCHAM

namespace FuzzCHAM
open Sol
-- 'Sol1:Sol =? 'union['Sol2:Sol, 'Sol1:Sol, 'cell['union['tok.Sol, 'Sol1:Sol, 'cell['Sol2:Sol]]], 'Sol2:Sol, 'Sol3:Sol] ;; 'union['Sol2:Sol, 'Sol3:Sol, 'tok.Sol] =? 'Sol1:Sol ;; 'union['cell['union['Sol1:Sol, 'cell['tok.Sol], 'tok.Sol, 'tok.Sol, 'Sol3:Sol, 'Sol3:Sol]], 'cell['union['Sol1:Sol, 'Sol2:Sol, 'cell['Sol2:Sol], 'cell['Sol1:Sol]]], 'Sol1:Sol, 'tok.Sol, 'cell['union['cell['Sol2:Sol], 'Sol1:Sol, 'Sol1:Sol, 'tok.Sol]]] =? 'union['cell['Sol1:Sol], 'cell['Sol2:Sol], 'tok.Sol, 'Sol2:Sol, 'Sol1:Sol]
def p19 : Problem Sys3 (Sol × Sol × Sol) := .bind fun ((v_Sol1, v_Sol2, v_Sol3) : Sol × Sol × Sol) => (⟨v_Sol1, (union v_Sol2 (union v_Sol3 tok)), (union (cell (union v_Sol1 (union (cell tok) (union tok (union tok (union v_Sol3 v_Sol3)))))) (union (cell (union v_Sol1 (union v_Sol2 (union (cell v_Sol2) (cell v_Sol1))))) (union v_Sol1 (union tok (cell (union (cell v_Sol2) (union v_Sol1 (union v_Sol1 tok))))))))⟩, ⟨(union v_Sol2 (union v_Sol1 (union (cell (union tok (union v_Sol1 (cell v_Sol2)))) (union v_Sol2 v_Sol3)))), v_Sol1, (union (cell v_Sol1) (union (cell v_Sol2) (union tok (union v_Sol2 v_Sol1))))⟩)
def u19 : UnifierSet.{0, 0} (Sol × Sol × Sol) := []
theorem c19 : Unification.complete p19 u19 := by certify_comp
theorem s19 : Unification.sound p19 u19 := by certify_sound
end FuzzCHAM

