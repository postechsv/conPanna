import examples.Cham.proof
import conPanna.Certification.Tactic.Certify

/-!
The membrane machine: the certification obligations of `cham_preserves_inv`, as
`#obligations` prints them. Completeness: the certificate narrowing stored for the claim,
checked by reflection (`certify_comp`). Soundness: each unifier, substituted into both sides,
gives terms equal modulo ACU, checked by reflection (`certify_sound`).
-/

set_option linter.style.longLine false

open Expresso Unification Narrowing

theorem Cham.cham_preserves_inv.obligation_1 :
    Unification.complete (Narrowing.mayFire Cham.enterR Cham.cellP)
      [Unification.Unifier.bind fun (x : Cham.Solution × Cham.Solution × Cham.Solution) =>
          ((x.1, x.2.1.cell.union x.2.2), x.2.1, (x.1.cell.union Cham.Solution.tok).union x.2.2),
        Unification.Unifier.bind fun (x : Cham.Solution × Cham.Solution) =>
          ((x.2, x.1), x.2, Cham.Solution.tok.union x.1)] := by
  certify_comp

theorem Cham.cham_preserves_inv.obligation_2 :
    Unification.sound (Narrowing.mayFire Cham.enterR Cham.cellP)
      [Unification.Unifier.bind fun (x : Cham.Solution × Cham.Solution × Cham.Solution) =>
          ((x.1, x.2.1.cell.union x.2.2), x.2.1, (x.1.cell.union Cham.Solution.tok).union x.2.2),
        Unification.Unifier.bind fun (x : Cham.Solution × Cham.Solution) =>
          ((x.2, x.1), x.2, Cham.Solution.tok.union x.1)] := by
  certify_sound

theorem Cham.cham_preserves_inv.obligation_3 :
    Unification.complete (Narrowing.mayFire Cham.exitR Cham.cellP)
      [Unification.Unifier.bind fun (x : Cham.Solution × Cham.Solution × Cham.Solution) =>
          ((x.1, x.2.1.cell.union x.2.2), x.2.1, (Cham.Solution.tok.union x.1).cell.union x.2.2),
        Unification.Unifier.bind fun (x : Cham.Solution × Cham.Solution) =>
          ((x.1, x.2), Cham.Solution.tok.union x.1, x.2)] := by
  certify_comp

theorem Cham.cham_preserves_inv.obligation_4 :
    Unification.sound (Narrowing.mayFire Cham.exitR Cham.cellP)
      [Unification.Unifier.bind fun (x : Cham.Solution × Cham.Solution × Cham.Solution) =>
          ((x.1, x.2.1.cell.union x.2.2), x.2.1, (Cham.Solution.tok.union x.1).cell.union x.2.2),
        Unification.Unifier.bind fun (x : Cham.Solution × Cham.Solution) =>
          ((x.1, x.2), Cham.Solution.tok.union x.1, x.2)] := by
  certify_sound
