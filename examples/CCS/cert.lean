import examples.CCS.proof
import conPanna.Certification.Tactic.Certify

/-!
CCS: the certification obligations of `ccs_preserves_inv`, as `#obligations` prints them.
Completeness: the certificate narrowing stored for the claim, checked by reflection
(`certify_comp`). Soundness: each unifier, substituted into both sides, gives terms equal
modulo ACU, checked by reflection (`certify_sound`).
-/

set_option linter.style.longLine false

open Expresso Unification Narrowing

theorem CCS.ccs_preserves_inv.obligation_1 :
    Unification.complete (Narrowing.mayFire CCS.commR CCS.semP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Chan × CCS.Proc × CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.2.2.1, x.1, x.2.2.2.2.1, x.2.2.2.1, (CCS.Proc.call CCS.Const.sem).par x.2.2.2.2.2),
            ((CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp x.2.1) x.2.2.2.2.1).plus x.2.2.2.1)).par
                  (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out x.2.1) x.2.2.1).plus x.1))).par
              x.2.2.2.2.2)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_2 :
    Unification.sound (Narrowing.mayFire CCS.commR CCS.semP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Chan × CCS.Proc × CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.2.2.1, x.1, x.2.2.2.2.1, x.2.2.2.1, (CCS.Proc.call CCS.Const.sem).par x.2.2.2.2.2),
            ((CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp x.2.1) x.2.2.2.2.1).plus x.2.2.2.1)).par
                  (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out x.2.1) x.2.2.1).plus x.1))).par
              x.2.2.2.2.2)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_3 :
    Unification.complete (Narrowing.mayFire CCS.commR CCS.freeP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Chan × CCS.Proc × CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.2.2.1, x.1, x.2.2.2.2.1, x.2.2.2.1,
              (CCS.Proc.choice
                    (CCS.Choice.pre (CCS.Act.out CCS.Chan.p)
                      (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))))).par
                x.2.2.2.2.2),
            ((CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp x.2.1) x.2.2.2.2.1).plus x.2.2.2.1)).par
                  (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out x.2.1) x.2.2.1).plus x.1))).par
              x.2.2.2.2.2),
        Unification.Unifier.bind fun (x : CCS.Proc × CCS.Choice × CCS.Proc) =>
          ((CCS.Chan.p, CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem)),
              CCS.Choice.zero, x.2.2, x.2.1, x.1),
            (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp CCS.Chan.p) x.2.2).plus x.2.1)).par x.1)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_4 :
    Unification.sound (Narrowing.mayFire CCS.commR CCS.freeP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Chan × CCS.Proc × CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.2.2.1, x.1, x.2.2.2.2.1, x.2.2.2.1,
              (CCS.Proc.choice
                    (CCS.Choice.pre (CCS.Act.out CCS.Chan.p)
                      (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))))).par
                x.2.2.2.2.2),
            ((CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp x.2.1) x.2.2.2.2.1).plus x.2.2.2.1)).par
                  (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out x.2.1) x.2.2.1).plus x.1))).par
              x.2.2.2.2.2),
        Unification.Unifier.bind fun (x : CCS.Proc × CCS.Choice × CCS.Proc) =>
          ((CCS.Chan.p, CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem)),
              CCS.Choice.zero, x.2.2, x.2.1, x.1),
            (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp CCS.Chan.p) x.2.2).plus x.2.1)).par x.1)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_5 :
    Unification.complete (Narrowing.mayFire CCS.commR CCS.criticalP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Chan × CCS.Proc × CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.2.2.1, x.1, x.2.2.2.2.1, x.2.2.2.1,
              ((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                    (CCS.Proc.choice
                      (CCS.Choice.pre CCS.Act.tau
                        (CCS.Proc.choice
                          (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))))).par
                x.2.2.2.2.2),
            ((CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp x.2.1) x.2.2.2.2.1).plus x.2.2.2.1)).par
                  (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out x.2.1) x.2.2.1).plus x.1))).par
              x.2.2.2.2.2),
        Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((CCS.Chan.v, x.2.1, x.1, CCS.Proc.call CCS.Const.sem, CCS.Choice.zero,
              (CCS.Proc.choice
                    (CCS.Choice.pre CCS.Act.tau
                      (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client))))).par
                x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out CCS.Chan.v) x.2.1).plus x.1)).par x.2.2)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_6 :
    Unification.sound (Narrowing.mayFire CCS.commR CCS.criticalP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Chan × CCS.Proc × CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.2.2.1, x.1, x.2.2.2.2.1, x.2.2.2.1,
              ((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                    (CCS.Proc.choice
                      (CCS.Choice.pre CCS.Act.tau
                        (CCS.Proc.choice
                          (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))))).par
                x.2.2.2.2.2),
            ((CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp x.2.1) x.2.2.2.2.1).plus x.2.2.2.1)).par
                  (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out x.2.1) x.2.2.1).plus x.1))).par
              x.2.2.2.2.2),
        Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((CCS.Chan.v, x.2.1, x.1, CCS.Proc.call CCS.Const.sem, CCS.Choice.zero,
              (CCS.Proc.choice
                    (CCS.Choice.pre CCS.Act.tau
                      (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client))))).par
                x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out CCS.Chan.v) x.2.1).plus x.1)).par x.2.2)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_7 :
    Unification.complete (Narrowing.mayFire CCS.commR CCS.releasingP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Chan × CCS.Proc × CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.2.2.1, x.1, x.2.2.2.2.1, x.2.2.2.1,
              ((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                    (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))).par
                x.2.2.2.2.2),
            ((CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp x.2.1) x.2.2.2.2.1).plus x.2.2.2.1)).par
                  (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out x.2.1) x.2.2.1).plus x.1))).par
              x.2.2.2.2.2),
        Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((CCS.Chan.v, x.2.1, x.1, CCS.Proc.call CCS.Const.sem, CCS.Choice.zero,
              (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client))).par x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out CCS.Chan.v) x.2.1).plus x.1)).par x.2.2),
        Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((CCS.Chan.v, CCS.Proc.call CCS.Const.client, CCS.Choice.zero, x.2.1, x.1,
              (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) x.2.1).plus x.1)).par x.2.2),
        Unification.Unifier.bind fun (x : CCS.Proc) =>
          ((CCS.Chan.v, CCS.Proc.call CCS.Const.client, CCS.Choice.zero, CCS.Proc.call CCS.Const.sem, CCS.Choice.zero,
              x),
            x)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_8 :
    Unification.sound (Narrowing.mayFire CCS.commR CCS.releasingP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Chan × CCS.Proc × CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.2.2.1, x.1, x.2.2.2.2.1, x.2.2.2.1,
              ((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                    (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))).par
                x.2.2.2.2.2),
            ((CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp x.2.1) x.2.2.2.2.1).plus x.2.2.2.1)).par
                  (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out x.2.1) x.2.2.1).plus x.1))).par
              x.2.2.2.2.2),
        Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((CCS.Chan.v, x.2.1, x.1, CCS.Proc.call CCS.Const.sem, CCS.Choice.zero,
              (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client))).par x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.out CCS.Chan.v) x.2.1).plus x.1)).par x.2.2),
        Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((CCS.Chan.v, CCS.Proc.call CCS.Const.client, CCS.Choice.zero, x.2.1, x.1,
              (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) x.2.1).plus x.1)).par x.2.2),
        Unification.Unifier.bind fun (x : CCS.Proc) =>
          ((CCS.Chan.v, CCS.Proc.call CCS.Const.client, CCS.Choice.zero, CCS.Proc.call CCS.Const.sem, CCS.Choice.zero,
              x),
            x)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_9 :
    Unification.complete (Narrowing.mayFire CCS.tauR CCS.semP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.1, (CCS.Proc.call CCS.Const.sem).par x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre CCS.Act.tau x.2.1).plus x.1)).par x.2.2)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_10 :
    Unification.sound (Narrowing.mayFire CCS.tauR CCS.semP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.1, (CCS.Proc.call CCS.Const.sem).par x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre CCS.Act.tau x.2.1).plus x.1)).par x.2.2)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_11 :
    Unification.complete (Narrowing.mayFire CCS.tauR CCS.freeP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.1,
              (CCS.Proc.choice
                    (CCS.Choice.pre (CCS.Act.out CCS.Chan.p)
                      (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))))).par
                x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre CCS.Act.tau x.2.1).plus x.1)).par x.2.2)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_12 :
    Unification.sound (Narrowing.mayFire CCS.tauR CCS.freeP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.1,
              (CCS.Proc.choice
                    (CCS.Choice.pre (CCS.Act.out CCS.Chan.p)
                      (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))))).par
                x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre CCS.Act.tau x.2.1).plus x.1)).par x.2.2)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_13 :
    Unification.complete (Narrowing.mayFire CCS.tauR CCS.criticalP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.1,
              ((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                    (CCS.Proc.choice
                      (CCS.Choice.pre CCS.Act.tau
                        (CCS.Proc.choice
                          (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))))).par
                x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre CCS.Act.tau x.2.1).plus x.1)).par x.2.2),
        Unification.Unifier.bind fun (x : CCS.Proc) =>
          ((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)), CCS.Choice.zero,
              (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par x),
            x)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_14 :
    Unification.sound (Narrowing.mayFire CCS.tauR CCS.criticalP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.1,
              ((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                    (CCS.Proc.choice
                      (CCS.Choice.pre CCS.Act.tau
                        (CCS.Proc.choice
                          (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))))).par
                x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre CCS.Act.tau x.2.1).plus x.1)).par x.2.2),
        Unification.Unifier.bind fun (x : CCS.Proc) =>
          ((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)), CCS.Choice.zero,
              (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par x),
            x)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_15 :
    Unification.complete (Narrowing.mayFire CCS.tauR CCS.releasingP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.1,
              ((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                    (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))).par
                x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre CCS.Act.tau x.2.1).plus x.1)).par x.2.2)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_16 :
    Unification.sound (Narrowing.mayFire CCS.tauR CCS.releasingP)
      [Unification.Unifier.bind fun (x : CCS.Choice × CCS.Proc × CCS.Proc) =>
          ((x.2.1, x.1,
              ((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                    (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))).par
                x.2.2),
            (CCS.Proc.choice ((CCS.Choice.pre CCS.Act.tau x.2.1).plus x.1)).par x.2.2)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_17 :
    Unification.complete (Narrowing.mayFire CCS.semR CCS.semP)
      [Unification.Unifier.bind fun (x : CCS.Proc) => (x, x)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_18 :
    Unification.sound (Narrowing.mayFire CCS.semR CCS.semP)
      [Unification.Unifier.bind fun (x : CCS.Proc) => (x, x)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_19 :
    Unification.complete (Narrowing.mayFire CCS.semR CCS.freeP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          ((CCS.Proc.choice
                  (CCS.Choice.pre (CCS.Act.out CCS.Chan.p)
                    (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))))).par
              x,
            (CCS.Proc.call CCS.Const.sem).par x)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_20 :
    Unification.sound (Narrowing.mayFire CCS.semR CCS.freeP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          ((CCS.Proc.choice
                  (CCS.Choice.pre (CCS.Act.out CCS.Chan.p)
                    (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))))).par
              x,
            (CCS.Proc.call CCS.Const.sem).par x)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_21 :
    Unification.complete (Narrowing.mayFire CCS.semR CCS.criticalP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          (((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                  (CCS.Proc.choice
                    (CCS.Choice.pre CCS.Act.tau
                      (CCS.Proc.choice
                        (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))))).par
              x,
            (CCS.Proc.call CCS.Const.sem).par x)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_22 :
    Unification.sound (Narrowing.mayFire CCS.semR CCS.criticalP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          (((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                  (CCS.Proc.choice
                    (CCS.Choice.pre CCS.Act.tau
                      (CCS.Proc.choice
                        (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))))).par
              x,
            (CCS.Proc.call CCS.Const.sem).par x)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_23 :
    Unification.complete (Narrowing.mayFire CCS.semR CCS.releasingP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          (((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                  (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))).par
              x,
            (CCS.Proc.call CCS.Const.sem).par x)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_24 :
    Unification.sound (Narrowing.mayFire CCS.semR CCS.releasingP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          (((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                  (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))).par
              x,
            (CCS.Proc.call CCS.Const.sem).par x)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_25 :
    Unification.complete (Narrowing.mayFire CCS.clientR CCS.semP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          ((CCS.Proc.call CCS.Const.sem).par x, (CCS.Proc.call CCS.Const.client).par x)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_26 :
    Unification.sound (Narrowing.mayFire CCS.clientR CCS.semP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          ((CCS.Proc.call CCS.Const.sem).par x, (CCS.Proc.call CCS.Const.client).par x)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_27 :
    Unification.complete (Narrowing.mayFire CCS.clientR CCS.freeP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          ((CCS.Proc.choice
                  (CCS.Choice.pre (CCS.Act.out CCS.Chan.p)
                    (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))))).par
              x,
            (CCS.Proc.call CCS.Const.client).par x)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_28 :
    Unification.sound (Narrowing.mayFire CCS.clientR CCS.freeP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          ((CCS.Proc.choice
                  (CCS.Choice.pre (CCS.Act.out CCS.Chan.p)
                    (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))))).par
              x,
            (CCS.Proc.call CCS.Const.client).par x)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_29 :
    Unification.complete (Narrowing.mayFire CCS.clientR CCS.criticalP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          (((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                  (CCS.Proc.choice
                    (CCS.Choice.pre CCS.Act.tau
                      (CCS.Proc.choice
                        (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))))).par
              x,
            (CCS.Proc.call CCS.Const.client).par x)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_30 :
    Unification.sound (Narrowing.mayFire CCS.clientR CCS.criticalP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          (((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                  (CCS.Proc.choice
                    (CCS.Choice.pre CCS.Act.tau
                      (CCS.Proc.choice
                        (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))))).par
              x,
            (CCS.Proc.call CCS.Const.client).par x)] := by
  certify_sound

theorem CCS.ccs_preserves_inv.obligation_31 :
    Unification.complete (Narrowing.mayFire CCS.clientR CCS.releasingP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          (((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                  (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))).par
              x,
            (CCS.Proc.call CCS.Const.client).par x)] := by
  certify_comp

theorem CCS.ccs_preserves_inv.obligation_32 :
    Unification.sound (Narrowing.mayFire CCS.clientR CCS.releasingP)
      [Unification.Unifier.bind fun (x : CCS.Proc) =>
          (((CCS.Proc.choice (CCS.Choice.pre (CCS.Act.inp CCS.Chan.v) (CCS.Proc.call CCS.Const.sem))).par
                  (CCS.Proc.choice (CCS.Choice.pre (CCS.Act.out CCS.Chan.v) (CCS.Proc.call CCS.Const.client)))).par
              x,
            (CCS.Proc.call CCS.Const.client).par x)] := by
  certify_sound
