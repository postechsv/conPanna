import examples.German.proof
import conPanna.Certification.Tactic.Certify

/-!
German: the certification obligations of `sendGntSS_inv`, as `#obligations` prints them (one file
per rule). Completeness by `certify_comp`, soundness by `certify_sound`.
-/

set_option linter.style.longLine false

open Expresso Unification Narrowing

namespace German

theorem German.sendGntSS_inv.obligation_1 :
    Unification.complete (Narrowing.mayFire sendGntSS freeP)
      [Unification.Unifier.bind fun (x : ℕ × Oids × Items × CacheState × Req × Ack × Oids × Oids × Cmd × ℕ × Oids) =>
          ((x.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.2.2.2.1, exGntd := false,
                        shr := x.2.2.2.2.2.2.2.2.2.2, inv := x.2.1 })).union
                x.2.2.1),
            x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2, x.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.1, ch1 := x.2.2.2.2.1, ch2 := Gnt.noGnt,
                          ch3 := x.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.cmdS, ptr := x.1, exGntd := false, shr := (Oids.single x.1).union x.2.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.1 }))).union
              x.2.2.1),
        Unification.Unifier.bind fun (x : Items × CacheState × Req × Ack × Oids × ℕ × Oids) =>
          ((x.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.1), Cmd.cmdS, x.2.2.2.2.2.1,
            (Oids.single x.2.2.2.2.2.1).union x.2.2.2.2.1, x.2.2.2.2.2.2,
            (Items.single
                  (Item.cache
                    { id := x.2.2.2.2.2.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.noGnt, ch3 := x.2.2.2.1 })).union
              x.1)] := by
  certify_comp

theorem German.sendGntSS_inv.obligation_2 :
    Unification.sound (Narrowing.mayFire sendGntSS freeP)
      [Unification.Unifier.bind fun (x : ℕ × Oids × Items × CacheState × Req × Ack × Oids × Oids × Cmd × ℕ × Oids) =>
          ((x.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.2.2.2.1, exGntd := false,
                        shr := x.2.2.2.2.2.2.2.2.2.2, inv := x.2.1 })).union
                x.2.2.1),
            x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2, x.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.1, ch1 := x.2.2.2.2.1, ch2 := Gnt.noGnt,
                          ch3 := x.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.cmdS, ptr := x.1, exGntd := false, shr := (Oids.single x.1).union x.2.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.1 }))).union
              x.2.2.1),
        Unification.Unifier.bind fun (x : Items × CacheState × Req × Ack × Oids × ℕ × Oids) =>
          ((x.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.1), Cmd.cmdS, x.2.2.2.2.2.1,
            (Oids.single x.2.2.2.2.2.1).union x.2.2.2.2.1, x.2.2.2.2.2.2,
            (Items.single
                  (Item.cache
                    { id := x.2.2.2.2.2.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.noGnt, ch3 := x.2.2.2.1 })).union
              x.1)] := by
  certify_sound

theorem German.sendGntSS_inv.obligation_3 :
    Unification.complete (Narrowing.mayFire sendGntSS ownE)
      [Unification.Unifier.bind fun (x : ℕ × ℕ × Oids × Items × CacheState × Req × Ack × Oids × Oids × ℕ × Req × Cmd) =>
          ((x.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.2.2.2.2.2.2.1,
                            ch2 := Gnt.noGnt, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.2.2.2.2.2.2, ptr := x.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.1 }))).union
                x.2.2.2.1),
            x.2.2.2.2.2.2.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.1, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.noGnt,
                          ch3 := x.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.cmdS, ptr := x.1, exGntd := false, shr := (Oids.single x.1).union x.2.2.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.1),
        Unification.Unifier.bind fun (x : Oids × Oids × ℕ × Req × Cmd × ℕ × Oids × Items) =>
          ((x.2.2.1, x.1, x.2.1, CacheState.exclusive, x.2.2.2.1, Ack.noAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.1, ptr := x.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.1,
                        inv := x.2.2.2.2.2.2.1 })).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.1, x.2.2.2.1,
            (Items.single
                  (Item.dir
                    { cmd := Cmd.cmdS, ptr := x.2.2.1, exGntd := false, shr := (Oids.single x.2.2.1).union x.1,
                      inv := x.2.1 })).union
              x.2.2.2.2.2.2.2)] := by
  certify_comp

theorem German.sendGntSS_inv.obligation_4 :
    Unification.sound (Narrowing.mayFire sendGntSS ownE)
      [Unification.Unifier.bind fun (x : ℕ × ℕ × Oids × Items × CacheState × Req × Ack × Oids × Oids × ℕ × Req × Cmd) =>
          ((x.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.2.2.2.2.2.2.1,
                            ch2 := Gnt.noGnt, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.2.2.2.2.2.2, ptr := x.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.1 }))).union
                x.2.2.2.1),
            x.2.2.2.2.2.2.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.1, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.noGnt,
                          ch3 := x.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.cmdS, ptr := x.1, exGntd := false, shr := (Oids.single x.1).union x.2.2.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.1),
        Unification.Unifier.bind fun (x : Oids × Oids × ℕ × Req × Cmd × ℕ × Oids × Items) =>
          ((x.2.2.1, x.1, x.2.1, CacheState.exclusive, x.2.2.2.1, Ack.noAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.1, ptr := x.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.1,
                        inv := x.2.2.2.2.2.2.1 })).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.1, x.2.2.2.1,
            (Items.single
                  (Item.dir
                    { cmd := Cmd.cmdS, ptr := x.2.2.1, exGntd := false, shr := (Oids.single x.2.2.1).union x.1,
                      inv := x.2.1 })).union
              x.2.2.2.2.2.2.2)] := by
  certify_sound

theorem German.sendGntSS_inv.obligation_5 :
    Unification.complete (Narrowing.mayFire sendGntSS ownG)
      [Unification.Unifier.bind fun (x : ℕ × ℕ × Oids × Items × CacheState × Req × Ack × Oids × Oids × ℕ × Req × Cmd) =>
          ((x.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.2.2.2.2.2.2.1,
                            ch2 := Gnt.gntE, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.2.2.2.2.2.2, ptr := x.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.1 }))).union
                x.2.2.2.1),
            x.2.2.2.2.2.2.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.1, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.noGnt,
                          ch3 := x.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.cmdS, ptr := x.1, exGntd := false, shr := (Oids.single x.1).union x.2.2.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.1)] := by
  certify_comp

theorem German.sendGntSS_inv.obligation_6 :
    Unification.sound (Narrowing.mayFire sendGntSS ownG)
      [Unification.Unifier.bind fun (x : ℕ × ℕ × Oids × Items × CacheState × Req × Ack × Oids × Oids × ℕ × Req × Cmd) =>
          ((x.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.2.2.2.2.2.2.1,
                            ch2 := Gnt.gntE, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.2.2.2.2.2.2, ptr := x.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.1 }))).union
                x.2.2.2.1),
            x.2.2.2.2.2.2.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.1, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.noGnt,
                          ch3 := x.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.cmdS, ptr := x.1, exGntd := false, shr := (Oids.single x.1).union x.2.2.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.1)] := by
  certify_sound

theorem German.sendGntSS_inv.obligation_7 :
    Unification.complete (Narrowing.mayFire sendGntSS ownInv)
      [Unification.Unifier.bind fun (x : ℕ × ℕ × Items × CacheState × Req × Ack × Oids × Oids × ℕ × Req × Cmd) =>
          ((x.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.2.2.2.2.2.1,
                            ch2 := Gnt.inv, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.2.2.2.2.2, ptr := x.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.1, inv := Oids.empty }))).union
                x.2.2.1),
            x.2.2.2.2.2.2.2.2.2.2, x.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.1, ch1 := x.2.2.2.2.1, ch2 := Gnt.noGnt,
                          ch3 := x.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.cmdS, ptr := x.1, exGntd := false, shr := (Oids.single x.1).union x.2.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.1 }))).union
              x.2.2.1)] := by
  certify_comp

theorem German.sendGntSS_inv.obligation_8 :
    Unification.sound (Narrowing.mayFire sendGntSS ownInv)
      [Unification.Unifier.bind fun (x : ℕ × ℕ × Items × CacheState × Req × Ack × Oids × Oids × ℕ × Req × Cmd) =>
          ((x.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.2.2.2.2.2.1,
                            ch2 := Gnt.inv, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.2.2.2.2.2, ptr := x.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.1, inv := Oids.empty }))).union
                x.2.2.1),
            x.2.2.2.2.2.2.2.2.2.2, x.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.1, ch1 := x.2.2.2.2.1, ch2 := Gnt.noGnt,
                          ch3 := x.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.cmdS, ptr := x.1, exGntd := false, shr := (Oids.single x.1).union x.2.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.1 }))).union
              x.2.2.1)] := by
  certify_sound

theorem German.sendGntSS_inv.obligation_9 :
    Unification.complete (Narrowing.mayFire sendGntSS ownAck)
      [Unification.Unifier.bind fun (x : ℕ × ℕ × Items × CacheState × Req × Ack × Oids × Oids × ℕ × Req × Cmd) =>
          ((x.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.2.2.2.2.2.1,
                            ch2 := Gnt.noGnt, ch3 := Ack.invAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.2.2.2.2.2, ptr := x.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.1, inv := Oids.empty }))).union
                x.2.2.1),
            x.2.2.2.2.2.2.2.2.2.2, x.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.1, ch1 := x.2.2.2.2.1, ch2 := Gnt.noGnt,
                          ch3 := x.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.cmdS, ptr := x.1, exGntd := false, shr := (Oids.single x.1).union x.2.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.1 }))).union
              x.2.2.1),
        Unification.Unifier.bind fun (x : Oids × Oids × ℕ × Req × Cmd × ℕ × Items) =>
          ((x.2.2.1, x.1, x.2.1, CacheState.invalid, x.2.2.2.1, Ack.invAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.1, ptr := x.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.1,
                        inv := Oids.empty })).union
                x.2.2.2.2.2.2),
            x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.1, x.2.2.2.1,
            (Items.single
                  (Item.dir
                    { cmd := Cmd.cmdS, ptr := x.2.2.1, exGntd := false, shr := (Oids.single x.2.2.1).union x.1,
                      inv := x.2.1 })).union
              x.2.2.2.2.2.2)] := by
  certify_comp

theorem German.sendGntSS_inv.obligation_10 :
    Unification.sound (Narrowing.mayFire sendGntSS ownAck)
      [Unification.Unifier.bind fun (x : ℕ × ℕ × Items × CacheState × Req × Ack × Oids × Oids × ℕ × Req × Cmd) =>
          ((x.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.2.2.2.2.2.1,
                            ch2 := Gnt.noGnt, ch3 := Ack.invAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.2.2.2.2.2, ptr := x.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.1, inv := Oids.empty }))).union
                x.2.2.1),
            x.2.2.2.2.2.2.2.2.2.2, x.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.1, ch1 := x.2.2.2.2.1, ch2 := Gnt.noGnt,
                          ch3 := x.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.cmdS, ptr := x.1, exGntd := false, shr := (Oids.single x.1).union x.2.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.1 }))).union
              x.2.2.1),
        Unification.Unifier.bind fun (x : Oids × Oids × ℕ × Req × Cmd × ℕ × Items) =>
          ((x.2.2.1, x.1, x.2.1, CacheState.invalid, x.2.2.2.1, Ack.invAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.1, ptr := x.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.1,
                        inv := Oids.empty })).union
                x.2.2.2.2.2.2),
            x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.1, x.2.2.2.1,
            (Items.single
                  (Item.dir
                    { cmd := Cmd.cmdS, ptr := x.2.2.1, exGntd := false, shr := (Oids.single x.2.2.1).union x.1,
                      inv := x.2.1 })).union
              x.2.2.2.2.2.2)] := by
  certify_sound

end German
