import examples.German.proof
import conPanna.Certification.Tactic.Certify

/-!
German: the certification obligations of `sendInvAck_inv`, as `#obligations` prints them (one file
per rule). Completeness by `certify_comp`, soundness by `certify_sound`.
-/

set_option linter.style.longLine false

open Expresso Unification Narrowing

namespace German

theorem German.sendInvAck_inv.obligation_1 :
    Unification.complete (Narrowing.mayFire sendInvAck freeP)
      [Unification.Unifier.bind fun (x : ℕ × CacheState × Req × Cmd × ℕ × Oids × Oids × Items) =>
          ((x.1, x.2.1, x.2.2.1,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.1, ptr := x.2.2.2.2.1, exGntd := false, shr := x.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.1 })).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.inv, ch3 := Ack.noAck })).union
              x.2.2.2.2.2.2.2)] := by
  certify_comp

theorem German.sendInvAck_inv.obligation_2 :
    Unification.sound (Narrowing.mayFire sendInvAck freeP)
      [Unification.Unifier.bind fun (x : ℕ × CacheState × Req × Cmd × ℕ × Oids × Oids × Items) =>
          ((x.1, x.2.1, x.2.2.1,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.1, ptr := x.2.2.2.2.1, exGntd := false, shr := x.2.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.1 })).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.inv, ch3 := Ack.noAck })).union
              x.2.2.2.2.2.2.2)] := by
  certify_sound

theorem German.sendInvAck_inv.obligation_3 :
    Unification.complete (Narrowing.mayFire sendInvAck ownE)
      [Unification.Unifier.bind fun (x : ℕ × CacheState × Req × ℕ × Req × Cmd × ℕ × Oids × Items) =>
          ((x.1, x.2.1, x.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.1, ch2 := Gnt.noGnt,
                            ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.1,
                          inv := x.2.2.2.2.2.2.2.1 }))).union
                x.2.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.inv, ch3 := Ack.noAck })).union
              x.2.2.2.2.2.2.2.2)] := by
  certify_comp

theorem German.sendInvAck_inv.obligation_4 :
    Unification.sound (Narrowing.mayFire sendInvAck ownE)
      [Unification.Unifier.bind fun (x : ℕ × CacheState × Req × ℕ × Req × Cmd × ℕ × Oids × Items) =>
          ((x.1, x.2.1, x.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.1, ch2 := Gnt.noGnt,
                            ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.1,
                          inv := x.2.2.2.2.2.2.2.1 }))).union
                x.2.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.inv, ch3 := Ack.noAck })).union
              x.2.2.2.2.2.2.2.2)] := by
  certify_sound

theorem German.sendInvAck_inv.obligation_5 :
    Unification.complete (Narrowing.mayFire sendInvAck ownG)
      [Unification.Unifier.bind fun (x : ℕ × CacheState × Req × ℕ × Req × Cmd × ℕ × Oids × Items) =>
          ((x.1, x.2.1, x.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.1, ch2 := Gnt.gntE,
                            ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.1,
                          inv := x.2.2.2.2.2.2.2.1 }))).union
                x.2.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.inv, ch3 := Ack.noAck })).union
              x.2.2.2.2.2.2.2.2)] := by
  certify_comp

theorem German.sendInvAck_inv.obligation_6 :
    Unification.sound (Narrowing.mayFire sendInvAck ownG)
      [Unification.Unifier.bind fun (x : ℕ × CacheState × Req × ℕ × Req × Cmd × ℕ × Oids × Items) =>
          ((x.1, x.2.1, x.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.1, ch2 := Gnt.gntE,
                            ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.1,
                          inv := x.2.2.2.2.2.2.2.1 }))).union
                x.2.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.inv, ch3 := Ack.noAck })).union
              x.2.2.2.2.2.2.2.2)] := by
  certify_sound

theorem German.sendInvAck_inv.obligation_7 :
    Unification.complete (Narrowing.mayFire sendInvAck ownInv)
      [Unification.Unifier.bind fun (x : ℕ × CacheState × Req × ℕ × Req × Cmd × ℕ × Items) =>
          ((x.1, x.2.1, x.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.1, ch2 := Gnt.inv,
                            ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.1,
                          inv := Oids.empty }))).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.inv, ch3 := Ack.noAck })).union
              x.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : Items × ℕ × Req × Cmd × ℕ) =>
          ((x.2.1, CacheState.exclusive, x.2.2.1,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.1, ptr := x.2.2.2.2, exGntd := true, shr := Oids.single x.2.1,
                        inv := Oids.empty })).union
                x.1),
            x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1, x.1)] := by
  certify_comp

theorem German.sendInvAck_inv.obligation_8 :
    Unification.sound (Narrowing.mayFire sendInvAck ownInv)
      [Unification.Unifier.bind fun (x : ℕ × CacheState × Req × ℕ × Req × Cmd × ℕ × Items) =>
          ((x.1, x.2.1, x.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.1, ch2 := Gnt.inv,
                            ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.1,
                          inv := Oids.empty }))).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.inv, ch3 := Ack.noAck })).union
              x.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : Items × ℕ × Req × Cmd × ℕ) =>
          ((x.2.1, CacheState.exclusive, x.2.2.1,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.1, ptr := x.2.2.2.2, exGntd := true, shr := Oids.single x.2.1,
                        inv := Oids.empty })).union
                x.1),
            x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1, x.1)] := by
  certify_sound

theorem German.sendInvAck_inv.obligation_9 :
    Unification.complete (Narrowing.mayFire sendInvAck ownAck)
      [Unification.Unifier.bind fun (x : ℕ × CacheState × Req × ℕ × Req × Cmd × ℕ × Items) =>
          ((x.1, x.2.1, x.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.1, ch2 := Gnt.noGnt,
                            ch3 := Ack.invAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.1,
                          inv := Oids.empty }))).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.inv, ch3 := Ack.noAck })).union
              x.2.2.2.2.2.2.2)] := by
  certify_comp

theorem German.sendInvAck_inv.obligation_10 :
    Unification.sound (Narrowing.mayFire sendInvAck ownAck)
      [Unification.Unifier.bind fun (x : ℕ × CacheState × Req × ℕ × Req × Cmd × ℕ × Items) =>
          ((x.1, x.2.1, x.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.1, ch2 := Gnt.noGnt,
                            ch3 := Ack.invAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.1,
                          inv := Oids.empty }))).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := x.2.2.1, ch2 := Gnt.inv, ch3 := Ack.noAck })).union
              x.2.2.2.2.2.2.2)] := by
  certify_sound

end German
