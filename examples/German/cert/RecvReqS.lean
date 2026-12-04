import examples.German.proof
import conPanna.Certification.Tactic.Certify

/-!
German: the certification obligations of `recvReqS_inv`, as `#obligations` prints them (one file
per rule). Completeness by `certify_comp`, soundness by `certify_sound`.
-/

set_option linter.style.longLine false

open Expresso Unification Narrowing

namespace German

theorem German.recvReqS_inv.obligation_1 :
    Unification.complete (Narrowing.mayFire recvReqS freeP)
      [Unification.Unifier.bind
          fun (x : ℕ × ℕ × Oids × Oids × Items × CacheState × Gnt × Ack × ℕ × Bool × Oids × Oids × Cmd) =>
          ((x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.1,
              x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.2.2.2.2.2.2.2, ptr := x.2.1, exGntd := false, shr := x.2.2.1,
                        inv := x.2.2.2.1 })).union
                x.2.2.2.2.1),
            x.2.2.2.2.2.2.2.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.2.2.2.1,
                          ch3 := x.2.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.idle, ptr := x.2.2.2.2.2.2.2.2.1, exGntd := x.2.2.2.2.2.2.2.2.2.1,
                        shr := x.2.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.2.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.2.1),
        Unification.Unifier.bind fun (x : Items × ℕ × CacheState × Gnt × Ack × ℕ × Oids × Oids) =>
          ((x.2.2.2.2.2.1, false, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.1),
            Cmd.idle, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2,
            (Items.single
                  (Item.cache
                    { id := x.2.1, state := x.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.1, ch3 := x.2.2.2.2.1 })).union
              x.1)] := by
  certify_comp

theorem German.recvReqS_inv.obligation_2 :
    Unification.sound (Narrowing.mayFire recvReqS freeP)
      [Unification.Unifier.bind
          fun (x : ℕ × ℕ × Oids × Oids × Items × CacheState × Gnt × Ack × ℕ × Bool × Oids × Oids × Cmd) =>
          ((x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.1,
              x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.2.2.2.2.2.2.2, ptr := x.2.1, exGntd := false, shr := x.2.2.1,
                        inv := x.2.2.2.1 })).union
                x.2.2.2.2.1),
            x.2.2.2.2.2.2.2.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.2.2.2.1,
                          ch3 := x.2.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.idle, ptr := x.2.2.2.2.2.2.2.2.1, exGntd := x.2.2.2.2.2.2.2.2.2.1,
                        shr := x.2.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.2.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.2.1),
        Unification.Unifier.bind fun (x : Items × ℕ × CacheState × Gnt × Ack × ℕ × Oids × Oids) =>
          ((x.2.2.2.2.2.1, false, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.1),
            Cmd.idle, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2,
            (Items.single
                  (Item.cache
                    { id := x.2.1, state := x.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.1, ch3 := x.2.2.2.2.1 })).union
              x.1)] := by
  certify_sound

theorem German.recvReqS_inv.obligation_3 :
    Unification.complete (Narrowing.mayFire recvReqS ownE)
      [Unification.Unifier.bind
          fun (x : ℕ × Req × Cmd × ℕ × Oids × Items × CacheState × Gnt × Ack × ℕ × Bool × Oids × Oids × ℕ) =>
          ((x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.1,
              x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.2.2.2.2, state := CacheState.exclusive, ch1 := x.2.1,
                            ch2 := Gnt.noGnt, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.1, ptr := x.2.2.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.2.2.2.2, inv := x.2.2.2.2.1 }))).union
                x.2.2.2.2.2.1),
            x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2, x.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.2.2.2.2.1,
                          ch3 := x.2.2.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.idle, ptr := x.2.2.2.2.2.2.2.2.2.1, exGntd := x.2.2.2.2.2.2.2.2.2.2.1,
                        shr := x.2.2.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.2.2.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.2.2.1),
        Unification.Unifier.bind fun (x : ℕ × Bool × Oids × Oids × ℕ × Cmd × ℕ × Oids × Items) =>
          ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, CacheState.exclusive, Gnt.noGnt, Ack.noAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.1 })).union
                x.2.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.1, Req.reqS,
            (Items.single
                  (Item.dir { cmd := Cmd.idle, ptr := x.1, exGntd := x.2.1, shr := x.2.2.1, inv := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : ℕ × CacheState × Gnt × Ack × ℕ × Req × ℕ × Oids × Items) =>
          ((x.2.2.2.2.2.2.1, true, Oids.single x.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.1, x.2.1, x.2.2.1, x.2.2.2.1,
              (Items.single
                    (Item.cache
                      { id := x.2.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.noGnt,
                        ch3 := Ack.noAck })).union
                x.2.2.2.2.2.2.2.2),
            Cmd.idle, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := Req.reqS, ch2 := x.2.2.1, ch3 := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : Items × ℕ × ℕ × Oids) =>
          ((x.2.2.1, true, Oids.single x.2.1, x.2.2.2, x.2.1, CacheState.exclusive, Gnt.noGnt, Ack.noAck, x.1),
            Cmd.idle, x.2.2.1, x.2.2.2, x.2.1, Req.reqS, x.1)] := by
  certify_comp

theorem German.recvReqS_inv.obligation_4 :
    Unification.sound (Narrowing.mayFire recvReqS ownE)
      [Unification.Unifier.bind
          fun (x : ℕ × Req × Cmd × ℕ × Oids × Items × CacheState × Gnt × Ack × ℕ × Bool × Oids × Oids × ℕ) =>
          ((x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.1,
              x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.2.2.2.2, state := CacheState.exclusive, ch1 := x.2.1,
                            ch2 := Gnt.noGnt, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.1, ptr := x.2.2.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.2.2.2.2, inv := x.2.2.2.2.1 }))).union
                x.2.2.2.2.2.1),
            x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2, x.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.2.2.2.2.1,
                          ch3 := x.2.2.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.idle, ptr := x.2.2.2.2.2.2.2.2.2.1, exGntd := x.2.2.2.2.2.2.2.2.2.2.1,
                        shr := x.2.2.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.2.2.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.2.2.1),
        Unification.Unifier.bind fun (x : ℕ × Bool × Oids × Oids × ℕ × Cmd × ℕ × Oids × Items) =>
          ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, CacheState.exclusive, Gnt.noGnt, Ack.noAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.1 })).union
                x.2.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.1, Req.reqS,
            (Items.single
                  (Item.dir { cmd := Cmd.idle, ptr := x.1, exGntd := x.2.1, shr := x.2.2.1, inv := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : ℕ × CacheState × Gnt × Ack × ℕ × Req × ℕ × Oids × Items) =>
          ((x.2.2.2.2.2.2.1, true, Oids.single x.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.1, x.2.1, x.2.2.1, x.2.2.2.1,
              (Items.single
                    (Item.cache
                      { id := x.2.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.noGnt,
                        ch3 := Ack.noAck })).union
                x.2.2.2.2.2.2.2.2),
            Cmd.idle, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := Req.reqS, ch2 := x.2.2.1, ch3 := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : Items × ℕ × ℕ × Oids) =>
          ((x.2.2.1, true, Oids.single x.2.1, x.2.2.2, x.2.1, CacheState.exclusive, Gnt.noGnt, Ack.noAck, x.1),
            Cmd.idle, x.2.2.1, x.2.2.2, x.2.1, Req.reqS, x.1)] := by
  certify_sound

theorem German.recvReqS_inv.obligation_5 :
    Unification.complete (Narrowing.mayFire recvReqS ownG)
      [Unification.Unifier.bind
          fun (x : ℕ × Req × Cmd × ℕ × Oids × Items × CacheState × Gnt × Ack × ℕ × Bool × Oids × Oids × ℕ) =>
          ((x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.1,
              x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.2.2.2.2, state := CacheState.invalid, ch1 := x.2.1,
                            ch2 := Gnt.gntE, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.1, ptr := x.2.2.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.2.2.2.2, inv := x.2.2.2.2.1 }))).union
                x.2.2.2.2.2.1),
            x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2, x.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.2.2.2.2.1,
                          ch3 := x.2.2.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.idle, ptr := x.2.2.2.2.2.2.2.2.2.1, exGntd := x.2.2.2.2.2.2.2.2.2.2.1,
                        shr := x.2.2.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.2.2.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.2.2.1),
        Unification.Unifier.bind fun (x : ℕ × Bool × Oids × Oids × ℕ × Cmd × ℕ × Oids × Items) =>
          ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, CacheState.invalid, Gnt.gntE, Ack.noAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.1 })).union
                x.2.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.1, Req.reqS,
            (Items.single
                  (Item.dir { cmd := Cmd.idle, ptr := x.1, exGntd := x.2.1, shr := x.2.2.1, inv := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : ℕ × CacheState × Gnt × Ack × ℕ × Req × ℕ × Oids × Items) =>
          ((x.2.2.2.2.2.2.1, true, Oids.single x.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.1, x.2.1, x.2.2.1, x.2.2.2.1,
              (Items.single
                    (Item.cache
                      { id := x.2.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.gntE,
                        ch3 := Ack.noAck })).union
                x.2.2.2.2.2.2.2.2),
            Cmd.idle, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := Req.reqS, ch2 := x.2.2.1, ch3 := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : Items × ℕ × ℕ × Oids) =>
          ((x.2.2.1, true, Oids.single x.2.1, x.2.2.2, x.2.1, CacheState.invalid, Gnt.gntE, Ack.noAck, x.1), Cmd.idle,
            x.2.2.1, x.2.2.2, x.2.1, Req.reqS, x.1)] := by
  certify_comp

theorem German.recvReqS_inv.obligation_6 :
    Unification.sound (Narrowing.mayFire recvReqS ownG)
      [Unification.Unifier.bind
          fun (x : ℕ × Req × Cmd × ℕ × Oids × Items × CacheState × Gnt × Ack × ℕ × Bool × Oids × Oids × ℕ) =>
          ((x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.1,
              x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.2.2.2.2, state := CacheState.invalid, ch1 := x.2.1,
                            ch2 := Gnt.gntE, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.1, ptr := x.2.2.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.2.2.2.2, inv := x.2.2.2.2.1 }))).union
                x.2.2.2.2.2.1),
            x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2, x.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.2.2.2.2.1,
                          ch3 := x.2.2.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.idle, ptr := x.2.2.2.2.2.2.2.2.2.1, exGntd := x.2.2.2.2.2.2.2.2.2.2.1,
                        shr := x.2.2.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.2.2.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.2.2.1),
        Unification.Unifier.bind fun (x : ℕ × Bool × Oids × Oids × ℕ × Cmd × ℕ × Oids × Items) =>
          ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, CacheState.invalid, Gnt.gntE, Ack.noAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.2.1,
                        inv := x.2.2.2.2.2.2.2.1 })).union
                x.2.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.1, Req.reqS,
            (Items.single
                  (Item.dir { cmd := Cmd.idle, ptr := x.1, exGntd := x.2.1, shr := x.2.2.1, inv := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : ℕ × CacheState × Gnt × Ack × ℕ × Req × ℕ × Oids × Items) =>
          ((x.2.2.2.2.2.2.1, true, Oids.single x.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.1, x.2.1, x.2.2.1, x.2.2.2.1,
              (Items.single
                    (Item.cache
                      { id := x.2.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.gntE,
                        ch3 := Ack.noAck })).union
                x.2.2.2.2.2.2.2.2),
            Cmd.idle, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := Req.reqS, ch2 := x.2.2.1, ch3 := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : Items × ℕ × ℕ × Oids) =>
          ((x.2.2.1, true, Oids.single x.2.1, x.2.2.2, x.2.1, CacheState.invalid, Gnt.gntE, Ack.noAck, x.1), Cmd.idle,
            x.2.2.1, x.2.2.2, x.2.1, Req.reqS, x.1)] := by
  certify_sound

theorem German.recvReqS_inv.obligation_7 :
    Unification.complete (Narrowing.mayFire recvReqS ownInv)
      [Unification.Unifier.bind
          fun (x : ℕ × Req × Cmd × ℕ × Items × CacheState × Gnt × Ack × ℕ × Bool × Oids × Oids × ℕ) =>
          ((x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.1,
              x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.2.2.2, state := CacheState.exclusive, ch1 := x.2.1,
                            ch2 := Gnt.inv, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.1, ptr := x.2.2.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.2.2.2, inv := Oids.empty }))).union
                x.2.2.2.2.1),
            x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2, x.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.2.2.2.1,
                          ch3 := x.2.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.idle, ptr := x.2.2.2.2.2.2.2.2.1, exGntd := x.2.2.2.2.2.2.2.2.2.1,
                        shr := x.2.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.2.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.2.1),
        Unification.Unifier.bind fun (x : ℕ × Bool × Oids × Oids × ℕ × Cmd × ℕ × Items) =>
          ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, CacheState.exclusive, Gnt.inv, Ack.noAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.2.1,
                        inv := Oids.empty })).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.1, Req.reqS,
            (Items.single
                  (Item.dir { cmd := Cmd.idle, ptr := x.1, exGntd := x.2.1, shr := x.2.2.1, inv := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : ℕ × CacheState × Gnt × Ack × ℕ × Req × ℕ × Items) =>
          ((x.2.2.2.2.2.2.1, true, Oids.single x.2.2.2.2.1, Oids.empty, x.1, x.2.1, x.2.2.1, x.2.2.2.1,
              (Items.single
                    (Item.cache
                      { id := x.2.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.inv,
                        ch3 := Ack.noAck })).union
                x.2.2.2.2.2.2.2),
            Cmd.idle, x.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := Req.reqS, ch2 := x.2.2.1, ch3 := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : Items × ℕ × ℕ) =>
          ((x.2.2, true, Oids.single x.2.1, Oids.empty, x.2.1, CacheState.exclusive, Gnt.inv, Ack.noAck, x.1), Cmd.idle,
            x.2.2, x.2.1, Req.reqS, x.1)] := by
  certify_comp

theorem German.recvReqS_inv.obligation_8 :
    Unification.sound (Narrowing.mayFire recvReqS ownInv)
      [Unification.Unifier.bind
          fun (x : ℕ × Req × Cmd × ℕ × Items × CacheState × Gnt × Ack × ℕ × Bool × Oids × Oids × ℕ) =>
          ((x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.1,
              x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.2.2.2, state := CacheState.exclusive, ch1 := x.2.1,
                            ch2 := Gnt.inv, ch3 := Ack.noAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.1, ptr := x.2.2.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.2.2.2, inv := Oids.empty }))).union
                x.2.2.2.2.1),
            x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2, x.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.2.2.2.1,
                          ch3 := x.2.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.idle, ptr := x.2.2.2.2.2.2.2.2.1, exGntd := x.2.2.2.2.2.2.2.2.2.1,
                        shr := x.2.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.2.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.2.1),
        Unification.Unifier.bind fun (x : ℕ × Bool × Oids × Oids × ℕ × Cmd × ℕ × Items) =>
          ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, CacheState.exclusive, Gnt.inv, Ack.noAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.2.1,
                        inv := Oids.empty })).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.1, Req.reqS,
            (Items.single
                  (Item.dir { cmd := Cmd.idle, ptr := x.1, exGntd := x.2.1, shr := x.2.2.1, inv := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : ℕ × CacheState × Gnt × Ack × ℕ × Req × ℕ × Items) =>
          ((x.2.2.2.2.2.2.1, true, Oids.single x.2.2.2.2.1, Oids.empty, x.1, x.2.1, x.2.2.1, x.2.2.2.1,
              (Items.single
                    (Item.cache
                      { id := x.2.2.2.2.1, state := CacheState.exclusive, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.inv,
                        ch3 := Ack.noAck })).union
                x.2.2.2.2.2.2.2),
            Cmd.idle, x.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := Req.reqS, ch2 := x.2.2.1, ch3 := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : Items × ℕ × ℕ) =>
          ((x.2.2, true, Oids.single x.2.1, Oids.empty, x.2.1, CacheState.exclusive, Gnt.inv, Ack.noAck, x.1), Cmd.idle,
            x.2.2, x.2.1, Req.reqS, x.1)] := by
  certify_sound

theorem German.recvReqS_inv.obligation_9 :
    Unification.complete (Narrowing.mayFire recvReqS ownAck)
      [Unification.Unifier.bind
          fun (x : ℕ × Req × Cmd × ℕ × Items × CacheState × Gnt × Ack × ℕ × Bool × Oids × Oids × ℕ) =>
          ((x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.1,
              x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.2.2.2, state := CacheState.invalid, ch1 := x.2.1,
                            ch2 := Gnt.noGnt, ch3 := Ack.invAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.1, ptr := x.2.2.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.2.2.2, inv := Oids.empty }))).union
                x.2.2.2.2.1),
            x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2, x.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.2.2.2.1,
                          ch3 := x.2.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.idle, ptr := x.2.2.2.2.2.2.2.2.1, exGntd := x.2.2.2.2.2.2.2.2.2.1,
                        shr := x.2.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.2.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.2.1),
        Unification.Unifier.bind fun (x : ℕ × Bool × Oids × Oids × ℕ × Cmd × ℕ × Items) =>
          ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, CacheState.invalid, Gnt.noGnt, Ack.invAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.2.1,
                        inv := Oids.empty })).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.1, Req.reqS,
            (Items.single
                  (Item.dir { cmd := Cmd.idle, ptr := x.1, exGntd := x.2.1, shr := x.2.2.1, inv := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : ℕ × CacheState × Gnt × Ack × ℕ × Req × ℕ × Items) =>
          ((x.2.2.2.2.2.2.1, true, Oids.single x.2.2.2.2.1, Oids.empty, x.1, x.2.1, x.2.2.1, x.2.2.2.1,
              (Items.single
                    (Item.cache
                      { id := x.2.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.noGnt,
                        ch3 := Ack.invAck })).union
                x.2.2.2.2.2.2.2),
            Cmd.idle, x.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := Req.reqS, ch2 := x.2.2.1, ch3 := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : Items × ℕ × ℕ) =>
          ((x.2.2, true, Oids.single x.2.1, Oids.empty, x.2.1, CacheState.invalid, Gnt.noGnt, Ack.invAck, x.1),
            Cmd.idle, x.2.2, x.2.1, Req.reqS, x.1)] := by
  certify_comp

theorem German.recvReqS_inv.obligation_10 :
    Unification.sound (Narrowing.mayFire recvReqS ownAck)
      [Unification.Unifier.bind
          fun (x : ℕ × Req × Cmd × ℕ × Items × CacheState × Gnt × Ack × ℕ × Bool × Oids × Oids × ℕ) =>
          ((x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1, x.1,
              x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1,
              ((Items.single
                        (Item.cache
                          { id := x.2.2.2.2.2.2.2.2.2.2.2.2, state := CacheState.invalid, ch1 := x.2.1,
                            ch2 := Gnt.noGnt, ch3 := Ack.invAck })).union
                    (Items.single
                      (Item.dir
                        { cmd := x.2.2.1, ptr := x.2.2.2.1, exGntd := true,
                          shr := Oids.single x.2.2.2.2.2.2.2.2.2.2.2.2, inv := Oids.empty }))).union
                x.2.2.2.2.1),
            x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2, x.2.1,
            ((Items.single
                      (Item.cache
                        { id := x.1, state := x.2.2.2.2.2.1, ch1 := Req.reqS, ch2 := x.2.2.2.2.2.2.1,
                          ch3 := x.2.2.2.2.2.2.2.1 })).union
                  (Items.single
                    (Item.dir
                      { cmd := Cmd.idle, ptr := x.2.2.2.2.2.2.2.2.1, exGntd := x.2.2.2.2.2.2.2.2.2.1,
                        shr := x.2.2.2.2.2.2.2.2.2.2.1, inv := x.2.2.2.2.2.2.2.2.2.2.2.1 }))).union
              x.2.2.2.2.1),
        Unification.Unifier.bind fun (x : ℕ × Bool × Oids × Oids × ℕ × Cmd × ℕ × Items) =>
          ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, CacheState.invalid, Gnt.noGnt, Ack.invAck,
              (Items.single
                    (Item.dir
                      { cmd := x.2.2.2.2.2.1, ptr := x.2.2.2.2.2.2.1, exGntd := true, shr := Oids.single x.2.2.2.2.1,
                        inv := Oids.empty })).union
                x.2.2.2.2.2.2.2),
            x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.1, Req.reqS,
            (Items.single
                  (Item.dir { cmd := Cmd.idle, ptr := x.1, exGntd := x.2.1, shr := x.2.2.1, inv := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : ℕ × CacheState × Gnt × Ack × ℕ × Req × ℕ × Items) =>
          ((x.2.2.2.2.2.2.1, true, Oids.single x.2.2.2.2.1, Oids.empty, x.1, x.2.1, x.2.2.1, x.2.2.2.1,
              (Items.single
                    (Item.cache
                      { id := x.2.2.2.2.1, state := CacheState.invalid, ch1 := x.2.2.2.2.2.1, ch2 := Gnt.noGnt,
                        ch3 := Ack.invAck })).union
                x.2.2.2.2.2.2.2),
            Cmd.idle, x.2.2.2.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1,
            (Items.single
                  (Item.cache { id := x.1, state := x.2.1, ch1 := Req.reqS, ch2 := x.2.2.1, ch3 := x.2.2.2.1 })).union
              x.2.2.2.2.2.2.2),
        Unification.Unifier.bind fun (x : Items × ℕ × ℕ) =>
          ((x.2.2, true, Oids.single x.2.1, Oids.empty, x.2.1, CacheState.invalid, Gnt.noGnt, Ack.invAck, x.1),
            Cmd.idle, x.2.2, x.2.1, Req.reqS, x.1)] := by
  certify_sound

end German
