import examples.German.ctor
import conPanna.Core.Rewriting

/-!
German's protocol: the rules, one package of type `System`.
-/

namespace German

open Expresso
open Items (union single empty)

/-- The ids of a set of cache ids. -/
def Oids.ids (S : Oids) : Multiset Oid := S.toMultiset.map fun | .single i => i

@[simp] theorem Oids.ids_union (X Y : Oids) : (Oids.union X Y).ids = X.ids + Y.ids := by
  simp [Oids.ids]
@[simp] theorem Oids.ids_single (i : Oid) : (Oids.single i).ids = {i} := by simp [Oids.ids]
@[simp] theorem Oids.ids_empty : Oids.empty.ids = 0 := by simp [Oids.ids]

/-- The items of a configuration. -/
def Items.items (X : Items) : Multiset Item := X.toMultiset.map fun | .single i => i

@[simp] theorem Items.items_union (X Y : Items) : (union X Y).items = X.items + Y.items := by
  simp [Items.items]
@[simp] theorem Items.items_single (i : Item) : (single i).items = {i} := by simp [Items.items]
@[simp] theorem Items.items_empty : empty.items = 0 := by simp [Items.items]

def sendReqS : Rule Conf := .bind fun ((I, C2, C3, CF) : Oid × Gnt × Ack × Items) =>
  { lhs := ⟨union (single (Item.cache ⟨I, .invalid, .noReq, C2, C3⟩)) CF⟩
    rhs := ⟨union (single (Item.cache ⟨I, .invalid, .reqS, C2, C3⟩)) CF⟩ }

def sendReqEI : Rule Conf := .bind fun ((I, C2, C3, CF) : Oid × Gnt × Ack × Items) =>
  { lhs := ⟨union (single (Item.cache ⟨I, .invalid, .noReq, C2, C3⟩)) CF⟩
    rhs := ⟨union (single (Item.cache ⟨I, .invalid, .reqE, C2, C3⟩)) CF⟩ }

def sendReqES : Rule Conf := .bind fun ((I, C2, C3, CF) : Oid × Gnt × Ack × Items) =>
  { lhs := ⟨union (single (Item.cache ⟨I, .shared, .noReq, C2, C3⟩)) CF⟩
    rhs := ⟨union (single (Item.cache ⟨I, .shared, .reqE, C2, C3⟩)) CF⟩ }

/-- The directory takes a shared request: the sharers are to be invalidated (if needed). -/
def recvReqS : Rule Conf := .bind fun ((P, X, SH, IV, I, S, C2, C3, CF) :
    Oid × Bool × Oids × Oids × Oid × CacheState × Gnt × Ack × Items) =>
  { lhs := ⟨union (single (Item.dir ⟨.idle, P, X, SH, IV⟩)) (union (single (Item.cache ⟨I, S, .reqS, C2, C3⟩)) CF)⟩
    rhs := ⟨union (single (Item.dir ⟨.cmdS, I, X, SH, SH⟩)) (union (single (Item.cache ⟨I, S, .noReq, C2, C3⟩)) CF)⟩ }

def recvReqE : Rule Conf := .bind fun ((P, X, SH, IV, I, S, C2, C3, CF) :
    Oid × Bool × Oids × Oids × Oid × CacheState × Gnt × Ack × Items) =>
  { lhs := ⟨union (single (Item.dir ⟨.idle, P, X, SH, IV⟩)) (union (single (Item.cache ⟨I, S, .reqE, C2, C3⟩)) CF)⟩
    rhs := ⟨union (single (Item.dir ⟨.cmdE, I, X, SH, SH⟩)) (union (single (Item.cache ⟨I, S, .noReq, C2, C3⟩)) CF)⟩ }

/-- Invalidate a sharer: for an exclusive request, or a shared one after an exclusive grant. -/
def sendInvE : Rule Conf := .bind fun ((P, X, SH, I, IV, S, C1, C3, CF) :
    Oid × Bool × Oids × Oid × Oids × CacheState × Req × Ack × Items) =>
  { lhs := ⟨union (single (Item.dir ⟨.cmdE, P, X, SH, Oids.union (Oids.single I) IV⟩)) (union (single (Item.cache ⟨I, S, C1, .noGnt, C3⟩)) CF)⟩
    rhs := ⟨union (single (Item.dir ⟨.cmdE, P, X, SH, IV⟩)) (union (single (Item.cache ⟨I, S, C1, .inv, C3⟩)) CF)⟩ }

def sendInvS : Rule Conf := .bind fun ((P, SH, I, IV, S, C1, C3, CF) :
    Oid × Oids × Oid × Oids × CacheState × Req × Ack × Items) =>
  { lhs := ⟨union (single (Item.dir ⟨.cmdS, P, true, SH, Oids.union (Oids.single I) IV⟩)) (union (single (Item.cache ⟨I, S, C1, .noGnt, C3⟩)) CF)⟩
    rhs := ⟨union (single (Item.dir ⟨.cmdS, P, true, SH, IV⟩)) (union (single (Item.cache ⟨I, S, C1, .inv, C3⟩)) CF)⟩ }

/-- A cache acknowledges an invalidation and drops its copy. -/
def sendInvAck : Rule Conf := .bind fun ((I, S, C1, CF) : Oid × CacheState × Req × Items) =>
  { lhs := ⟨union (single (Item.cache ⟨I, S, C1, .inv, .noAck⟩)) CF⟩
    rhs := ⟨union (single (Item.cache ⟨I, .invalid, C1, .noGnt, .invAck⟩)) CF⟩ }

/-- The directory takes an acknowledgement (while serving a request): `I` is no longer a
sharer, and no exclusive copy remains. Split on whether `I` is a sharer (sets are
multisets kept duplicate-free: membership is a pattern, non-membership a condition). -/
def recvInvAckS : Rule Conf := .bind fun ((K, P, X, I, SH, IV, S, C1, C2, CF) :
    Cmd × Oid × Bool × Oid × Oids × Oids × CacheState × Req × Gnt × Items) =>
  { lhs := ⟨union (single (Item.dir ⟨K, P, X, Oids.union (Oids.single I) SH, IV⟩)) (union (single (Item.cache ⟨I, S, C1, C2, .invAck⟩)) CF)⟩
    rhs := ⟨union (single (Item.dir ⟨K, P, false, SH, IV⟩)) (union (single (Item.cache ⟨I, S, C1, C2, .noAck⟩)) CF)⟩
    cond := K ≠ Cmd.idle }

def recvInvAckN : Rule Conf := .bind fun ((K, P, X, SH, IV, I, S, C1, C2, CF) :
    Cmd × Oid × Bool × Oids × Oids × Oid × CacheState × Req × Gnt × Items) =>
  { lhs := ⟨union (single (Item.dir ⟨K, P, X, SH, IV⟩)) (union (single (Item.cache ⟨I, S, C1, C2, .invAck⟩)) CF)⟩
    rhs := ⟨union (single (Item.dir ⟨K, P, false, SH, IV⟩)) (union (single (Item.cache ⟨I, S, C1, C2, .noAck⟩)) CF)⟩
    cond := K ≠ Cmd.idle ∧ I ∉ SH.ids }

/-- Grant a shared copy to the requester (no exclusive copy out). -/
def sendGntSN : Rule Conf := .bind fun ((I, SH, IV, S, C1, C3, CF) :
    Oid × Oids × Oids × CacheState × Req × Ack × Items) =>
  { lhs := ⟨union (single (Item.dir ⟨.cmdS, I, false, SH, IV⟩)) (union (single (Item.cache ⟨I, S, C1, .noGnt, C3⟩)) CF)⟩
    rhs := ⟨union (single (Item.dir ⟨.idle, I, false, Oids.union (Oids.single I) SH, IV⟩)) (union (single (Item.cache ⟨I, S, C1, .gntS, C3⟩)) CF)⟩
    cond := I ∉ SH.ids }

def sendGntSS : Rule Conf := .bind fun ((I, SH, IV, S, C1, C3, CF) :
    Oid × Oids × Oids × CacheState × Req × Ack × Items) =>
  { lhs := ⟨union (single (Item.dir ⟨.cmdS, I, false, Oids.union (Oids.single I) SH, IV⟩)) (union (single (Item.cache ⟨I, S, C1, .noGnt, C3⟩)) CF)⟩
    rhs := ⟨union (single (Item.dir ⟨.idle, I, false, Oids.union (Oids.single I) SH, IV⟩)) (union (single (Item.cache ⟨I, S, C1, .gntS, C3⟩)) CF)⟩ }

/-- Grant an exclusive copy: only when there are no sharers. -/
def sendGntE : Rule Conf := .bind fun ((I, IV, S, C1, C3, CF) :
    Oid × Oids × CacheState × Req × Ack × Items) =>
  { lhs := ⟨union (single (Item.dir ⟨.cmdE, I, false, Oids.empty, IV⟩)) (union (single (Item.cache ⟨I, S, C1, .noGnt, C3⟩)) CF)⟩
    rhs := ⟨union (single (Item.dir ⟨.idle, I, true, Oids.single I, IV⟩)) (union (single (Item.cache ⟨I, S, C1, .gntE, C3⟩)) CF)⟩ }

def recvGntS : Rule Conf := .bind fun ((I, S, C1, C3, CF) : Oid × CacheState × Req × Ack × Items) =>
  { lhs := ⟨union (single (Item.cache ⟨I, S, C1, .gntS, C3⟩)) CF⟩
    rhs := ⟨union (single (Item.cache ⟨I, .shared, C1, .noGnt, C3⟩)) CF⟩ }

def recvGntE : Rule Conf := .bind fun ((I, S, C1, C3, CF) : Oid × CacheState × Req × Ack × Items) =>
  { lhs := ⟨union (single (Item.cache ⟨I, S, C1, .gntE, C3⟩)) CF⟩
    rhs := ⟨union (single (Item.cache ⟨I, .exclusive, C1, .noGnt, C3⟩)) CF⟩ }

def german : System Conf :=
  [sendReqS, sendReqEI, sendReqES, recvReqS, recvReqE, sendInvE, sendInvS, sendInvAck,
   recvInvAckS, recvInvAckN, sendGntSN, sendGntSS, sendGntE, recvGntS, recvGntE]

end German
