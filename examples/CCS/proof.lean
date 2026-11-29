import examples.CCS.rule
import conPanna.Narrowing.Narrowing
import conPanna.Unification.Tactics.maudeUnify
import conPanna.Later
import conPanna.Subsumption
import conPanna.Unification.Tactics.maudeMatch
import conPanna.narrow

/-!
A one-shot mutual exclusion in CCS. The lock is the output `l̄.0`; a waiting client
`l.τ.l̄.0` takes it, is critical while it offers `τ`, and gives the lock back by the silent
step. Invariant: either the lock is free or exactly one client is critical, and all other
components are waiting clients.
-/

namespace CCS

open Expresso Unification Narrowing Subsumption Proc Choice

/-- The lock, free: `l̄.0`. -/
def free : Proc := choice (pre (Act.out .lock) nil)

/-- A critical client: `τ.l̄.0`. -/
def critical : Proc := choice (pre Act.tau free)

/-- A waiting client: `l.τ.l̄.0`, as a choice. -/
def waiting : Choice := pre (Act.inp .lock) critical

/-- Every component of `R` is a waiting client. -/
def allWaiting (R : Proc) : Prop := ∀ a ∈ R.toMultiset, a = .choice waiting

/-- `l̄.0 | R`: the lock is free. -/
def freeP : Patch Proc := .bind fun (R : Proc) =>
  ⟨par (choice (pre (Act.out .lock) nil)) R, allWaiting R⟩

/-- `τ.l̄.0 | R`: one client is critical. -/
def criticalP : Patch Proc := .bind fun (R : Proc) =>
  ⟨par (choice (pre Act.tau (choice (pre (Act.out .lock) nil)))) R, allWaiting R⟩

def invP : Pattern Proc := [freeP, criticalP]

/-! ## Domain lemmas -/

theorem allWaiting_par (X Y : Proc) : allWaiting (par X Y) ↔ allWaiting X ∧ allWaiting Y := by
  simp [allWaiting, or_imp, forall_and]

theorem allWaiting_nil : allWaiting nil := by simp [allWaiting]

theorem allWaiting_choice (M : Choice) : allWaiting (choice M) ↔ M = waiting := by
  simp [allWaiting]

/-- A sum equals a single prefix when it is that prefix plus nothing. -/
theorem plus_pre_eq {a b : Act} {P Q : Proc} {M : Choice} :
    plus (pre a P) M = pre b Q ↔ a = b ∧ P = Q ∧ M = zero := by
  constructor
  · intro h
    have h := congrArg Choice.toMultiset h
    rw [Choice.toMultiset_plus, Choice.toMultiset_pre, Choice.toMultiset_pre,
      Multiset.singleton_add, eq_comm, Multiset.singleton_eq_cons_iff] at h
    obtain ⟨h, hM⟩ := h
    cases h
    exact ⟨rfl, rfl, Choice.ext_iff.2 (by simpa using hM)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact Choice.union_unit _

theorem waiting_eq {a : Act} {P : Proc} {M : Choice} :
    plus (pre a P) M = waiting ↔ a = .inp .lock ∧ P = critical ∧ M = zero :=
  plus_pre_eq

/-- `ccs(invP) ⊆ invP`: communication takes the lock, the silent step gives it back. -/
theorem ccs_preserves_inv : isOverPost ccs invP invP := by
  narrow ccs from invP
    using [Proc.union_unit, Proc.unit_union, Choice.union_unit, Choice.unit_union,
      allWaiting_par, allWaiting_nil, allWaiting_choice, waiting_eq]
    as post hpost
  refine over_of_subsumes hpost.1 (subsumes_of_cover fun a ha => ?_)
  rw [← post_eq] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · -- communication: the client took the lock (`Q = τ.l̄.0`, `N = 0`) and is critical
    apply subsumes_one
    refine ⟨criticalP, by simp [invP], ?_⟩
    unfold ccs_preserves_inv.post_1 criticalP
    refine subsumes_of_match (fun x => x.1) fun x hc => ⟨?_, hc.2⟩
    simp [hc.1.1, critical, free]
  · -- silent step: the critical client gave the lock back
    apply subsumes_one; maude_match freeP; exact hc

end CCS
