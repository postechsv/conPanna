import examples.CCS.rule
import conPanna.Core.Narrowing
import conPanna.Core.Tactic.Unify
import conPanna.Obligation.Tactic.Obligations
import conPanna.Obligation.Tactic.Defer
import conPanna.Core.Subsumption
import conPanna.Core.Tactic.Match
import conPanna.Core.Tactic.Narrow

/-!
The semaphore mutex: the invariant and its proof. A client is idle (`Client`, or unfolded:
`p.τ.v̄.Client`), critical (`τ.v̄.Client`) or releasing (`v̄.Client`). Invariant: either the
semaphore is free (`Sem`, or `p̄.v.Sem`) and every client idle, or it is taken (`v.Sem`) and
exactly one client critical or releasing, the others idle.
-/

namespace CCS

open Expresso Unification Narrowing Subsumption Proc Choice

/-- A releasing client: `v̄.Client`. -/
abbrev releasing : Proc := choice (pre (Act.out .v) (call .client))

/-- A critical client: `τ.v̄.Client`. -/
abbrev critical : Proc := choice (pre Act.tau releasing)

/-- An idle client, unfolded: `p.τ.v̄.Client`, as a choice. -/
abbrev idle : Choice := pre (Act.inp .p) critical

/-- The semaphore, taken: `v.Sem`. -/
abbrev taken : Proc := choice (pre (Act.inp .v) (call .sem))

/-- Every component of `R` is an idle client. -/
def allIdle (R : Proc) : Prop :=
  ∀ a ∈ R.toMultiset, a = .call .client ∨ a = .choice idle

/-- `Sem | R`: the semaphore free, not unfolded. -/
def semP : Patch Proc := .bind fun (R : Proc) => ⟨par (call .sem) R, allIdle R⟩

/-- `p̄.v.Sem | R`: the semaphore free. -/
def freeP : Patch Proc := .bind fun (R : Proc) =>
  ⟨par (choice (pre (Act.out .p) (choice (pre (Act.inp .v) (call .sem))))) R, allIdle R⟩

/-- `v.Sem | τ.v̄.Client | R`: one client critical. -/
def criticalP : Patch Proc := .bind fun (R : Proc) =>
  ⟨par (choice (pre (Act.inp .v) (call .sem)))
    (par (choice (pre Act.tau (choice (pre (Act.out .v) (call .client))))) R), allIdle R⟩

/-- `v.Sem | v̄.Client | R`: one client releasing. -/
def releasingP : Patch Proc := .bind fun (R : Proc) =>
  ⟨par (choice (pre (Act.inp .v) (call .sem)))
    (par (choice (pre (Act.out .v) (call .client))) R), allIdle R⟩

def invP : Pattern Proc := [semP, freeP, criticalP, releasingP]

/-! ## Domain lemmas -/

@[simp] theorem allIdle_par (X Y : Proc) : allIdle (par X Y) ↔ allIdle X ∧ allIdle Y := by
  simp [allIdle, or_imp, forall_and]

theorem allIdle_nil : allIdle nil := by simp [allIdle]

@[simp] theorem allIdle_call (A : Const) : allIdle (call A) ↔ A = .client := by
  simp [allIdle]

@[simp] theorem allIdle_choice (M : Choice) : allIdle (choice M) ↔ M = idle := by
  simp [allIdle]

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
    exact Choice.plus_zero _

theorem idle_eq {a : Act} {P : Proc} {M : Choice} :
    plus (pre a P) M = idle ↔ a = .inp .p ∧ P = critical ∧ M = zero :=
  plus_pre_eq

/-- `ccs(invP) ⊆ invP`: every step keeps the semaphore discipline. -/
theorem ccs_preserves_inv : isOverPost ccs invP invP := by
  narrow ccs from invP
    using [Proc.par_nil, Proc.nil_par, Choice.plus_zero, Choice.zero_plus,
      allIdle_par, allIdle_nil, allIdle_call, allIdle_choice, idle_eq]
    as post hpost
  refine over_of_subsumes hpost.1 (subsumes_of_cover fun a ha => ?_)
  rw [← post_eq] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | ha
  · -- communication on `p`: the client took the semaphore (`Q = τ.v̄.Client`, `N = 0`)
    apply subsumes_one
    refine ⟨criticalP, by simp [invP], ?_⟩
    unfold ccs_preserves_inv.post_1 criticalP
    refine subsumes_of_match (fun x => x.1) fun x hc => ⟨?_, hc.2⟩
    simp [hc.1.1]
  -- the rest: the release on `v`, the critical `τ`, and the unfoldings; each lands in one
  -- of the patterns, the unfolded constants among the idle clients
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply subsumes_one <;>
    first
    | (maude_match semP; simp_all)
    | (maude_match freeP; simp_all)
    | (maude_match criticalP; simp_all)
    | (maude_match releasingP; simp_all)

end CCS
