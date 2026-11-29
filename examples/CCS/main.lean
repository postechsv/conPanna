import examples.CCS.cert

/-!
CCS: the finished theorem. The invariance proof of `proof.lean` is linked with its
certification obligations (`cert.lean`). From the free lock and two waiting clients, never
two critical clients.
-/

namespace CCS

open Expresso Proc Choice

#link ccs_preserves_inv

/-- The start: the free lock and two waiting clients. -/
def startP : Pattern Proc :=
  [.bind fun (_ : Unit) => ⟨par free (par (choice waiting) (choice waiting)), True⟩]

theorem init_inv : subsumes startP invP := fun s h => by
  simp only [startP, invP, freeP, Pattern.holds_cons, Pattern.holds_nil, or_false,
    Patch.holds, PatchBody.holds] at h ⊢
  obtain ⟨_, rfl, -⟩ := h
  exact .inl ⟨par (choice waiting) (choice waiting), rfl,
    by simp [allWaiting_par, allWaiting_choice]⟩

/-- Never two critical clients. -/
def mutexP : Pattern Proc :=
  [.bind fun (P : Proc) => ⟨P, ∀ R, P ≠ par critical (par critical R)⟩]

@[simp] theorem pre_eq_pre {a b : Act} {P Q : Proc} : pre a P = pre b Q ↔ a = b ∧ P = Q :=
  ⟨fun h => by simpa using congrArg Choice.toMultiset h, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem inv_mutex : subsumes invP mutexP := fun s hs => by
  simp only [invP, mutexP, freeP, criticalP, Pattern.holds_cons, Pattern.holds_nil, or_false,
    Patch.holds, PatchBody.holds] at hs ⊢
  refine ⟨s, rfl, fun R h => ?_⟩
  classical
  -- count the critical clients: at most one on the left, two on the right
  have hc {R₀ : Proc} (hR : allWaiting R₀) :
      R₀.toMultiset.count (.choice (pre Act.tau (choice (pre (Act.out .lock) nil)))) = 0 :=
    Multiset.count_eq_zero.2 fun hm => by simpa [waiting] using hR _ hm
  rcases hs with ⟨R₀, rfl, hR⟩ | ⟨R₀, rfl, hR⟩ <;>
    have := congrArg (fun P => P.toMultiset.count (.choice (pre Act.tau free))) h <;>
    simp [critical, free, hc hR] at this

/-- Mutual exclusion: from the start, never two critical clients. -/
theorem ccs_mutex {x y : Proc} (hx : startP.holds x) (hxy : ccs.steps x y) :
    mutexP.holds y :=
  invariant_safe init_inv ccs_preserves_inv.linked inv_mutex hx hxy

#claims ccs_preserves_inv.linked
#print axioms ccs_mutex

end CCS
