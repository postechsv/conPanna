import examples.Cham.cert

/-!
The membrane machine: the finished theorem. The invariance proof of `proof.lean` is linked
with its certification obligations (`cert.lean`). From three tokens beside an empty cell,
every reachable solution has a cell, and three tokens outside cells or directly inside a
top-level cell.
-/

namespace Cham

open Expresso Solution

#link cham_preserves_inv

/-- The start: three tokens and an empty cell. -/
def startP : Pattern Solution :=
  [.bind fun (_ : Unit) => ⟨union tok (union tok (union tok (cell empty))), True⟩]

theorem init_inv : subsumes startP invP := fun s h => by
  simp only [startP, invP, cellP, Pattern.holds_cons, Pattern.holds_nil, or_false,
    Patch.holds, PatchBody.holds] at h ⊢
  obtain ⟨_, rfl, -⟩ := h
  exact ⟨(empty, union tok (union tok tok)), by dsimp only; ac_rfl, by simp⟩

/-- From the start, every step keeps a cell and the three tokens. -/
theorem cham_inv {x y : Solution} (hx : startP.holds x) (hxy : cham.steps x y) :
    invP.holds y :=
  invariant_safe init_inv cham_preserves_inv.linked (fun _ h => h) hx hxy

#claims cham_preserves_inv.linked
#print axioms cham_inv

end Cham
