import conPanna.Certification.Checker.DeepEval
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Subperm

/-!
# Sizes

The size lemma (`eval_size`): the value of a term has the size of its constructors' weights
(`wsum`) plus its variables' sizes, one per occurrence (`occ`). So the two sides of a solved
equation have equal sizes, and `sizeClash` refutes an equation (`sizeClash_sound`): one side
has more weight while every variable occurs on it at least as often.
-/

namespace Reflect

open Term

namespace Model

variable {M : Model}

/-- The size of a value. -/
def vsize (M : Model) (v : M.Val) : Nat := M.size v.1 v.2

/-- The sizes of the variables `xs` under `ρ`, added (an undefined one counts 0). -/
def osum (M : Model) (ρ : M.Valuation) (xs : List Nat) : Nat :=
  (xs.map fun x => ((ρ x).map M.vsize).getD 0).sum

theorem get?_size {s : Nat} {v : M.Val} {y : M.T s} (h : M.get? s v = some y) :
    M.vsize v = M.size s y := by
  rw [M.get?_eq_some h]; rfl

theorem getTup_size : ∀ (ss : List Nat) (xs : List M.Val) (a : Tup M.T ss) (w : Nat),
    M.getTup? ss xs = some a → tupSize M.size w ss a = w + (xs.map M.vsize).sum
  | [], [], a, w, _ => by simp [tupSize]
  | [s], [v], a, w, h => by
    simp only [getTup?] at h
    simp [tupSize, get?_size h]
  | s :: s' :: ss, v :: vs, a, w, h => by
    cases h1 : M.get? s v with
    | none => simp [getTup?, h1] at h
    | some y =>
      cases h2 : M.getTup? (s' :: ss) vs with
      | none => simp [getTup?, h1, h2] at h
      | some z =>
        simp only [getTup?, h1, h2, Option.some.injEq] at h
        subst h
        simp only [tupSize, List.map_cons, List.sum_cons]
        rw [getTup_size (s' :: ss) vs z _ h2, get?_size h1]
        omega
  | [], _ :: _, _, _, h => by simp [getTup?] at h
  | [_], [], _, _, h => by simp [getTup?] at h
  | [_], _ :: _ :: _, _, _, h => by simp [getTup?] at h
  | _ :: _ :: _, [], _, _, h => by simp [getTup?] at h

theorem size_acu_law (hM : M.Lawful) {f : Nat} {A : AcuOp M.T} (hA : M.acu? f = some A) :
    (∀ x y, M.size A.bag (A.plus x y) = M.size A.bag x + M.size A.bag y) ∧
      M.size A.bag A.zero = 0 :=
  allL_mem hM.size_acu A (List.mem_of_getElem? hA)

theorem foldOf_size (hM : M.Lawful) {f : Nat} {A : AcuOp M.T} (hA : M.acu? f = some A) :
    ∀ (vs : List M.Val) (x : M.T A.bag), M.foldOf A vs = some x →
      M.size A.bag x = (vs.map M.vsize).sum
  | [], x, h => by
    simp only [foldOf, Option.some.injEq] at h
    subst h
    simp [(size_acu_law hM hA).2]
  | [v], x, h => by
    simp only [foldOf] at h
    simp [get?_size h]
  | v :: v' :: vs, x, h => by
    cases h1 : M.get? A.bag v with
    | none => simp [foldOf, h1] at h
    | some y =>
      cases h2 : M.foldOf A (v' :: vs) with
      | none => simp [foldOf, h1, h2] at h
      | some z =>
        simp only [foldOf, h1, h2, Option.some.injEq] at h
        subst h
        rw [(size_acu_law hM hA).1, foldOf_size hM hA (v' :: vs) z h2]
        simp [get?_size h1]

mutual
/-- **The size lemma.** -/
theorem eval_size (hM : M.Lawful) {ρ : M.Valuation} :
    ∀ {t : Term} {v : M.Val}, M.eval ρ t = some v → M.vsize v = wsum M t + M.osum ρ (occ t)
  | .var x, v, h => by
    simp only [eval] at h
    simp [wsum, occ, osum, h]
  | .app f ts, v, h => by
    obtain ⟨xs, hxs, happ⟩ := M.eval_app_some h
    obtain ⟨o, a, ho, hg, rfl⟩ := M.app_eq_some happ
    have hlaw := allL_mem hM.size_build o (List.mem_of_getElem? ho) a
    show M.size o.res (o.build a) = _
    rw [hlaw, getTup_size o.args xs a o.weight hg, evalL_size hM hxs]
    simp only [wsum, occ, ho, Option.map_some, Option.getD_some]
    omega
  | .acu f ts, v, h => by
    simp only [eval] at h
    split at h
    · next A hA =>
      cases hl : M.evalL ρ ts with
      | none => simp [hl] at h
      | some xs =>
        cases hx : M.foldOf A xs with
        | none => simp [hl, hx] at h
        | some x =>
          simp only [hl, hx, Option.bind_some, Option.map_some, Option.some.injEq] at h
          subst h
          show M.size A.bag x = _
          rw [foldOf_size hM hA xs x hx, evalL_size hM hl]
          simp [wsum, occ]
    · simp at h
theorem evalL_size (hM : M.Lawful) {ρ : M.Valuation} :
    ∀ {ts : List Term} {vs : List M.Val}, M.evalL ρ ts = some vs →
      (vs.map M.vsize).sum = wsumL M ts + M.osum ρ (occL ts)
  | [], vs, h => by
    simp only [evalL, Option.some.injEq] at h
    subst h
    simp [wsumL, occL, osum]
  | t :: ts, vs, h => by
    cases h1 : M.eval ρ t with
    | none => simp [evalL, h1] at h
    | some v =>
      cases h2 : M.evalL ρ ts with
      | none => simp [evalL, h1, h2] at h
      | some ws =>
        simp only [evalL, h1, h2, Option.some.injEq] at h
        subst h
        simp only [List.map_cons, List.sum_cons]
        rw [eval_size hM h1, evalL_size hM h2]
        simp only [wsumL, occL, osum, List.map_append, List.sum_append]
        omega
end

/-- Fewer occurrences, smaller sum. -/
theorem osum_le {ρ : M.Valuation} {a b : List Nat} (h : ∀ x ∈ b, b.count x ≤ a.count x) :
    M.osum ρ b ≤ M.osum ρ a := by
  obtain ⟨l, hp, hs⟩ := List.subperm_ext_iff.2 h
  unfold osum
  rw [← (hp.map _).sum_eq]
  exact (hs.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- An equation whose sizes cannot balance has no solution. -/
theorem sizeClash_sound (hM : M.Lawful) {ρ : M.Valuation} {l r : Term} {v : M.Val}
    (h : sizeClash M l r = true) (h1 : M.eval ρ l = some v) (h2 : M.eval ρ r = some v) :
    False := by
  have e1 := eval_size hM h1
  have e2 := eval_size hM h2
  simp only [sizeClash, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases h with ⟨hw, hc⟩ | ⟨hw, hc⟩
  · have := osum_le (M := M) (ρ := ρ) hc
    omega
  · have := osum_le (M := M) (ρ := ρ) hc
    omega

end Model

end Reflect
