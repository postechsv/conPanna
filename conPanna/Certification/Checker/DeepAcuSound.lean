import conPanna.Certification.Checker.DeepAcuStep

/-!
Soundness of the ACU step (documentation/reflection-design.md, §3): every solution of the
conclusion reaches one of the premises, through a valuation that agrees on the state.
-/

namespace Reflect

open Term

namespace Model

variable {M : Model}

/-- `ρ` respects the sorts and solves the equations. -/
def Sol (M : Model) (vs : List Nat) (ρ : M.Valuation) (E : List Eqn) : Prop :=
  M.WS vs ρ ∧ ∀ e ∈ E, ∃ v, M.eval ρ e.1 = some v ∧ M.eval ρ e.2 = some v

/-- Position `j` holds one element (named by an atom of the state). -/
def isAlien (alien : List Bool) (j : Nat) : Bool := nthD alien j false

/-- Vector `k` is zero at every position holding one element. -/
def alienFree (unk : List Term) (alien : List Bool) (basis : List (List Nat)) (k : Nat) : Bool :=
  (List.range unk.length).all fun j => !isAlien alien j || entry basis k j == 0

/-- An alien-free vector is zero at the positions holding one element. -/
theorem alienFree_entry {unk : List Term} {alien : List Bool} {basis : List (List Nat)} {k j : Nat}
    (h : alienFree unk alien basis k = true) (hj : j < unk.length) (ha : isAlien alien j = true) :
    entry basis k j = 0 := by
  simp only [alienFree, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  rcases h j hj with h | h
  · simp [ha] at h
  · exact h

theorem sum_filter_range {β : Type*} [AddCommMonoid β] (P : Nat → Bool) (g : Nat → β) :
    ∀ K, (((List.range K).filter P).map g).sum = ∑ k ∈ Finset.range K, if P k then g k else 0
  | 0 => by simp
  | K + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, sum_filter_range P g K,
      Finset.sum_range_succ]
    cases h : P K <;> simp [h]

theorem occursTL_of_mem {z : Nat} : ∀ {ts : List Term} {t : Term}, t ∈ ts → occursT z t = true →
    occursTL z ts = true
  | [], _, h, _ => by simp at h
  | u :: ts, t, h, ht => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [occursTL, ht]
    · simp [occursTL, occursTL_of_mem h ht]

theorem occurs_summand {z f : Nat} {l t : Term} (ht : t ∈ summands f l) (hz : occursT z t = true) :
    occursT z l = true := by
  cases l with
  | acu g ts =>
    simp only [summands] at ht
    split at ht
    · next h => simp only [beq_iff_eq] at h; subst h; simp [occursT, occursTL_of_mem ht hz]
    · simp only [List.mem_singleton] at ht; subst ht; exact hz
  | var x => simp only [summands, List.mem_singleton] at ht; subst ht; exact hz
  | app g ts => simp only [summands, List.mem_singleton] at ht; subst ht; exact hz

theorem acu_sound (hM : M.Lawful) {vs : List Nat} {ρ : M.Valuation} {α : List Term}
    {E : List Eqn} {f i : Nat} {us : List Term} {ms : List Int} {sels : List (List Nat × List Nat)} {states : List (List Term × List Eqn)}
    (h : acuSolve M vs α E f i us ms sels = some states)
    (hsol : M.Sol vs ρ E) (hα : ∀ t ∈ α, (M.eval ρ t).isSome) :
    ∃ j, ∃ hj : j < states.length, ∃ ρ', M.Sol vs ρ' states[j].2 ∧
      states[j].1.map (M.eval ρ') = α.map (M.eval ρ) := by
  classical
  unfold acuSolve at h
  cases hE : nth E i with
  | none => simp [hE] at h
  | some lr =>
  obtain ⟨l, r⟩ := lr
  cases hA : M.acu? f with
  | none => simp [hE, hA] at h
  | some A =>
  simp only [hE, hA] at h
  split at h
  case isFalse => simp at h
  case isTrue hc =>
  simp only [Option.some.injEq] at h
  subst h
  set sh := dioOf E us ms
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hok, hsl⟩, hsr⟩, hun⟩, hlen⟩, hfr⟩ := hc
  -- every argument is a bag variable
  replace hun : ∀ t ∈ us, ∃ x, t = var x ∧ vs[x]? = some A.bag := fun t ht => by
    have := List.all_eq_true.1 hun t ht
    cases t with
    | var x => exact ⟨x, rfl, by simpa using this⟩
    | app _ _ => simp at this
    | acu _ _ => simp at this
  simp only [List.all_eq_true] at hfr
  replace hfr : ∀ p ∈ sh.selections.zip sels, p.2.1.isPerm p.1 = true ∧
      p.2.2.length = p.2.1.length ∧ (freshOk vs A.bag α E p.2.2 = true) := fun p hp => by
    simpa [Bool.and_eq_true, beq_iff_eq, and_assoc] using hfr p hp
  -- the equation and its value
  have hlr : (l, r) ∈ E := by
    rw [nth_eq_getElem?] at hE; exact List.mem_of_getElem? hE
  obtain ⟨v, hvl, hvr⟩ := hsol.2 _ hlr
  have hvs := M.tsort_eval hsol.1 hvl
  rw [hsl, Option.some.injEq] at hvs
  obtain ⟨s0, y⟩ := v
  simp only at hvs
  subst hvs
  have hL := msum_summands hM hA hvl
  have hR := msum_summands hM hA hvr
  -- the arguments: each a summand, with nonzero multiplicity
  obtain ⟨hlenM, hmemLR, hmsne, hcnt⟩ := arguments_row hok
  have hsz : sh.size = us.length := hlenM.symm
  have hrc : ∀ j : Fin us.length, rc sh j ≠ 0 := fun j => hmsne j j.2
  have hcval : ∀ j < us.length, ∃ a, cval A ρ (nthD us j (var 0)) = some a := fun j hj => by
    rcases List.mem_append.1 (hmemLR j hj) with h | h
    · exact msum_mem hL _ h
    · exact msum_mem hR _ h
  obtain ⟨law1, law2, -⟩ := acu_law hM hA
  let xv : Fin us.length → Multiset A.Atom := fun j => (cval A ρ (nthD us j (var 0))).getD 0
  have hxv : ∀ j : Fin us.length, cval A ρ (nthD us j (var 0)) = some (xv j) := fun j => by
    obtain ⟨a, ha⟩ := hcval j j.2; simp [xv, ha]
  -- every element's counts solve the equation
  have hrow : ∀ e, (∑ j : Fin us.length, rc sh j * ((xv j).count e : Int)) = 0 := by
    intro e
    have := row_identity hmemLR hcnt (fun t => (((cval A ρ t).getD 0).count e : Int))
    rw [msum_count e hL, msum_count e hR, sub_self] at this
    exact this
  -- an argument named by an atom of the state holds that atom's single element
  have halien : ∀ j : Fin us.length, isAlien sh.nonVar j = true →
      ∃ (u : Term) (w : M.T A.bag) (a : A.Atom),
      atomOf E (nthD us j (var 0)) = some u ∧ M.eval ρ u = some ⟨A.bag, w⟩ ∧
      (head? u).isSome = true ∧ A.toBag w = {a} ∧ xv j = {a} := by
    intro j hj
    have hjm : nthD us j (var 0) ∈ us := by rw [nthD_of_lt _ j.2]; exact List.getElem_mem j.2
    obtain ⟨x, hx, hxs⟩ := hun _ hjm
    have hat : (atomOf E (nthD us j (var 0))).isSome = true := by
      have hj' := hj
      simp only [isAlien, sh, dioOf] at hj'
      rw [nthD_of_lt _ (by simpa using j.2)] at hj'
      rw [nthD_of_lt _ j.2]
      simpa using hj'
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hat
    rw [hx] at hu
    simp only [atomOf, namedAtom, Option.map_eq_some_iff] at hu
    obtain ⟨e, hfind, rfl⟩ := hu
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff] at hp
    obtain ⟨hhead, he2⟩ := hp
    obtain ⟨v, hv1, hv2⟩ := hsol.2 e (List.mem_of_find?_eq_some hfind)
    rw [he2] at hv2
    simp only [eval] at hv2
    have hvs := hsol.1 x v hv2
    rw [hxs, Option.some.injEq] at hvs
    obtain ⟨s0, w⟩ := v
    simp only at hvs
    subst hvs
    cases hu : e.1 with
    | app g ts =>
      rw [hu] at hv1
      obtain ⟨a, ha⟩ := eval_atom hM hA hv1
      refine ⟨Term.app g ts, w, a, by rw [hx]; simp [atomOf, namedAtom, hfind, hu], hv1,
        by simp [head?], ha, ?_⟩
      have hc := hxv j
      rw [hx] at hc
      simp only [cval, eval, hv2, Option.bind_some, contrib, get?_mk, Option.map_some,
        Option.some.injEq] at hc
      rw [← hc, ha]
    | var y => rw [hu] at hhead; simp [head?] at hhead
    | acu g ts => rw [hu] at hhead; simp [head?] at hhead
  -- admissible
  have hadm : ∀ e, Adm sh us.length (counts xv e) := by
    intro e
    refine ⟨hrow e, fun j hj => ?_, fun j k hja hka hjk => ?_⟩
    · obtain ⟨-, -, a, -, -, -, -, hx⟩ := halien j hj
      simp only [counts, hx, Multiset.count_singleton]; split <;> omega
    · obtain ⟨u1, w1, a, hu1, hea, hh1, hta, hxa⟩ := halien j hja
      obtain ⟨u2, w2, b, hu2, heb, hh2, htb, hxb⟩ := halien k hka
      simp only [counts, hxa, hxb]
      rw [Multiset.count_singleton, Multiset.count_singleton]
      by_cases h1 : e = a
      · by_cases h2 : e = b
        · subst h1; subst h2
          exfalso
          -- the same atom: the same value, so the same constructor
          have hw : w1 = w2 := by rw [← law2 w1, hta, ← htb, law2]
          subst hw
          simp only [sh, dioOf, hu1, hu2] at hjk
          revert hjk
          cases u1 <;> cases u2 <;> simp [head?, clashT] at hh1 hh2 ⊢
          next g1 ts1 g2 ts2 =>
            obtain ⟨xs, -, hx⟩ := M.eval_app_some hea
            obtain ⟨ys, -, hy⟩ := M.eval_app_some heb
            exact (app_inj hM hx hy).1
        · right; simp [h2]
      · left; simp [h1]
  -- the free elements of a selection: as enumerated, the alien-free ones
  have hfreeEq : ∀ k, (sh.marked (nthD sh.basis k [])).isEmpty = alienFree us sh.nonVar sh.basis k := by
    intro k
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
    simp only [alienFree, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq, mem_marked, isAlien, entry, bvec, ← hsz]
    constructor
    · intro h j hj
      by_cases ha : nthD sh.nonVar j false = true
      · exact Or.inr (by by_contra h0; exact h j ⟨hj, ha, h0⟩)
      · exact Or.inl (by simpa using ha)
    · rintro h j ⟨hj, ha, h0⟩
      rcases h j hj with h | h
      · simp [ha] at h
      · exact h0 h
  let free := (List.range sh.basis.length).filter (alienFree us sh.nonVar sh.basis)
  have hfreeL : (List.range sh.basis.length).filter (fun k => (sh.marked (nthD sh.basis k [])).isEmpty) = free :=
    List.filter_congr fun k _ => hfreeEq k
  -- decompose into basis vectors
  obtain ⟨U, hU⟩ := decompose (Adm sh us.length) (fun k : Fin sh.basis.length => bf sh us.length k)
    (fun k hk => by
      obtain ⟨-, ⟨j, hj⟩, -, -⟩ := basis_facts hsz k k.2
      exact hj (congrFun hk j))
    (fun v hv hne => by
      obtain ⟨k, hk⟩ := dom hsz hrc v hv hne
      exact ⟨k, hk, adm_sub hsz k.2 hv hk⟩) xv hadm
  let U' : Nat → Multiset A.Atom := fun k => if hk : k < sh.basis.length then U ⟨k, hk⟩ else 0
  have hU' : ∀ k : Fin sh.basis.length, U' k = U k := fun k => by simp [U', k.2]
  -- aliens: the selected alien vectors hold the alien's element
  have hsing : ∀ j : Fin us.length, isAlien sh.nonVar j = true → ∃ (w : M.T A.bag) (a : A.Atom),
      M.eval ρ (nthD us j (var 0)) = some ⟨A.bag, w⟩ ∧ A.toBag w = {a} ∧ xv j = {a} ∧
      (∀ k : Fin sh.basis.length, bf sh us.length k j ≠ 0 → U k = 0 ∨ U k = {a}) ∧
      ∑ k : Fin sh.basis.length, (if U k ≠ 0 then bf sh us.length k j else 0) = 1 := by
    intro j hj
    obtain ⟨-, w, a, -, -, -, hta, hx⟩ := halien j hj
    obtain ⟨h1, h2⟩ := singleton_eq_sum a (fun k => bf sh us.length k j) U (by rw [← hx, hU j])
    refine ⟨w, a, ?_, hta, hx, h1, h2⟩
    have hjm : nthD us j (var 0) ∈ us := by rw [nthD_of_lt _ j.2]; exact List.getElem_mem j.2
    obtain ⟨x, hx', -⟩ := hun _ hjm
    have hc := hxv j
    rw [hx'] at hc ⊢
    simp only [cval, eval] at hc ⊢
    cases hρx : ρ x with
    | none => simp [hρx] at hc
    | some v =>
      simp only [hρx, Option.bind_some, contrib, Option.map_eq_some_iff] at hc
      obtain ⟨w', hg, hw'⟩ := hc
      have := M.get?_eq_some hg
      subst this
      rw [hx] at hw'
      rw [← law2 w', hw', ← hta, law2]
  -- the selection: every alien-free vector, and the alien vectors used
  let al := (List.range sh.basis.length).filter (fun k => !alienFree us sh.nonVar sh.basis k)
  let T := al.filter (fun k => decide (U' k ≠ 0))
  have hT : T = (List.range sh.basis.length).filter
      (fun k => !alienFree us sh.nonVar sh.basis k && decide (U' k ≠ 0)) := by
    simp only [T, al, List.filter_filter, Bool.and_comm]
  -- the alien vectors used cover each non-variable argument exactly once
  have hcov : ∀ j < sh.size, nthD sh.nonVar j false = true →
      (T.map fun k => nthD (nthD sh.basis k []) j 0).sum = 1 := by
    intro j hj ha
    have hj' : j < us.length := hsz ▸ hj
    obtain ⟨-, a, -, -, -, -, hsum⟩ := hsing ⟨j, hj'⟩ ha
    rw [hT, sum_filter_range]
    have hfin : ∑ k : Fin sh.basis.length, (if U k ≠ 0 then bf sh us.length k ⟨j, hj'⟩ else 0) =
        ∑ k ∈ Finset.range sh.basis.length, (if U' k ≠ 0 then entry sh.basis k j else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => if U' k ≠ 0 then entry sh.basis k j else 0)]
      exact Finset.sum_congr rfl fun k _ => by simp [hU', bf, entry, bvec]
    rw [← hsum, hfin]
    refine Finset.sum_congr rfl fun k hk => ?_
    cases hf : alienFree us sh.nonVar sh.basis k
    · simp [entry, bvec]
    · simp [alienFree_entry hf hj' ha]
  -- so the selection is listed
  obtain ⟨C, hmem, hpermC⟩ := selections_complete (T := T)
    (by rw [hT]; exact (List.nodup_range).filter _)
    (fun k hk => by
      rw [hT] at hk
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hk
      refine ⟨hk.1, fun h => ?_⟩
      have := (hfreeEq k).symm.trans (by rw [h])
      simp [hk.2.1] at this)
    hcov
  rw [hfreeL] at hpermC
  -- the premise: the certificate's listing of that selection
  obtain ⟨jj, hjj, hget⟩ := List.getElem_of_mem hmem
  have hjjs : jj < sels.length := by rw [← hlen]; exact hjj
  have hjjz : jj < (sh.selections.zip sels).length := by
    rw [List.length_zip, ← hlen, Nat.min_self]; exact hjj
  set S' := (sels[jj]'hjjs).1
  set fresh := (sels[jj]'hjjs).2
  have hsj : sels[jj]'hjjs = (S', fresh) := rfl
  have hzip : (sh.selections.zip sels)[jj]'hjjz = (C, S', fresh) := by simp [hget, hsj]
  obtain ⟨hisP, hflen, hfresh⟩ := hfr _ (hzip ▸ List.getElem_mem hjjz)
  have hperm : S'.Perm (free ++ T) := (List.isPerm_iff.1 hisP).trans hpermC
  have hnodup : S'.Nodup := by
    refine hperm.nodup_iff.2 (List.Nodup.append ((List.nodup_range).filter _) ?_ ?_)
    · rw [hT]; exact (List.nodup_range).filter _
    · intro a ha hb
      simp only [free, hT, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at ha hb
      rw [ha.2] at hb; exact absurd hb.2.1 (by simp)
  have hmemS : ∀ k, k ∈ S' ↔ k < sh.basis.length ∧
      (alienFree us sh.nonVar sh.basis k = true ∨ (alienFree us sh.nonVar sh.basis k = false ∧ U' k ≠ 0)) := by
    intro k
    rw [hperm.mem_iff, List.mem_append, hT]
    simp only [free, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    exact and_or_left.symm
  simp only [freshOk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.any_eq_false] at hfresh
  have hfnodup : fresh.Nodup := List.nodup_iff_count_le_one.2 fun z => by
    by_cases hz : z ∈ fresh
    · exact (hfresh z hz).1.1.2.le
    · rw [List.count_eq_zero_of_not_mem hz]; omega
  let ρ' : M.Valuation := fun z => if z ∈ fresh then
    some ⟨A.bag, A.ofBag (U' (S'.getD (fresh.idxOf z) 0))⟩ else ρ z
  refine ⟨jj, by simpa using hjjs, ρ', ?_⟩
  have hfvs : ∀ z ∈ fresh, vs[z]? = some A.bag := fun z hz => (hfresh z hz).1.1.1
  have hfα : ∀ z ∈ fresh, ∀ t ∈ α, occursT z t = false := fun z hz t ht => by
    simpa using (hfresh z hz).1.2 t ht
  have hfE : ∀ z ∈ fresh, ∀ e ∈ E, occursT z e.1 = false ∧ occursT z e.2 = false :=
    fun z hz e he => by simpa [Bool.or_eq_true, not_or] using (hfresh z hz).2 e he
  have hρ'out : ∀ z, z ∉ fresh → ρ' z = ρ z := fun z hz => by simp [ρ', hz]
  have hWS' : M.WS vs ρ' := by
    intro z w hz
    by_cases hzf : z ∈ fresh
    · simp only [ρ', hzf, ite_true, Option.some.injEq] at hz
      subst hz; exact hfvs z hzf
    · rw [hρ'out z hzf] at hz; exact hsol.1 z w hz
  -- the unknowns hold no fresh variable
  have hunk : ∀ j < us.length, ∀ z ∈ fresh, occursT z (nthD us j (var 0)) = false := by
    intro j hj z hz
    cases h : occursT z (nthD us j (var 0))
    · rfl
    · exfalso
      rcases List.mem_append.1 (hmemLR j hj) with hm | hm
      · have := occurs_summand hm h; rw [(hfE z hz _ hlr).1] at this; exact absurd this (by simp)
      · have := occurs_summand hm h; rw [(hfE z hz _ hlr).2] at this; exact absurd this (by simp)
  have hunkEval : ∀ j < us.length, M.eval ρ' (nthD us j (var 0)) = M.eval ρ (nthD us j (var 0)) :=
    fun j hj => eval_congr _ fun z hz => hρ'out z fun hzf => by rw [hunk j hj z hzf] at hz; simp at hz
  -- the variable of a selected vector holds its share
  have hrep : ∀ k ∈ S', M.eval ρ' (zvar S' fresh k) = some ⟨A.bag, A.ofBag (U' k)⟩ := by
    intro k hk
    have hm := List.idxOf_lt_length_of_mem hk
    have hmf : S'.idxOf k < fresh.length := by rw [hflen]; exact hm
    have hz : nthD fresh (S'.idxOf k) 0 = fresh[S'.idxOf k] := nthD_of_lt _ hmf
    have hzf : fresh[S'.idxOf k] ∈ fresh := List.getElem_mem hmf
    have hidx : fresh.idxOf fresh[S'.idxOf k] = S'.idxOf k := List.idxOf_getElem hfnodup _ hmf
    have hS : S'.getD (S'.idxOf k) 0 = k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
      exact List.getElem_idxOf hm
    simp only [zvar, hz, eval, ρ', hzf, ite_true, hidx, hS]
  have hrepC : ∀ k ∈ S', cval A ρ' (zvar S' fresh k) = some (U' k) := by
    intro k hk
    simp only [cval, hrep k hk, Option.bind_some, contrib_bag hM hA]
  -- the bag variables: `θ x` evaluates to `x`'s value
  have htheta : ∀ x t, theta f us sh.basis S' fresh x = some t → M.eval ρ' t = ρ x := by
    intro x t ht
    simp only [theta, Option.map_eq_some_iff] at ht
    obtain ⟨j, hfind, rfl⟩ := ht
    have hp := List.find?_some hfind
    have hjN := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    simp only [beq_iff] at hp
    have hjx := hp
    -- the sum of the selected vectors' shares
    have hsum : msum A ρ' (S'.flatMap fun k =>
        List.replicate (entry sh.basis k j) (zvar S' fresh k)) = some (xv ⟨j, hjN⟩) := by
      rw [msum_flatMap _ (fun k => entry sh.basis k j • U' k) S'
        (fun k hk => msum_replicate (hrepC k hk) _), hU ⟨j, hjN⟩]
      congr 1
      rw [(hperm.map _).sum_eq, List.map_append, List.sum_append, hT, sum_filter_range,
        sum_filter_range, ← Finset.sum_add_distrib,
        ← Fin.sum_univ_eq_sum_range (fun k => (if alienFree us sh.nonVar sh.basis k = true then
          entry sh.basis k j • U' k else 0) + (if (!alienFree us sh.nonVar sh.basis k && decide (U' k ≠ 0)) = true
          then entry sh.basis k j • U' k else 0))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hU' k]
      cases hf : alienFree us sh.nonVar sh.basis k <;> by_cases hU0 : U k = 0 <;> simp [hf, hU0, bf, entry, bvec]
    have hjm : nthD us j (var 0) ∈ us := by rw [nthD_of_lt _ hjN]; exact List.getElem_mem hjN
    obtain ⟨x', hx', hux⟩ := hun _ hjm
    rw [hjx] at hx'
    cases hx'
    have hcx := hxv ⟨j, hjN⟩
    simp only [hjx, cval, eval] at hcx
    cases hρx : ρ x with
    | none => simp [hρx] at hcx
    | some w =>
      have hw := hsol.1 x w hρx
      rw [hux, Option.some.injEq] at hw
      obtain ⟨s2, yw⟩ := w
      simp only at hw
      subst hw
      simp only [hρx, Option.bind_some, contrib, get?_mk, Option.map_some, Option.some.injEq] at hcx
      rw [eval_acu hM hA, hsum]
      simp [← hcx, law2]
  -- the state, read through `θ` and normalized, keeps its values
  have hkeep : ∀ t, (∀ z ∈ fresh, occursT z t = false) →
      M.eval ρ' (norm M vs (subst (theta f us sh.basis S' fresh) t)) = M.eval ρ t := by
    intro t ht
    rw [eval_norm hM hWS', eval_subst]
    refine eval_congr t fun x hx => ?_
    simp only [substV]
    cases hθ : theta f us sh.basis S' fresh x with
    | some u => exact htheta x u hθ
    | none => exact hρ'out x fun hxf => by rw [ht x hxf] at hx; exact absurd hx (by simp)
  have hkeep' : ∀ (bv : List Nat) t, (∀ z ∈ fresh, occursT z t = false) →
      M.eval ρ' (acuUpd M vs bv (theta f us sh.basis S' fresh) t) = M.eval ρ t := by
    intro bv t ht
    unfold acuUpd
    split
    · exact hkeep t ht
    · exact eval_congr t fun z hz => hρ'out z fun hzf => by rw [ht z hzf] at hz; exact absurd hz (by simp)
  simp only [List.getElem_map, hsj]
  refine ⟨⟨hWS', fun e he => ?_⟩, ?_⟩
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    have he0' := List.mem_of_mem_eraseIdx he0
    obtain ⟨w, h1, h2⟩ := hsol.2 e0 he0'
    exact ⟨w, by simp only; rw [hkeep' _ _ fun z hz => (hfE z hz e0 he0').1]; exact h1,
      by simp only; rw [hkeep' _ _ fun z hz => (hfE z hz e0 he0').2]; exact h2⟩
  · rw [List.map_map]
    exact List.map_congr_left fun t ht => hkeep' _ t fun z hz => hfα z hz t ht

/-- PURIFY keeps every solution: the fresh variables take their atoms' values. -/
theorem purify_sound (hM : M.Lawful) {vs : List Nat} {ρ : M.Valuation} {α : List Term}
    {E : List Eqn} {f i : Nat} {A : AcuOp M.T} (hA : M.acu? f = some A) {l r : Term}
    {atoms : List Term} {fresh : List Nat} (hE : nth E i = some (l, r))
    (hsl : tsort M vs l = some A.bag) (hlen : atoms.length = fresh.length)
    (hfr : freshOk vs A.bag α E fresh = true)
    (hmem : ∀ u ∈ atoms, u ∈ summands f l ++ summands f r) (hsol : M.Sol vs ρ E) :
    ∃ ρ', M.Sol vs ρ' (purifyEqs M vs f i atoms fresh l r E) ∧
      α.map (M.eval ρ') = α.map (M.eval ρ) := by
  classical
  have hlr : (l, r) ∈ E := by
    rw [nth_eq_getElem?] at hE; exact List.mem_of_getElem? hE
  obtain ⟨v, hvl, hvr⟩ := hsol.2 _ hlr
  have hvs := M.tsort_eval hsol.1 hvl
  rw [hsl, Option.some.injEq] at hvs
  obtain ⟨s0, y⟩ := v
  simp only at hvs
  subst hvs
  have hL := msum_summands hM hA hvl
  have hR := msum_summands hM hA hvr
  obtain ⟨-, law2, -⟩ := acu_law hM hA
  simp only [freshOk, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.any_eq_false] at hfr
  have hfnodup : fresh.Nodup := List.nodup_iff_count_le_one.2 fun z => by
    by_cases hz : z ∈ fresh
    · exact (hfr z hz).1.1.2.le
    · rw [List.count_eq_zero_of_not_mem hz]; omega
  have hfvs : ∀ z ∈ fresh, vs[z]? = some A.bag := fun z hz => (hfr z hz).1.1.1
  have hfα : ∀ z ∈ fresh, ∀ t ∈ α, occursT z t = false := fun z hz t ht => by
    simpa using (hfr z hz).1.2 t ht
  have hfE : ∀ z ∈ fresh, ∀ e ∈ E, occursT z e.1 = false ∧ occursT z e.2 = false :=
    fun z hz e he => by simpa [Bool.or_eq_true, not_or] using (hfr z hz).2 e he
  let ρ' : M.Valuation := fun z =>
    if z ∈ fresh then M.eval ρ (nthD atoms (fresh.idxOf z) (var 0)) else ρ z
  have hρ'out : ∀ z, z ∉ fresh → ρ' z = ρ z := fun z hz => by simp [ρ', hz]
  -- terms without fresh variables keep their values
  have hkeep : ∀ t, (∀ z ∈ fresh, occursT z t = false) → M.eval ρ' t = M.eval ρ t :=
    fun t ht => (eval_congr t fun z hz => (hρ'out z fun hzf => by
      rw [ht z hzf] at hz; exact absurd hz (by simp)).symm).symm
  have hsumm : ∀ t ∈ summands f l ++ summands f r, M.eval ρ' t = M.eval ρ t := by
    intro t ht
    refine hkeep t fun z hz => ?_
    cases h : occursT z t
    · rfl
    · rcases List.mem_append.1 ht with hm | hm
      · have := occurs_summand hm h; rw [(hfE z hz _ hlr).1] at this; exact absurd this (by simp)
      · have := occurs_summand hm h; rw [(hfE z hz _ hlr).2] at this; exact absurd this (by simp)
  -- a naming pair: the variable holds its atom's value
  have hzip : ∀ p ∈ atoms.zip fresh, ρ' p.2 = M.eval ρ p.1 := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    have hka : k < atoms.length := by simp at hk; omega
    have hkf : k < fresh.length := hlen ▸ hka
    simp only [List.getElem_zip]
    have hm : fresh[k] ∈ fresh := List.getElem_mem hkf
    simp only [ρ', hm, ite_true, List.idxOf_getElem hfnodup _ hkf, nthD_of_lt _ hka]
  -- an atom's value is a bag
  have hatom : ∀ u ∈ atoms, ∃ w : M.T A.bag, M.eval ρ u = some ⟨A.bag, w⟩ := by
    intro u hu
    obtain ⟨a, ha⟩ : ∃ a, cval A ρ u = some a := by
      rcases List.mem_append.1 (hmem u hu) with h | h
      · exact msum_mem hL _ h
      · exact msum_mem hR _ h
    simp only [cval] at ha
    cases he : M.eval ρ u with
    | none => simp [he] at ha
    | some v =>
      simp only [he, Option.bind_some, contrib, Option.map_eq_some_iff] at ha
      obtain ⟨w, hg, -⟩ := ha
      exact ⟨w, by rw [M.get?_eq_some hg]⟩
  have hWS' : M.WS vs ρ' := by
    intro z w hz
    by_cases hzf : z ∈ fresh
    · have hi : fresh.idxOf z < atoms.length := hlen ▸ List.idxOf_lt_length_of_mem hzf
      simp only [ρ', hzf, ite_true, nthD_of_lt _ hi] at hz
      obtain ⟨w0, hw0⟩ := hatom _ (List.getElem_mem hi)
      rw [hw0, Option.some.injEq] at hz
      subst hz
      exact hfvs z hzf
    · rw [hρ'out z hzf] at hz; exact hsol.1 z w hz
  -- the purified summands keep their values
  have hpT : ∀ t ∈ summands f l ++ summands f r,
      cval A ρ' (purifyT atoms fresh t) = cval A ρ t := by
    intro t ht
    unfold purifyT
    split
    · next p hp =>
      have hpt := List.find?_some hp
      rw [beq_iff] at hpt
      simp only [cval, eval, hzip p (List.mem_of_find?_eq_some hp), hpt]
    · simp only [cval, hsumm t ht]
  have hmsum : ∀ ts : List Term, (∀ t ∈ ts, t ∈ summands f l ++ summands f r) →
      msum A ρ' (ts.map (purifyT atoms fresh)) = msum A ρ ts := by
    intro ts
    induction ts with
    | nil => intro; rfl
    | cons t ts ih =>
      intro h
      simp only [List.map_cons, msum, hpT t (h t (by simp)), ih fun u hu => h u (by simp [hu])]
  have hside : ∀ t, (t = l ∨ t = r) →
      M.eval ρ' (norm M vs (acu f ((summands f t).map (purifyT atoms fresh)))) =
        some ⟨A.bag, y⟩ := by
    intro t ht
    rw [eval_norm hM hWS', eval_acu hM hA, hmsum _ fun u hu => by
      rcases ht with rfl | rfl <;> simp [hu]]
    rcases ht with rfl | rfl
    · rw [hL]; simp [law2]
    · rw [hR]; simp [law2]
  refine ⟨ρ', ⟨hWS', fun e he => ?_⟩, ?_⟩
  · simp only [purifyEqs, List.mem_append, List.mem_map] at he
    rcases he with he | ⟨p, hp, rfl⟩
    · rcases List.mem_or_eq_of_mem_set he with he | rfl
      · obtain ⟨w, h1, h2⟩ := hsol.2 e he
        exact ⟨w, by rw [hkeep _ fun z hz => (hfE z hz e he).1]; exact h1,
          by rw [hkeep _ fun z hz => (hfE z hz e he).2]; exact h2⟩
      · exact ⟨⟨A.bag, y⟩, hside l (Or.inl rfl), hside r (Or.inr rfl)⟩
    · have hu := (List.of_mem_zip hp).1
      obtain ⟨w, hw⟩ := hatom _ hu
      refine ⟨⟨A.bag, w⟩, ?_, ?_⟩
      · rw [hsumm _ (hmem _ hu)]; exact hw
      · simp only [eval]; rw [hzip p hp]; exact hw
  · exact List.map_congr_left fun t ht => hkeep t fun z hz => hfα z hz t ht

end Model

end Reflect
