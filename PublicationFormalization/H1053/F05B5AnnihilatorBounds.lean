module

public import PublicationFormalization.H1053.F05B5CoverReduction
public import PublicationFormalization.H1053.F05CubicWindows
public import PublicationFormalization.H1053.F05MixedSocleConstraints

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

public theorem f05PowerCount_perm {l r : List Nat} (h : l.Perm r) (u : Nat) :
    f06PowerCount l u = f06PowerCount r u := by
  have hp : f06BaselinePolynomial l = f06BaselinePolynomial r := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [f06BaselinePolynomial_cons, ih]
    | swap => simp only [f06BaselinePolynomial_cons]; ac_rfl
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hc := congrArg (fun P : Polynomial Int => P.coeff u) hp
  rw [f06BaselinePolynomial_coeff, f06BaselinePolynomial_coeff] at hc
  exact Int.ofNat_inj.mp hc

private theorem mixedList_perm (l : List Nat) (h : ∀ x ∈ l, x = 1 ∨ x = 2) :
    l.Perm (List.replicate (l.count 1) 1 ++ List.replicate (l.count 2) 2) := by
  apply List.perm_iff_count.mpr
  intro x
  rcases eq_or_ne x 1 with rfl | h1
  · simp [List.count_append, List.count_replicate]
  rcases eq_or_ne x 2 with rfl | h2
  · simp [List.count_append, List.count_replicate]
  · have hm : x ∉ l := fun hx => (h x hx).elim h1 h2
    rw [List.count_eq_zero_of_not_mem hm, List.count_append, List.count_replicate, List.count_replicate]
    simp [Ne.symm h1, Ne.symm h2]

private theorem remaining_count (cap : F06Exponent n) (S : Finset (Fin n)) (a : Nat) :
    (f06RemainingCaps cap S).count a =
      (List.ofFn fun i => cap i).count a - (S.filter fun i => cap i = a).card := by
  classical
  let E := (Fintype.equivFin {i : Fin n // i ∉ S}).symm
  let g := E.toEmbedding.trans (Function.Embedding.subtype fun i => i ∉ S)
  let W := Finset.univ.filter fun i : Fin n => cap i = a
  let R := Finset.univ.filter fun i => cap (g i) = a
  have he : R.map g = W \ S := by
    ext i
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (E j).property⟩
    · intro h
      obtain ⟨hW, hS⟩ := Finset.mem_sdiff.mp h
      let j := E.symm ⟨i, hS⟩
      have hj : g j = i := congrArg Subtype.val (E.apply_symm_apply ⟨i, hS⟩)
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm ▸ (Finset.mem_filter.mp hW).2⟩, hj⟩
  have hinter : S ∩ W = S.filter fun i => cap i = a := by ext i; simp [W]
  rw [f06RemainingCaps, List.count_ofFn, List.count_ofFn]
  change R.card = W.card - _
  rw [← Finset.card_map g, he, Finset.card_sdiff, hinter]

private theorem selected_partition (cap : F06Exponent n) (S : Finset (Fin n))
    (hcaps : ∀ i, cap i = 1 ∨ cap i = 2) :
    let A := S.filter fun k => cap k = 1
    let B := S.filter fun k => cap k = 2
    A.card + B.card = S.card ∧ ∑ k ∈ S, cap k = A.card + 2 * B.card := by
  classical
  let A := S.filter fun k => cap k = 1
  let B := S.filter fun k => cap k = 2
  have hb : (S.filter fun k => ¬ cap k = 1) = B := by
    ext k
    simp only [B, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hcaps k).resolve_left h.2⟩,
      fun h => ⟨h.1, fun h1 => by omega⟩⟩
  change A.card + B.card = S.card ∧ ∑ k ∈ S, cap k = A.card + 2 * B.card
  constructor
  · rw [← hb]
    exact Finset.card_filter_add_card_filter_not _
  · have hs := Finset.sum_filter_add_sum_filter_not S (fun k => cap k = 1) (fun k => cap k)
    rw [hb] at hs
    have ha : ∑ k ∈ A, cap k = A.card := by
      calc
        _ = ∑ _ ∈ A, (1 : Nat) := Finset.sum_congr rfl fun _ hk => (Finset.mem_filter.mp hk).2
        _ = _ := by simp
    have hb' : ∑ k ∈ B, cap k = 2 * B.card := by
      calc
        _ = ∑ _ ∈ B, (2 : Nat) := Finset.sum_congr rfl fun _ hk => (Finset.mem_filter.mp hk).2
        _ = _ := by simp [Nat.mul_comm]
    change (∑ k ∈ A, cap k) + (∑ k ∈ B, cap k) = _ at hs
    rw [ha, hb'] at hs
    exact hs.symm

/-- The geometric coordinate common annihilator has exactly the finite
Hilbert coefficient used in the replay, for the actual counts of selected
quadratic and cubic coordinates, regardless of their enumeration order. -/
public theorem f05MixedCoordinateAnnihilator_exact (cap : F06Exponent n) (S : Finset (Fin n)) (u : Nat)
    (hcaps : ∀ k, cap k = 1 ∨ cap k = 2) (K : Type*) [Field K] :
    let q := (List.ofFn fun k => cap k).count 1
    let c := (List.ofFn fun k => cap k).count 2
    let i := (S.filter fun k => cap k = 1).card
    let j := (S.filter fun k => cap k = 2).card
    i ≤ q ∧ j ≤ c ∧ i + j = S.card ∧
    Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) =
      if i + 2 * j ≤ u then
        f06PowerCount (List.replicate (q-i) 1 ++ List.replicate (c-j) 2) (u-i-2*j) else 0 := by
  classical
  let q := (List.ofFn fun k => cap k).count 1
  let c := (List.ofFn fun k => cap k).count 2
  let i := (S.filter fun k => cap k = 1).card
  let j := (S.filter fun k => cap k = 2).card
  have hq : i ≤ q := by
    unfold q i
    rw [List.count_ofFn]
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  have hc : j ≤ c := by
    unfold c j
    rw [List.count_ofFn]
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  obtain ⟨hs, hw⟩ := selected_partition cap S hcaps
  refine ⟨hq, hc, hs, ?_⟩
  change Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) =
    if i + 2 * j ≤ u then
      f06PowerCount (List.replicate (q-i) 1 ++ List.replicate (c-j) 2) (u-i-2*j) else 0
  rw [f06CoordinateAnnihilatorCount, hw]
  by_cases hsize : i + 2 * j ≤ u
  · rw [ite_eq_left hsize, ite_eq_left hsize, Nat.sub_add_eq]
    let l := f06RemainingCaps cap S
    have hl : ∀ a ∈ l, a = 1 ∨ a = 2 := by
      intro a ha
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp ha
      exact hcaps ((Fintype.equivFin {k : Fin n // k ∉ S}).symm x).val
    have hperm := mixedList_perm l hl
    have h1 : l.count 1 = q - i := remaining_count cap S 1
    have h2 : l.count 2 = c - j := remaining_count cap S 2
    rw [h1, h2] at hperm
    exact f05PowerCount_perm hperm _
  · rw [ite_eq_right hsize, ite_eq_right hsize]

/-- The original degree-at-most-four interface uses its specialized
coefficient evaluator; the coordinate calculation itself has no bound on degree. -/
public theorem f05B5CoordinateAnnihilator_exact (cap : F06Exponent n) (S : Finset (Fin n)) (u : Nat)
    (hu : u ≤ 4) (hcaps : ∀ k, cap k = 1 ∨ cap k = 2) (K : Type*) [Field K] :
    let q := (List.ofFn fun k => cap k).count 1
    let c := (List.ofFn fun k => cap k).count 2
    let i := (S.filter fun k => cap k = 1).card
    let j := (S.filter fun k => cap k = 2).card
    i ≤ q ∧ j ≤ c ∧ i + j = S.card ∧
    Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) =
      if i + 2 * j ≤ u then f05B5Hilbert (q - i) (c - j) (u - i - 2 * j) else 0 := by
  classical
  dsimp only
  obtain ⟨hq,hc,hs,he⟩ := f05MixedCoordinateAnnihilator_exact cap S u hcaps K
  refine ⟨hq,hc,hs,he.trans ?_⟩
  by_cases h : (S.filter fun k=>cap k=1).card+2*(S.filter fun k=>cap k=2).card≤u
  · simp only [ite_eq_left h]
    exact (f05B5Hilbert_eq _ _ _ (by omega)).symm
  · simp only [ite_eq_right h]

private theorem fold_preserves {α : Type*} (f : Nat → α → Nat) (xs : List α)
    (h : ∀ a x, a ≤ f a x) (b : Nat) : b ≤ xs.foldl f b := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons x xs ih => exact (h b x).trans (ih (f b x))

private theorem fold_ge_candidate {α : Type*} (f : Nat → α → Nat) (xs : List α)
    (h : ∀ a x, a ≤ f a x) (b lo : Nat) (x : α) (hx : x ∈ xs)
    (hc : ∀ a, lo ≤ f a x) : lo ≤ xs.foldl f b := by
  induction xs generalizing b with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact (hc b).trans (fold_preserves f ys h (f b x))
    · exact ih (f b y) hy

private theorem coordinateMax_ge (q c u s i j : Nat) (hi : i ≤ q) (hj : j ≤ c)
    (hs : i + j = s) (hd : i + 2 * j ≤ u) :
    f05B5Hilbert (q - i) (c - j) (u - i - 2 * j) ≤ f05B5CoordinateMax q c u s := by
  let f (T x : Nat) := if s - x ≤ q ∧ x ≤ c ∧ s - x + 2 * x ≤ u then
    max T (f05B5Hilbert (q - (s - x)) (c - x) (u - (s - x) - 2 * x)) else T
  have hf (a x : Nat) : a ≤ f a x := by
    change a ≤ if _ then max a _ else a
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hentry (a : Nat) : f05B5Hilbert (q - i) (c - j) (u - i - 2 * j) ≤ f a j := by
    change _ ≤ if _ then _ else a
    rw [show s - j = i by omega, ite_eq_left ⟨hi, hj, hd⟩]
    exact le_max_right _ _
  exact fold_ge_candidate f (List.range (s + 1)) hf 0 _ j (List.mem_range.mpr (by omega)) hentry

/-- Any coordinate subspace is bounded by the exact finite maximum. -/
public theorem f05B5CoordinateMax_upper (cap : F06Exponent n) (S : Finset (Fin n)) (u : Nat)
    (hu : u ≤ 4) (hcaps : ∀ k, cap k = 1 ∨ cap k = 2) (K : Type*) [Field K] :
    Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) ≤
      f05B5CoordinateMax ((List.ofFn fun k => cap k).count 1) ((List.ofFn fun k => cap k).count 2) u S.card := by
  obtain ⟨hi, hj, hs, he⟩ := f05B5CoordinateAnnihilator_exact cap S u hu hcaps K
  rw [he]
  split
  · exact coordinateMax_ge _ _ _ _ _ _ hi hj hs ‹_›
  · exact Nat.zero_le _

/-- Arbitrary linear subspaces, not only coordinate subspaces, satisfy
the same bound by the already verified pivot degeneration. -/
public theorem f05B5LinearAnnihilator_upper (cap : F06Exponent n) (u : Nat)
    (hu : u ≤ 4) (hcaps : ∀ k, cap k = 1 ∨ cap k = 2) (U : Submodule K (Fin n → K)) :
    Module.finrank K (f06LinearAnnihilator cap u U) ≤
      f05B5CoordinateMax ((List.ofFn fun k => cap k).count 1) ((List.ofFn fun k => cap k).count 2)
        u (Module.finrank K U) := by
  have hc := f05B5CoordinateMax_upper cap (f06LinearPivotSet U) u hu hcaps K
  rw [f06LinearPivotSet_card] at hc
  exact (f06LinearAnnihilator_finrank_le_coordinate cap u U).trans hc

end PublicationFormalization.H1053
