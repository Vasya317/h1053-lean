module

public import PublicationFormalization.H1053.F05B5CoverReduction

namespace PublicationFormalization.H1053

namespace B5Grid

/-- Traverse only as many branches of a concatenated enumeration as
needed to fill a prefix. Each branch gets its own remaining budget. -/
@[expose] public def takeFlatMap {α β : Type*} (f : α → Nat → List β) :
    List α → Nat → List β
  | [], _ => []
  | _ :: _, 0 => []
  | x :: xs, k + 1 =>
    let chunk := f x (k + 1)
    chunk ++ takeFlatMap f xs (k + 1 - chunk.length)

private theorem takeFlatMap_eq {α β : Type*} (f : α → Nat → List β) (g : α → List β)
    (h : ∀ x k, f x k = (g x).take k) (xs : List α) (k : Nat) :
    takeFlatMap f xs k = (xs.flatMap g).take k := by
  induction xs generalizing k with
  | nil => simp [takeFlatMap]
  | cons x xs ih =>
    cases k with
    | zero => simp [takeFlatMap]
    | succ k =>
      simp only [takeFlatMap, List.flatMap_cons, h]
      rw [ih, List.take_append, List.length_take]
      rw [show k + 1 - min (k + 1) (g x).length = k + 1 - (g x).length by omega]

/-- Descending prefix of the standard ascending deficit enumeration. -/
@[expose] public def powersDescTake : List Nat → Nat → Nat → List (List Nat)
  | [], degree, k => (if degree = 0 then [[]] else []).take k
  | cap :: caps, degree, k =>
    takeFlatMap (fun a l => (powersDescTake caps (degree - a) l).map (a :: ·))
      (List.range (min cap degree + 1)).reverse k

private theorem powersDescTake_eq (caps : List Nat) (degree k : Nat) :
    powersDescTake caps degree k = (f06Powers caps degree).reverse.take k := by
  induction caps generalizing degree k with
  | nil => by_cases hd : degree = 0 <;> simp [powersDescTake, f06Powers, hd]
  | cons cap caps ih =>
    simp only [powersDescTake, f06Powers, List.reverse_flatMap]
    apply takeFlatMap_eq
    intro a l
    simp only [ih, List.map_take, Function.comp_apply, List.map_reverse]

@[expose] public def suggestedLate (caps : List Nat) (degree k : Nat) : List (List Nat) :=
  (powersDescTake caps degree k).map (f06Complement caps)

/-- The accelerated enumeration returns exactly the original list, in
the original order. No external shadow count is trusted. -/
public theorem suggestedLate_eq (caps : List Nat) (degree k : Nat) :
    suggestedLate caps degree k = (f06Targets caps degree).reverse.take k := by
  rw [suggestedLate, powersDescTake_eq, f06Targets, ← List.map_reverse, List.map_take]

@[expose] public def wide (_B M full : Nat) : List Nat := List.range (f05CeilDiv full M + 1)

/-- For width zero retain the reference grid. Otherwise keep the two
integer neighbors of the remaining target dimension. -/
@[expose] public def compact (B M full : Nat) : List Nat :=
  if M = 0 then wide B M full else [B / M, f05CeilDiv B M]

private theorem ceil_mono (B full M : Nat) (h : B ≤ full) :
    f05CeilDiv B M ≤ f05CeilDiv full M := by
  have hdiv := Nat.div_le_div_right h (c := M)
  by_cases he : B / M = full / M
  · unfold f05CeilDiv
    rw [he]
    by_cases hf : full % M = 0
    · have hB := Nat.div_add_mod' B M
      have hF := Nat.div_add_mod' full M
      rw [he] at hB
      have hb : B % M = 0 := by omega
      simp [hb, hf]
    · by_cases hb : B % M = 0 <;> simp [hb, hf]
  · unfold f05CeilDiv
    split <;> split <;> omega

private theorem compact_subset {B M full z : Nat} (hB : B ≤ full)
    (hz : z ∈ compact B M full) : z ∈ wide B M full := by
  by_cases hM : M = 0
  · simpa [compact, hM] using hz
  · simp only [compact, ite_eq_right hM, List.mem_cons, List.not_mem_nil, or_false] at hz
    unfold wide
    apply List.mem_range.mpr
    have hj : B / M ≤ f05CeilDiv B M := by unfold f05CeilDiv; omega
    have hf := ceil_mono B full M hB
    rcases hz with rfl | rfl <;> omega

private theorem compact_dominates (B M full r k : Nat) (hr : r ≤ M)
    (hk : k ∈ wide B M full) :
    ∃ z ∈ compact B M full, f05CoverageCost B M r z ≤ f05CoverageCost B M r k := by
  by_cases hM : M = 0
  · exact ⟨k, by simpa only [compact, ite_eq_left hM] using hk, le_rfl⟩
  · obtain ⟨z, hz, hc⟩ := f05NearestLinearCover B M r k (Nat.pos_of_ne_zero hM) hr
    exact ⟨z, by simpa only [compact, ite_eq_right hM, List.mem_cons, List.not_mem_nil, or_false] using hz, hc⟩

@[expose] public def profileWith (grid : Nat → Nat → Nat → List Nat) (n c : Nat) : List Int :=
  let q := n - c
  let caps := List.replicate q 1 ++ List.replicate c 2
  let H := f05B5Hilbert q c 3
  let M := f05B5Hilbert q c 2
  let H4 := f05B5Hilbert q c 4
  let late := suggestedLate caps 4 n
  let quadratic := f06Powers caps 2
  let sig := (List.range 4).map fun s => quadratic.countP fun w =>
    (late.take (n - s)).any (f05MonomialDivides w)
  let countsM := List.range (f05CeilDiv H M + 1)
  let positiveS := (List.range 3).flatMap fun z =>
    let s := z + 1
    let T := f05B5CoordinateMax q c 3 s
    if T = 0 then [] else
      let d := f05B5LinearStratumDimension n s T
      countsM.flatMap fun m => (grid (H - m * M) n H).map fun l =>
        ((m * sig[s]! + l * (n - s) + (H - m * M - l * n) : Nat) : Int) - d
  let zeroS := (List.range (M - sig[0]!)).flatMap fun z =>
    let k := z + 1
    (grid H M H).flatMap fun m =>
      let r : Int := (f05CoverageCost H M (M - k) m : Nat)
      (if 2 ≤ q then
        [r - f05B5QuadraticOnlyDimension n c H (f05B5Hilbert (q - 2) c 3) (q.choose 2) k]
        else []) ++
      (if 0 < c then [r - f05B5QuadraticCubicDimension H (f05B5Hilbert q (c - 1) 3) M k] else [])
  let linearU4 := (List.range 4).flatMap fun z =>
    let s := z + 1
    let T := f05B5CoordinateMax q c 4 s
    if T = 0 then [] else
      (grid H4 n H4).map fun m =>
        ((f05CoverageCost H4 n (n - s) m : Nat) : Int) - f05B5LinearStratumDimension n s T
  positiveS ++ zeroS ++ linearU4

end B5Grid

open B5Grid

/-- Small exact replay grid. The original retains all rows for traceability. -/
@[expose] public def f05B5CompactProfileMargins (n c : Nat) : List Int := profileWith compact n c

private theorem reference_eq (n c : Nat) :
    profileWith wide n c = f05B5ProfileMargins n c := by
  simp only [profileWith, suggestedLate_eq]
  rfl

/-- Every row in the small grid also occurs in the exact reference grid. -/
public theorem f05B5CompactProfile_subset (n c : Nat) :
    f05B5CompactProfileMargins n c ⊆ f05B5ProfileMargins n c := by
  intro x hx
  rw [← reference_eq]
  simp only [f05B5CompactProfileMargins, profileWith, List.mem_append, List.mem_flatMap] at hx ⊢
  rcases hx with (⟨z, hz, hx⟩ | ⟨z, hz, m, hm, hx⟩) | ⟨z, hz, hx⟩
  · left; left
    refine ⟨z, hz, ?_⟩
    by_cases h : f05B5CoordinateMax (n - c) c 3 (z + 1) = 0
    · simp only [ite_eq_left h] at hx ⊢
      exact hx
    · simp only [ite_eq_right h] at hx ⊢
      obtain ⟨m, hm, hmap⟩ := List.mem_flatMap.mp hx
      obtain ⟨l, hsmall, he⟩ := List.mem_map.mp hmap
      subst x
      exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨l,
        compact_subset (Nat.sub_le _ _) hsmall, rfl⟩⟩
  · left; right
    exact ⟨z, hz, m, compact_subset le_rfl hm, hx⟩
  · right
    refine ⟨z, hz, ?_⟩
    by_cases h : f05B5CoordinateMax (n - c) c 4 (z + 1) = 0
    · simp only [ite_eq_left h] at hx ⊢
      exact hx
    · simp only [ite_eq_right h] at hx ⊢
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨m, compact_subset le_rfl hm, rfl⟩

/-- Every reference row has a row of no greater value in the small grid.
This transports positivity of all exact rows without trusting samples. -/
public theorem f05B5CompactProfile_dominates (n c : Nat) {x : Int}
    (hx : x ∈ f05B5ProfileMargins n c) :
    ∃ y ∈ f05B5CompactProfileMargins n c, y ≤ x := by
  rw [← reference_eq] at hx
  simp only [profileWith, List.mem_append, List.mem_flatMap] at hx
  rcases hx with (⟨z, hz, hx⟩ | ⟨z, hz, m, hm, hx⟩) | ⟨z, hz, hx⟩
  · split at hx
    · simp at hx
    · obtain ⟨m, hm, hmap⟩ := List.mem_flatMap.mp hx
      obtain ⟨l, hwide, he⟩ := List.mem_map.mp hmap
      subst x
      obtain ⟨l', hl', hcost⟩ := compact_dominates _ _ _ _ l (Nat.sub_le n (z + 1)) hwide
      let caps := List.replicate (n - c) 1 ++ List.replicate c 2
      let late := suggestedLate caps 4 n
      let sig := (List.range 4).map fun s => (f06Powers caps 2).countP fun w =>
        (late.take (n - s)).any (f05MonomialDivides w)
      let A := m * sig[z + 1]!
      let B := f05B5Hilbert (n - c) c 3 - m * f05B5Hilbert (n - c) c 2
      let D := f05B5LinearStratumDimension n (z + 1) (f05B5CoordinateMax (n - c) c 3 (z + 1))
      refine ⟨((A + l' * (n - (z + 1)) + (B - l' * n) : Nat) : Int) - D, ?_, ?_⟩
      · simp only [f05B5CompactProfileMargins, profileWith, List.mem_append, List.mem_flatMap]
        left; left
        refine ⟨z, hz, ?_⟩
        simp only [ite_eq_right ‹_ ≠ 0›]
        exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨l', hl', rfl⟩⟩
      · apply Int.sub_le_sub_right
        apply Int.ofNat_le.mpr
        change A + l' * (n - (z + 1)) + (B - l' * n) ≤ A + l * (n - (z + 1)) + (B - l * n)
        change f05CoverageCost B n (n - (z + 1)) l' ≤ f05CoverageCost B n (n - (z + 1)) l at hcost
        unfold f05CoverageCost at hcost
        omega
  · obtain ⟨m', hm', hcost⟩ := compact_dominates _ _ _ _ m
      (Nat.sub_le (f05B5Hilbert (n - c) c 2) (z + 1)) hm
    rcases hx with hx | hx
    · split at hx
      · simp only [List.mem_singleton] at hx
        subst x
        refine ⟨_, ?_, Int.sub_le_sub_right (Int.ofNat_le.mpr hcost) _⟩
        simp only [f05B5CompactProfileMargins, profileWith, List.mem_append, List.mem_flatMap]
        left; right
        refine ⟨z, hz, m', hm', Or.inl ?_⟩
        simp only [ite_eq_left ‹_ ≤ _›, List.mem_singleton]
      · simp at hx
    · split at hx
      · simp only [List.mem_singleton] at hx
        subst x
        refine ⟨_, ?_, Int.sub_le_sub_right (Int.ofNat_le.mpr hcost) _⟩
        simp only [f05B5CompactProfileMargins, profileWith, List.mem_append, List.mem_flatMap]
        left; right
        refine ⟨z, hz, m', hm', Or.inr ?_⟩
        simp only [ite_eq_left ‹0 < c›, List.mem_singleton]
      · simp at hx
  · split at hx
    · simp at hx
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      obtain ⟨m', hm', hcost⟩ := compact_dominates _ _ _ _ m (Nat.sub_le n (z + 1)) hm
      refine ⟨_, ?_, Int.sub_le_sub_right (Int.ofNat_le.mpr hcost) _⟩
      simp only [f05B5CompactProfileMargins, profileWith, List.mem_append, List.mem_flatMap]
      right
      refine ⟨z, hz, ?_⟩
      simp only [ite_eq_right ‹_ ≠ 0›]
      exact List.mem_map.mpr ⟨m', hm', rfl⟩

@[expose] public def f05B5CompactMarginsAt (n : Nat) : List Int :=
  ((List.range (n + 1)).filter fun c => 11 ≤ n + c).flatMap (f05B5CompactProfileMargins n)

private theorem min_eq_of_subset_dominates (small big : List Int) (hsub : small ⊆ big)
    (hdom : ∀ x ∈ big, ∃ y ∈ small, y ≤ x) : small.min? = big.min? := by
  cases hs : small.min? with
  | some m =>
    symm
    have ⟨hm, hmin⟩ := List.min?_eq_some_iff.mp hs
    apply List.min?_eq_some_iff.mpr
    refine ⟨hsub hm, fun x hx => ?_⟩
    obtain ⟨y, hy, hle⟩ := hdom x hx
    exact (hmin y hy).trans hle
  | none =>
    symm
    apply List.min?_eq_none_iff.mpr
    rw [List.min?_eq_none_iff.mp hs] at hdom
    cases big with
    | nil => rfl
    | cons x xs =>
      obtain ⟨y, hy, _⟩ := hdom x List.mem_cons_self
      simp at hy

/-- The exact per-profile minimum, including an empty profile, is retained. -/
public theorem f05B5CompactProfile_min_eq (n c : Nat) :
    (f05B5CompactProfileMargins n c).min? = (f05B5ProfileMargins n c).min? :=
  min_eq_of_subset_dominates _ _ (f05B5CompactProfile_subset n c)
    (fun _ hx => f05B5CompactProfile_dominates n c hx)

/-- The exact per-size minimum computed on the compressed grid is the
archived exhaustive minimum, with no change to the admissible profiles. -/
public theorem f05B5CompactMarginsAt_min_eq (n : Nat) :
    (f05B5CompactMarginsAt n).min? = (f05B5MarginsAt n).min? := by
  apply min_eq_of_subset_dominates
  · intro x hx
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨c, hc, f05B5CompactProfile_subset n c hm⟩
  · intro x hx
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, hle⟩ := f05B5CompactProfile_dominates n c hm
    exact ⟨y, List.mem_flatMap.mpr ⟨c, hc, hy⟩, hle⟩

end PublicationFormalization.H1053
