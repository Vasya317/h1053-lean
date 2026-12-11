module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Dedup
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

/-- Keep every positive attainable breakpoint at most `H`, and always
retain the ambient dimension. -/
@[expose] public def f05Endpoints (H : Nat) (envelopes : List (List Nat)) : Finset Nat :=
  insert H (envelopes.flatten.toFinset.filter fun x => 0 < x ∧ x ≤ H)

public theorem f05EndpointEligible (H : Nat) (envelopes : List (List Nat))
    {d : Nat} (hd : d ≤ H) : ((f05Endpoints H envelopes).filter fun x => d ≤ x).Nonempty := by
  refine ⟨H, ?_⟩
  simp [f05Endpoints, hd]

/-- The first right endpoint at or beyond `d`. -/
@[expose] public def f05RightEndpoint (H : Nat) (envelopes : List (List Nat))
    (d : Nat) (hd : d ≤ H) : Nat :=
  ((f05Endpoints H envelopes).filter fun x => d ≤ x).min' (f05EndpointEligible H envelopes hd)

public theorem f05RightEndpoint_spec (H : Nat) (envelopes : List (List Nat))
    (d : Nat) (hd : d ≤ H) :
    let e := f05RightEndpoint H envelopes d hd
    e ∈ f05Endpoints H envelopes ∧ d ≤ e ∧ e ≤ H := by
  intro e
  have he := Finset.min'_mem _ (f05EndpointEligible H envelopes hd)
  change e ∈ (f05Endpoints H envelopes).filter (fun x => d ≤ x) at he
  obtain ⟨hm, hde⟩ := Finset.mem_filter.mp he
  refine ⟨hm, hde, ?_⟩
  simp only [f05Endpoints, Finset.mem_insert, Finset.mem_filter] at hm
  rcases hm with h | h
  · exact h.le
  · exact h.2.2

/-- Every individual comparison used by a lower-rank lookup has the exact
same truth value at `d` and at its right endpoint. Values above `H` are
allowed in input tables, but cannot change this conclusion. -/
public theorem f05Threshold_at_right (H : Nat) (envelopes : List (List Nat))
    (d : Nat) (hd : d ≤ H) (hpos : 0 < d) (x : Nat) (hx : x ∈ envelopes.flatten) :
    d ≤ x ↔ f05RightEndpoint H envelopes d hd ≤ x := by
  have ⟨_, hde, heH⟩ := f05RightEndpoint_spec H envelopes d hd
  constructor
  · intro hdx
    by_cases hxH : x ≤ H
    · apply Finset.min'_le
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_insert_of_mem ?_, hdx⟩
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hpos.trans_le hdx, hxH⟩
    · exact heH.trans (Nat.le_of_lt (Nat.lt_of_not_ge hxH))
  · exact hde.trans

private theorem findIdx_eq_on_members {α : Type*} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = q x) : xs.findIdx p = xs.findIdx q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findIdx_cons, List.findIdx_cons, h x (List.mem_cons_self)]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- First qualifying rank in each saved row. On monotone input this is
the lower-rank lookup `bisect_left`; absent thresholds yield row length. -/
@[expose] public def f05BaseRanks (envelopes : List (List Nat)) (d : Nat) : List Nat :=
  envelopes.map fun row => row.findIdx (fun x => decide (d ≤ x))

public theorem f05BaseRanks_at_right (H : Nat) (envelopes : List (List Nat)) (d : Nat)
    (hd : d ≤ H) (hpos : 0 < d) :
    f05BaseRanks envelopes d = f05BaseRanks envelopes (f05RightEndpoint H envelopes d hd) := by
  unfold f05BaseRanks
  apply List.map_congr_left
  intro row hrow
  apply findIdx_eq_on_members
  intro x hx
  have hf := f05Threshold_at_right H envelopes d hd hpos x
    (List.mem_flatten.mpr ⟨row, hrow, hx⟩)
  by_cases h : d ≤ x
  · simp [h, hf.mp h]
  · simp [h, mt hf.mpr h]

/-- Both strict F05 violations persist at a right endpoint. `loss` and
`cost` may already include right-to-left rank tightening and source
multiplicities, as long as all such operations depend only on the same
row lookup vector. -/
public theorem f05ReplaceByEndpoint (H : Nat) (envelopes : List (List Nat))
    (loss cost : List Nat → Nat) (d : Nat) (hd : d ≤ H) (hpos : 0 < d) :
    ∃ e ∈ f05Endpoints H envelopes, d ≤ e ∧ e ≤ H ∧
      (H - d < loss (f05BaseRanks envelopes d) → H - e < loss (f05BaseRanks envelopes e)) ∧
      (cost (f05BaseRanks envelopes d) < d → cost (f05BaseRanks envelopes e) < e) := by
  let e := f05RightEndpoint H envelopes d hd
  have ⟨he, hde, heH⟩ := f05RightEndpoint_spec H envelopes d hd
  have hr : f05BaseRanks envelopes d = f05BaseRanks envelopes e :=
    f05BaseRanks_at_right H envelopes d hd hpos
  refine ⟨e, he, hde, heH, ?_, ?_⟩
  · rw [hr]
    exact fun hin => (Nat.sub_le_sub_left hde H).trans_lt hin
  · rw [hr]
    exact fun hout => hout.trans_le hde

/-- Admissible linear blocks are maximized on the injection side. The
other counts are fixed, and all losses are nonnegative. -/
public theorem f05MaximalLinearInjection (H used M r k offset : Nat) (hM : 0 < M)
    (hfit : used + k * M ≤ H) :
    let q := (H - used) / M
    used + q * M ≤ H ∧ k ≤ q ∧
      offset + k * (M - r) ≤ offset + q * (M - r) := by
  intro q
  have hused : used ≤ H := by omega
  have hq : q * M ≤ H - used := Nat.div_mul_le_self _ _
  have hk : k ≤ q := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  exact ⟨by omega, hk, Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _⟩

@[expose] public def f05CeilDiv (B M : Nat) : Nat := B / M + if B % M = 0 then 0 else 1

@[expose] public def f05CoverageCost (B M r k : Nat) : Nat := (B - k * M) + k * r

private theorem coverCost_before (B M r k : Nat) (hr : r ≤ M) (hk : k * M ≤ B) :
    f05CoverageCost B M r k = B - k * (M - r) := by
  unfold f05CoverageCost
  rw [Nat.mul_sub_left_distrib]
  have h := Nat.mul_le_mul_left k hr
  omega

private theorem ceilDiv_covers (B M : Nat) (hM : 0 < M) : B ≤ f05CeilDiv B M * M := by
  unfold f05CeilDiv
  have h := Nat.div_add_mod' B M
  have hm := Nat.mod_lt B hM
  by_cases hr : B % M = 0
  · simp only [ite_eq_left hr, Nat.add_zero]
    omega
  · simp only [ite_eq_right hr, Nat.add_mul, Nat.one_mul]
    omega

private theorem ceilDiv_le_of_le_mul (B M k : Nat) (hM : 0 < M) (hk : B ≤ k * M) :
    f05CeilDiv B M ≤ k := by
  unfold f05CeilDiv
  by_cases hr : B % M = 0
  · simp only [ite_eq_left hr, Nat.add_zero]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hk)
  · simp only [ite_eq_right hr]
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul hM).mpr
    have hne : B ≠ k * M := by
      intro he
      apply hr
      simp [he]
    exact lt_of_le_of_ne hk hne

/-- The right-to-left normalized-rank update is conservative when the
normalized-rank comparison itself holds. Passing this arithmetic test does
not provide the geometric normalized-rank comparison. -/
public theorem f05TightenLowerRank (M Mnext lower lowerNext actual actualNext : Nat)
    (hMnext : 0 < Mnext) (hl : lower ≤ actual) (hn : lowerNext ≤ actualNext)
    (hnorm : actualNext * M ≤ actual * Mnext) :
    max lower (f05CeilDiv (lowerNext * M) Mnext) ≤ actual := by
  apply max_le hl
  exact ceilDiv_le_of_le_mul _ _ _ hMnext ((Nat.mul_le_mul_right M hn).trans hnorm)

/-- Once higher counts are fixed, some integer floor or ceil of the
remaining source dimension is at least as bad for a cover test as any
other linear multiplicity. This includes exact divisibility and `B=0`. -/
public theorem f05NearestLinearCover (B M r k : Nat) (hM : 0 < M) (hr : r ≤ M) :
    ∃ q, (q = B / M ∨ q = f05CeilDiv B M) ∧
      f05CoverageCost B M r q ≤ f05CoverageCost B M r k := by
  by_cases hk : k ≤ B / M
  · refine ⟨B / M, Or.inl rfl, ?_⟩
    have hf := Nat.div_mul_le_self B M
    have hkm := (Nat.mul_le_mul_right M hk).trans hf
    rw [coverCost_before B M r _ hr hf, coverCost_before B M r _ hr hkm]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right (M - r) hk) B
  · refine ⟨f05CeilDiv B M, Or.inr rfl, ?_⟩
    have hq : f05CeilDiv B M ≤ k := by
      unfold f05CeilDiv
      split <;> omega
    have hb := ceilDiv_covers B M hM
    have hbk := hb.trans (Nat.mul_le_mul_right M hq)
    unfold f05CoverageCost
    rw [Nat.sub_eq_zero_of_le hb, Nat.sub_eq_zero_of_le hbk]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right r hq) 0

/-- A cover minimal under deletion of one block cannot exceed the ambient
dimension by an entire largest permitted block. -/
public theorem f05MinimalCoverWidth (H D M block : Nat)
    (hblock : block ≤ M) (hremove : D - block < H) : D ≤ H + M - 1 := by
  omega

/-- Clamp two block multiplicities independently at their least covering
ceilings. If either was clamped, its own width already covers `H`; if
neither was clamped, the original cover is unchanged. The least number
of direct blocks then gives a lower bound on the original conditions. -/
public theorem f05ClampTwoBlockCover (H M n r R m l p : Nat) (hM : 0 < M) (hn : 0 < n)
    (hcover : H ≤ m * M + l * n + p) :
    let a := min m (f05CeilDiv H M)
    let b := min l (f05CeilDiv H n)
    a * r + b * R + (H - a * M - b * n) ≤ m * r + l * R + p := by
  dsimp only
  let a := min m (f05CeilDiv H M)
  let b := min l (f05CeilDiv H n)
  have hp : H - a * M - b * n ≤ p := by
    by_cases hm : m ≤ f05CeilDiv H M
    · by_cases hl : l ≤ f05CeilDiv H n
      · dsimp [a, b]
        rw [min_eq_left hm, min_eq_left hl]
        omega
      · have hb : H ≤ b * n := by dsimp [b]; rw [min_eq_right (by omega)]; exact ceilDiv_covers H n hn
        omega
    · have ha : H ≤ a * M := by dsimp [a]; rw [min_eq_right (by omega)]; exact ceilDiv_covers H M hM
      omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_left _ _))
    (Nat.mul_le_mul_right _ (min_le_left _ _))) hp

/-- For a stratum with full linear rank, linear and direct blocks affect
the cover and impose conditions at the same cost. -/
public theorem f05ClampFullLinearCover (H M n r m l p : Nat) (hM : 0 < M)
    (hcover : H ≤ m * M + l * n + p) :
    f05CoverageCost H M r (min m (f05CeilDiv H M)) ≤ m * r + l * n + p := by
  let a := min m (f05CeilDiv H M)
  have hp : H - a * M ≤ l * n + p := by
    by_cases hm : m ≤ f05CeilDiv H M
    · dsimp [a]; rw [min_eq_left hm]; omega
    · have ha : H ≤ a * M := by dsimp [a]; rw [min_eq_right (by omega)]; exact ceilDiv_covers H M hM
      omega
  have hmul : a * r ≤ m * r := Nat.mul_le_mul_right _ (min_le_left _ _)
  change (H - a * M) + a * r ≤ m * r + l * n + p
  omega

end PublicationFormalization.H1053
