module

public import PublicationFormalization.H1053.F05IteratedShadows
public import PublicationFormalization.H1053.F05Endpoints
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- The adjacent lower-shadow form of normalized matching. This is an
explicit premise, not a finite table or an assertion about the spectrum. -/
@[expose] public def F05NormalizedDivisorShadows (cap : F06Exponent n) : Prop :=
  ∀ a (S : Finset (F06LayerIndex cap (a+1))),
    S.card*Fintype.card (F06LayerIndex cap a) ≤
      (f05DivisorShadow cap a S).card*Fintype.card (F06LayerIndex cap (a+1))

/-- Match the lattice statement to genuine ranks of multiplication in the
fixed capped quotient. No positivity is required for this cross-multiplied
form, so it also handles zero-dimensional layers. -/
public theorem f05MultiplicationRank_normalizedAdjacent {K : Type*} [Field K]
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (d u : Nat)
    (z : MvPolynomial (Fin n) K) (hz : z.IsHomogeneous u)
    (matching : F05NormalizedDivisorShadows cap) :
    (f06LayerProductMatrix cap (d+1) (d+1+u) z).rank*Fintype.card (F06LayerIndex cap d) ≤
    (f06LayerProductMatrix cap d (d+u) z).rank*Fintype.card (F06LayerIndex cap (d+1)) := by
  classical
  let S := f05StandardMonomials cap o z (d+1)
  have h : (f05DivisorShadow cap d S).card ≤
      (f05StandardMonomials cap o z d).card := by
    apply Finset.card_le_card
    intro e he
    obtain ⟨t,ht,het⟩ := (f05MemDivisorShadow cap e S).mp he
    exact f05StandardMonomials_divisor cap o z e t het ht
  have hm := (matching d S).trans (Nat.mul_le_mul_right _ h)
  change (f05StandardMonomials cap o z (d+1)).card*Fintype.card (F06LayerIndex cap d) ≤
    (f05StandardMonomials cap o z d).card*Fintype.card (F06LayerIndex cap (d+1)) at hm
  simpa only [f05StandardMonomials_card_rank cap o _ u z hz] using hm

/-- Exact use of the normalized comparison in the manuscript's
right-to-left integer envelope update. -/
public theorem f05MultiplicationRank_tightenAdjacent {K : Type*} [Field K]
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (d u lower lowerNext : Nat)
    (z : MvPolynomial (Fin n) K) (hz : z.IsHomogeneous u)
    (matching : F05NormalizedDivisorShadows cap)
    (hn : 0 < Fintype.card (F06LayerIndex cap (d+1)))
    (hl : lower ≤ (f06LayerProductMatrix cap d (d+u) z).rank)
    (hnext : lowerNext ≤ (f06LayerProductMatrix cap (d+1) (d+1+u) z).rank) :
    max lower (f05CeilDiv (lowerNext*Fintype.card (F06LayerIndex cap d))
      (Fintype.card (F06LayerIndex cap (d+1)))) ≤ (f06LayerProductMatrix cap d (d+u) z).rank :=
  f05TightenLowerRank _ _ _ _ _ _ hn hl hnext
    (f05MultiplicationRank_normalizedAdjacent cap o d u z hz matching)

/-- The weighted descent estimate (182), with the exact equal-sum comparison
on the weights as its input. The proof uses summation by parts, so it also
handles zeros at either endpoint without dividing by the total weight. -/
public theorem f05WeightedChainDescent_of_cross {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (c : Nat) (H α : Nat → F)
    (hH : ∀ i ≤ c, 0 ≤ H i)
    (cross : ∀ i r, i ≤ r → r ≤ c → H i * H c ≤ H r * H (c-r+i)) :
    H c * (∑ i ∈ Finset.range (c+1), H i * α i) ≤
      (∑ i ∈ Finset.range (c+1), H i) *
        ((∑ r ∈ Finset.range c, H r * max (α r - α (r+1)) 0) + H c * α c) := by
  let S := ∑ i ∈ Finset.range (c+1), H i
  let P (r : Nat) := ∑ i ∈ Finset.range (r+1), H i
  have hP (r : Nat) (hr : r ≤ c) : 0 ≤ P r :=
    Finset.sum_nonneg fun i hi => hH i (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hr)
  have hprefix (r : Nat) (hr : r ≤ c) : H c * P r ≤ H r * S := by
    have htail : (∑ i ∈ Finset.range (r+1), H (c-r+i)) ≤ S := by
      dsimp only [S]
      conv_rhs => rw [show c+1 = (c-r)+(r+1) by omega, Finset.sum_range_add]
      apply le_add_of_nonneg_left
      exact Finset.sum_nonneg fun i hi => hH i (by have := Finset.mem_range.mp hi; omega)
    calc
      H c * P r = ∑ i ∈ Finset.range (r+1), H i * H c := by
        simp only [P, Finset.mul_sum, mul_comm]
      _ ≤ ∑ i ∈ Finset.range (r+1), H r * H (c-r+i) :=
        Finset.sum_le_sum fun i hi => cross i r (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hr
      _ = H r * (∑ i ∈ Finset.range (r+1), H (c-r+i)) := (Finset.mul_sum ..).symm
      _ ≤ H r * S := mul_le_mul_of_nonneg_left htail (hH r hr)
  have hab : (∑ i ∈ Finset.range (c+1), H i * α i) =
      S * α c + ∑ r ∈ Finset.range c, P r * (α r - α (r+1)) := by
    calc
      _ = S * α c - ∑ r ∈ Finset.range c, P r * (α (r+1) - α r) := by
        simpa only [S, P, smul_eq_mul, Nat.add_sub_cancel] using Finset.sum_range_by_parts' H α (c+1)
      _ = _ := by
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
  have hpart : (∑ r ∈ Finset.range c, H c * (P r * (α r - α (r+1)))) ≤
      ∑ r ∈ Finset.range c, S * (H r * max (α r - α (r+1)) 0) := by
    apply Finset.sum_le_sum
    intro r hr
    have hc : r ≤ c := Nat.le_of_lt (Finset.mem_range.mp hr)
    calc
      _ = (H c * P r) * (α r - α (r+1)) := by ring
      _ ≤ (H c * P r) * max (α r - α (r+1)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (hH c le_rfl) (hP r hc))
      _ ≤ (H r * S) * max (α r - α (r+1)) 0 :=
        mul_le_mul_of_nonneg_right (hprefix r hc) (le_max_right _ _)
      _ = _ := by ring
  rw [hab, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have heq : H c * (S * α c) = S * (H c * α c) := by ring
  rw [heq, add_comm (S * (H c * α c))]
  exact add_le_add_left hpart _

/-- The equal-sum comparison for a nonnegative log-concave weight sequence
with no internal zeros. Comparison of adjacent ratios is only used between
two positive endpoints. In particular, leading zeros do not pose a problem. -/
public theorem f05LogConcave_chainCross {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (c : Nat) (H : Nat → F)
    (hH : ∀ i ≤ c, 0 ≤ H i)
    (logConcave : ∀ j, 0 < j → j < c → H (j-1) * H (j+1) ≤ H j * H j)
    (noInternalZeros : ∀ i j k, i ≤ j → j ≤ k → k ≤ c → 0 < H i → 0 < H k → 0 < H j)
    (i r : Nat) (hir : i ≤ r) (hrc : r ≤ c) : H i * H c ≤ H r * H (c-r+i) := by
  suffices ∀ a b r, a ≤ r → r ≤ b → b ≤ c → H a * H b ≤ H r * H (b-r+a) by
    exact this i c r hir hrc le_rfl
  intro a b r har hrb hb
  generalize hd : r-a = d
  induction d using Nat.strong_induction_on generalizing a b r with
  | ind d ih =>
    by_cases hra : a = r
    · subst r
      rw [Nat.sub_add_cancel hrb]
    by_cases hrb' : r = b
    · subst b
      simp [mul_comm]
    have hindex : b-r+a ≤ c := by omega
    by_cases ha : 0 < H a
    swap
    · rw [le_antisymm (le_of_not_gt ha) (hH a (by omega)), zero_mul]
      exact mul_nonneg (hH r (by omega)) (hH _ hindex)
    by_cases hB : 0 < H b
    swap
    · rw [le_antisymm (le_of_not_gt hB) (hH b hb), mul_zero]
      exact mul_nonneg (hH r (by omega)) (hH _ hindex)
    have pos (j : Nat) (h₁ : a ≤ j) (h₂ : j ≤ b) : 0 < H j :=
      noInternalZeros a j b h₁ h₂ hb ha hB
    have ratios (m : Nat) (ham : a ≤ m) (hmb : m < b) :
        H (m+1) / H m ≤ H (a+1) / H a := by
      induction m, ham using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        have hx : H (m+1+1) / H (m+1) ≤ H (m+1) / H m := by
          apply (div_le_div_iff₀ (pos (m+1) (by omega) (by omega)) (pos m hm (by omega))).2
          have hlog := logConcave (m+1) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at hlog
          simpa only [mul_comm (H (m+1+1)) (H m)] using hlog
        exact hx.trans (ih (by omega))
    have hstep := (div_le_div_iff₀ (pos (b-1) (by omega) (by omega)) ha).1
      (ratios (b-1) (by omega) (by omega))
    rw [Nat.sub_add_cancel (show 1 ≤ b by omega), mul_comm (H b) (H a)] at hstep
    have hmove := ih (r-(a+1)) (by omega) (a+1) (b-1) r (by omega) (by omega) (by omega) rfl
    rw [show b-1-r+(a+1) = b-r+a by omega] at hmove
    exact hstep.trans hmove

/-- Equation (182) for nonnegative log-concave weights with no internal
zeros. Stated without division so the terminal zero-weight case is included. -/
public theorem f05WeightedChainDescent {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (c : Nat) (H α : Nat → F)
    (hH : ∀ i ≤ c, 0 ≤ H i)
    (logConcave : ∀ j, 0 < j → j < c → H (j-1) * H (j+1) ≤ H j * H j)
    (noInternalZeros : ∀ i j k, i ≤ j → j ≤ k → k ≤ c → 0 < H i → 0 < H k → 0 < H j) :
    H c * (∑ i ∈ Finset.range (c+1), H i * α i) ≤
      (∑ i ∈ Finset.range (c+1), H i) *
        ((∑ r ∈ Finset.range c, H r * max (α r - α (r+1)) 0) + H c * α c) :=
  f05WeightedChainDescent_of_cross c H α hH (f05LogConcave_chainCross c H hH logConcave noInternalZeros)

/-- The integer comparison used in (184) once the two degree-wise dimension
identities and the coordinate-kernel estimate from (183) are available. -/
public theorem f05ShortenedRank_of_torsion (h hShort last rank rankShort torsion : Nat)
    (hSpace : hShort + last = h) (hRank : rankShort + torsion = rank)
    (hTorsion : last * rank ≤ torsion * h) : rankShort * h ≤ rank * hShort := by
  have e₁ := congrArg (fun t : Nat => rank * t) hSpace
  have e₂ := congrArg (fun t : Nat => t * h) hRank
  rw [Nat.mul_comm last rank] at hTorsion
  simp only [Nat.mul_add, Nat.add_mul] at e₁ e₂
  omega

/-- The counting part of (183). `L i` is the set of surviving monomials
in the i-th x-slice of degree d; `next i` comprises the monomials whose
x-multiple is standard. The set difference counts precisely the losses in
that slice. The top slice is entirely lost. `matching` is the adjacent
normalized-matching bound expressed without dividing by a layer size. -/
public theorem f05CoordinateTorsion_of_sliceMatching {E : Type*} [DecidableEq E]
    (c : Nat) (H : Nat → Nat) (L next : Nat → Finset E)
    (card_le : ∀ i ≤ c, (L i).card ≤ H i)
    (logConcave : ∀ i, 0 < i → i < c → H (i-1) * H (i+1) ≤ H i * H i)
    (noInternalZeros : ∀ i j k, i ≤ j → j ≤ k → k ≤ c → 0 < H i → 0 < H k → 0 < H j)
    (matching : ∀ i < c, (L i ∩ next i).card * H (i+1) ≤ H i * (L (i+1)).card) :
    H c * (∑ i ∈ Finset.range (c+1), (L i).card) ≤
      (∑ i ∈ Finset.range (c+1), H i) *
        ((∑ i ∈ Finset.range c, (L i \ next i).card) + (L c).card) := by
  by_cases hc : H c = 0
  · simp [hc]
  have hpos : 0 < H c := Nat.pos_of_ne_zero hc
  let W (i : Nat) : ℚ := H i
  let α (i : Nat) : ℚ := ((L i).card : ℚ) / W i
  have hW (i : Nat) : 0 ≤ W i := by
    dsimp only [W]
    exact_mod_cast Nat.zero_le (H i)
  have hlog (i : Nat) (hi : 0 < i) (hic : i < c) :
      W (i-1) * W (i+1) ≤ W i * W i := by
    dsimp only [W]
    exact_mod_cast logConcave i hi hic
  have hsupp (i j k : Nat) (hij : i ≤ j) (hjk : j ≤ k) (hkc : k ≤ c)
      (hi : 0 < W i) (hk : 0 < W k) : 0 < W j := by
    dsimp only [W] at hi hk ⊢
    exact_mod_cast noInternalZeros i j k hij hjk hkc (by exact_mod_cast hi) (by exact_mod_cast hk)
  have mass (i : Nat) (hi : i ≤ c) : W i * α i = ((L i).card : ℚ) := by
    by_cases h0 : H i = 0
    · have hz : (L i).card = 0 := Nat.eq_zero_of_le_zero (h0 ▸ card_le i hi)
      simp [W, α, h0, hz]
    · have hW0 : W i ≠ 0 := by
        dsimp only [W]
        exact_mod_cast h0
      change W i * (((L i).card : ℚ) / W i) = _
      rw [mul_comm (W i), div_mul_cancel₀ _ hW0]
  have hlocal (i : Nat) (hi : i < c) :
      W i * max (α i - α (i+1)) 0 ≤ ((L i \ next i).card : ℚ) := by
    by_cases h0 : H i = 0
    · simp [W, h0]
    · have hnext : 0 < W (i+1) := by
        dsimp only [W]
        exact_mod_cast noInternalZeros i (i+1) c (by omega) (by omega) le_rfl (Nat.pos_of_ne_zero h0) hpos
      have hlive : ((L i ∩ next i).card : ℚ) ≤ W i * α (i+1) := by
        change _ ≤ W i * (((L (i+1)).card : ℚ) / W (i+1))
        rw [← mul_div_assoc]
        apply (le_div_iff₀ hnext).2
        dsimp only [W]
        exact_mod_cast matching i hi
      have hc' := Finset.card_sdiff_add_card_inter (L i) (next i)
      have hcq : ((L i \ next i).card : ℚ) + ((L i ∩ next i).card : ℚ) = ((L i).card : ℚ) := by
        exact_mod_cast hc'
      have hdrop : W i * (α i - α (i+1)) ≤ ((L i \ next i).card : ℚ) := by
        rw [mul_sub, mass i (Nat.le_of_lt hi), ← hcq, add_sub_assoc]
        exact add_le_of_nonpos_right (sub_nonpos.mpr hlive)
      by_cases hs : 0 ≤ α i - α (i+1)
      · rwa [max_eq_left hs]
      · simp [max_eq_right (le_of_not_ge hs)]
  have hweights := f05WeightedChainDescent c W α (fun i _ => hW i) hlog hsupp
  have hmass : (∑ i ∈ Finset.range (c+1), W i * α i) = ∑ i ∈ Finset.range (c+1), ((L i).card : ℚ) :=
    Finset.sum_congr rfl fun i hi => mass i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [hmass, mass c le_rfl] at hweights
  have hloss := Finset.sum_le_sum (fun i hi => hlocal i (Finset.mem_range.mp hi))
  have hh : (∑ i ∈ Finset.range (c+1), W i) *
      ((∑ i ∈ Finset.range c, W i * max (α i - α (i+1)) 0) + ((L c).card : ℚ)) ≤
      (∑ i ∈ Finset.range (c+1), W i) *
      ((∑ i ∈ Finset.range c, ((L i \ next i).card : ℚ)) + ((L c).card : ℚ)) :=
    mul_le_mul_of_nonneg_left (add_le_add_left hloss _) (Finset.sum_nonneg (fun i _ => hW i))
  have result := hweights.trans hh
  dsimp only [W] at result
  exact_mod_cast result

/-- A normalized-matching step for actual standard monomials of the
annihilator quotient. The two lifts insert the same power of the shortened
coordinate, so they must preserve divisibility between adjacent base degrees.
This lemma does not assume that every monomial in the high layer survives. -/
public theorem f05StandardSliceMatching_of_lifts {K : Type*} [Field K]
    (baseCap cap : F06Exponent n) (o : MonomialOrder (Fin n))
    (w : MvPolynomial (Fin n) K) (d high low : Nat)
    (liftHigh : F06LayerIndex baseCap (d+1) → F06LayerIndex cap high)
    (liftLow : F06LayerIndex baseCap d → F06LayerIndex cap low)
    (divides : ∀ e t, e.val ≤ t.val → (liftLow e).val ≤ (liftHigh t).val)
    (matching : F05NormalizedDivisorShadows baseCap)
    (surviving : Finset (F06LayerIndex baseCap (d+1)))
    (surviving_standard : ∀ t ∈ surviving, liftHigh t ∈ f05StandardMonomials cap o w high) :
    surviving.card * Fintype.card (F06LayerIndex baseCap d) ≤
      ((Finset.univ.filter fun e => liftLow e ∈ f05StandardMonomials cap o w low).card) *
        Fintype.card (F06LayerIndex baseCap (d+1)) := by
  classical
  apply (matching d surviving).trans
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro e he
  obtain ⟨t, ht, hdiv⟩ := (f05MemDivisorShadow baseCap e surviving).mp he
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ e,
    f05StandardMonomials_divisor cap o w (liftLow e) (liftHigh t) (divides e t hdiv)
      (surviving_standard t ht)⟩

/-- Insert a fixed coordinate power into a base layer. In the x-slice
application `baseCap j = 0`; the bound is written as a sum of exponent caps. -/
@[expose] public noncomputable def f05CoordinateSliceLift (baseCap : F06Exponent n)
    (j : Fin n) (c i d : Nat) (hi : i ≤ c) (e : F06LayerIndex baseCap d) :
    F06LayerIndex (baseCap + Finsupp.single j c) (d+i) := by
  refine ⟨e.val + Finsupp.single j i, (f06MemSupport _ _ _).mpr ⟨?_,?_⟩⟩
  · apply add_le_add
    · exact ((f06MemSupport _ _ _).mp e.property).1
    · intro k
      by_cases hk : k = j
      · subst k
        simpa only [Finsupp.single_eq_same] using hi
      · simp [hk]
  · rw [f06Weight_add, f06Weight_single, ((f06MemSupport _ _ _).mp e.property).2]

public theorem f05CoordinateSliceLift_injective (baseCap : F06Exponent n)
    (j : Fin n) (c i d : Nat) (hi : i ≤ c) :
    Function.Injective (f05CoordinateSliceLift baseCap j c i d hi) := by
  intro e f hef
  apply Subtype.ext
  have h := congrArg Subtype.val hef
  change e.val + Finsupp.single j i = f.val + Finsupp.single j i at h
  exact add_right_cancel h

public theorem f05CoordinateSliceLift_at (baseCap : F06Exponent n)
    (j : Fin n) (c i d : Nat) (hi : i ≤ c) (empty : baseCap j = 0)
    (e : F06LayerIndex baseCap d) : (f05CoordinateSliceLift baseCap j c i d hi e).val j = i := by
  have he := ((f06MemSupport _ _ _).mp e.property).1 j
  have hj : e.val j = 0 := Nat.eq_zero_of_le_zero (empty ▸ he)
  change (e.val + Finsupp.single j i) j = i
  simp [hj]

/-- Inserting x to a specified power is a bijection onto the exponent slice.
The proof recovers the unique base monomial by subtracting that power. -/
public theorem f05CoordinateSliceLift_range (baseCap : F06Exponent n)
    (j : Fin n) (c i d : Nat) (hi : i ≤ c) (hbase : baseCap j = 0)
    (b : F06LayerIndex (baseCap + Finsupp.single j c) (d+i)) :
    (∃ e, f05CoordinateSliceLift baseCap j c i d hi e = b) ↔ b.val j = i := by
  constructor
  · rintro ⟨e,rfl⟩
    exact f05CoordinateSliceLift_at baseCap j c i d hi hbase e
  · intro hbj
    let s : F06Exponent n := Finsupp.single j i
    let e : F06Exponent n := b.val - s
    have hs : s ≤ b.val := Finsupp.single_le_iff.mpr (le_of_eq hbj.symm)
    have hsum : e+s = b.val := tsub_add_cancel_of_le hs
    have hcap := ((f06MemSupport _ _ _).mp b.property).1
    have he : e ≤ baseCap := by
      intro k
      by_cases hkj : k = j
      · subst k
        simp [e,s,Finsupp.tsub_apply,hbj,hbase]
      · have h := hcap k
        simpa [e,s,Finsupp.tsub_apply,Finsupp.add_apply,hkj] using h
    have hdeg := ((f06MemSupport _ _ _).mp b.property).2
    have hweight : f06Weight e = d := by
      rw [← hsum, f06Weight_add, show f06Weight s = i from f06Weight_single _ _] at hdeg
      omega
    exact ⟨⟨e,(f06MemSupport _ _ _).mpr ⟨he,hweight⟩⟩,Subtype.ext hsum⟩

/-- Count any filtered exponent slice by its preimage in the base box;
works for both the entire degree layer and the standard monomials. -/
public theorem f05CoordinateSlice_card_of_preimage (baseCap : F06Exponent n)
    (j : Fin n) (c i d : Nat) (hi : i ≤ c) (hbase : baseCap j = 0)
    (A : Finset (F06LayerIndex (baseCap + Finsupp.single j c) (d+i))) :
    (A.filter (fun b => b.val j = i)).card =
      ((Finset.univ : Finset (F06LayerIndex baseCap d)).filter
        (fun e => f05CoordinateSliceLift baseCap j c i d hi e ∈ A)).card := by
  classical
  let f := f05CoordinateSliceLift baseCap j c i d hi
  let E : _ ↪ _ := ⟨f, f05CoordinateSliceLift_injective baseCap j c i d hi⟩
  let S := (Finset.univ : Finset (F06LayerIndex baseCap d)).filter (fun e => f e ∈ A)
  have hmap : S.map E = A.filter (fun b => b.val j = i) := by
    ext b
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(Finset.mem_filter.mp ha).2,f05CoordinateSliceLift_at baseCap j c i d hi hbase a⟩
    · rintro ⟨hb,hCoord⟩
      obtain ⟨a,rfl⟩ := (f05CoordinateSliceLift_range baseCap j c i d hi hbase b).mpr hCoord
      exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ a,hb⟩,rfl⟩
  change (A.filter (fun b => b.val j = i)).card = S.card
  rw [← hmap, Finset.card_map]

public theorem f05CoordinateSlice_width (baseCap : F06Exponent n)
    (j : Fin n) (c i d : Nat) (hi : i ≤ c) (hbase : baseCap j = 0) :
    ((Finset.univ : Finset (F06LayerIndex (baseCap + Finsupp.single j c) (d+i))).filter
      (fun b => b.val j = i)).card = Fintype.card (F06LayerIndex baseCap d) := by
  rw [f05CoordinateSlice_card_of_preimage baseCap j c i d hi hbase]
  simp

/-- Indices beyond the degree contribute zero, not the size of the
degree-zero base layer. -/
public theorem f05CoordinateSlice_width_zero (cap : F06Exponent n)
    (j : Fin n) (d i : Nat) (h : d < i) :
    ((Finset.univ : Finset (F06LayerIndex cap d)).filter (fun b => b.val j = i)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  have hb' := (Finset.mem_filter.mp hb).2
  have hl := Finsupp.le_degree j b.val
  have hd := ((f06MemSupport _ _ _).mp b.property).2
  rw [Finsupp.degree_eq_sum] at hl
  change b.val j ≤ f06Weight b.val at hl
  omega

/-- Width in the literal degree-d layer, without assuming that the
specified coordinate power fits that degree. -/
public theorem f05CoordinateSlice_width_sub (baseCap : F06Exponent n)
    (j : Fin n) (c i d : Nat) (hi : i ≤ c) (hbase : baseCap j = 0) :
    ((Finset.univ : Finset (F06LayerIndex (baseCap + Finsupp.single j c) d)).filter
      (fun b => b.val j = i)).card =
        if i ≤ d then Fintype.card (F06LayerIndex baseCap (d-i)) else 0 := by
  by_cases hid : i ≤ d
  · rw [ite_eq_left hid]
    obtain ⟨a, ha⟩ : ∃ a, d = a+i := ⟨d-i,Nat.sub_add_cancel hid |>.symm⟩
    subst d
    rw [Nat.add_sub_cancel]
    exact f05CoordinateSlice_width baseCap j c i a hi hbase
  · rw [ite_eq_right hid]
    exact f05CoordinateSlice_width_zero _ j d i (Nat.lt_of_not_ge hid)

private theorem f05Layer_card_positive_iff (cap : F06Exponent n) (d : Nat) :
    0 < Fintype.card (F06LayerIndex cap d) ↔ d ≤ f06Weight cap := by
  rw [Fintype.card_pos_iff]
  constructor
  · rintro ⟨b⟩
    obtain ⟨hb, hd⟩ := (f06MemSupport _ _ _).mp b.property
    rw [← hd]
    exact Finset.sum_le_sum (fun j _ => hb j)
  · intro hd
    have hh : d ≤ cap.degree := by rw [Finsupp.degree_eq_sum]; exact hd
    obtain ⟨e,he,hedeg⟩ := Finsupp.exists_le_degree_eq cap d hh
    have hw : f06Weight e = d := by
      rw [Finsupp.degree_eq_sum] at hedeg
      exact hedeg
    exact ⟨⟨e,(f06MemSupport _ _ _).mpr ⟨he,hw⟩⟩⟩

public theorem f05CoordinateSlice_width_pos_iff (baseCap : F06Exponent n)
    (j : Fin n) (c i d : Nat) (hi : i ≤ c) (hbase : baseCap j = 0) :
    0 < ((Finset.univ : Finset (F06LayerIndex (baseCap + Finsupp.single j c) d)).filter
      (fun b => b.val j = i)).card ↔ i ≤ d ∧ d-i ≤ f06Weight baseCap := by
  rw [f05CoordinateSlice_width_sub baseCap j c i d hi hbase]
  by_cases hid : i ≤ d
  · rw [ite_eq_left hid, f05Layer_card_positive_iff]
    exact ⟨fun h => ⟨hid,h⟩, And.right⟩
  · simp [hid]

/-- The actual widths have no internal zeros for any coordinate caps.
This clears the support hypothesis in the normalized-rank assembly. -/
public theorem f05CoordinateSlice_width_noInternalZeros (baseCap : F06Exponent n)
    (j : Fin n) (c d : Nat) (hbase : baseCap j = 0) :
    let H := fun i => ((Finset.univ : Finset (F06LayerIndex (baseCap + Finsupp.single j c) d)).filter
      (fun b => b.val j = i)).card
    ∀ i k l, i ≤ k → k ≤ l → l ≤ c → 0 < H i → 0 < H l → 0 < H k := by
  intro H i k l hik hkl hlc hi hl
  have hkc := hkl.trans hlc
  have hic := hik.trans hkc
  have li := (f05CoordinateSlice_width_pos_iff baseCap j c i d hic hbase).mp hi
  have ri := (f05CoordinateSlice_width_pos_iff baseCap j c l d hlc hbase).mp hl
  apply (f05CoordinateSlice_width_pos_iff baseCap j c k d hkc hbase).mpr
  omega

/-- Log-concavity of the base Hilbert sequence carries to the actual
slice widths by reversing a finite interval and padding it by zeros.
The base log-concavity itself is deliberately a separate hypothesis. -/
public theorem f05CoordinateSlice_width_logConcave (baseCap : F06Exponent n)
    (j : Fin n) (c d : Nat) (hbase : baseCap j = 0)
    (hLC : ∀ t, 0 < t →
      Fintype.card (F06LayerIndex baseCap (t-1)) * Fintype.card (F06LayerIndex baseCap (t+1)) ≤
        Fintype.card (F06LayerIndex baseCap t) * Fintype.card (F06LayerIndex baseCap t)) :
    let H := fun i => ((Finset.univ : Finset (F06LayerIndex (baseCap + Finsupp.single j c) d)).filter
      (fun b => b.val j = i)).card
    ∀ i, 0 < i → i < c → H (i-1) * H (i+1) ≤ H i * H i := by
  intro H i hi hic
  have form (k : Nat) (hk : k ≤ c) : H k =
      if k ≤ d then Fintype.card (F06LayerIndex baseCap (d-k)) else 0 :=
    f05CoordinateSlice_width_sub baseCap j c k d hk hbase
  rw [form (i-1) (by omega),form (i+1) (by omega),form i (by omega)]
  by_cases hd : i+1 ≤ d
  · rw [ite_eq_left (show i-1 ≤ d by omega),ite_eq_left hd,ite_eq_left (show i ≤ d by omega)]
    rw [show d-(i-1) = (d-i)+1 by omega, show d-(i+1) = (d-i)-1 by omega, Nat.mul_comm]
    exact hLC (d-i) (by omega)
  · rw [ite_eq_right hd, Nat.mul_zero]
    exact Nat.zero_le _

/-- The concrete adjacent x-slice step: both adjacent degrees get the
same power of x and the divisor shadow lands in the actual standard slice. -/
public theorem f05StandardSliceMatching_coordinatePower {K : Type*} [Field K]
    (baseCap : F06Exponent n) (o : MonomialOrder (Fin n)) (w : MvPolynomial (Fin n) K)
    (j : Fin n) (c i d : Nat) (hi : i ≤ c) (matching : F05NormalizedDivisorShadows baseCap)
    (surviving : Finset (F06LayerIndex baseCap (d+1)))
    (hSurv : ∀ t ∈ surviving,
      f05CoordinateSliceLift baseCap j c i (d+1) hi t ∈
        f05StandardMonomials (baseCap + Finsupp.single j c) o w (d+1+i)) :
    surviving.card * Fintype.card (F06LayerIndex baseCap d) ≤
      ((Finset.univ.filter fun e => f05CoordinateSliceLift baseCap j c i d hi e ∈
        f05StandardMonomials (baseCap + Finsupp.single j c) o w (d+i)).card) *
        Fintype.card (F06LayerIndex baseCap (d+1)) :=
  f05StandardSliceMatching_of_lifts baseCap _ o w d (d+1+i) (d+i)
    (f05CoordinateSliceLift baseCap j c i (d+1) hi) (f05CoordinateSliceLift baseCap j c i d hi)
    (fun _ _ h => add_le_add_left h _) matching surviving hSurv

#print axioms f05WeightedChainDescent
#print axioms f05ShortenedRank_of_torsion
#print axioms f05CoordinateTorsion_of_sliceMatching
#print axioms f05StandardSliceMatching_of_lifts
#print axioms f05StandardSliceMatching_coordinatePower
#print axioms f05CoordinateSlice_width
#print axioms f05CoordinateSlice_width_zero
#print axioms f05CoordinateSlice_width_noInternalZeros
#print axioms f05CoordinateSlice_width_logConcave

/-- Assemble the actual normalized rank inequality for lowering one cap
by one. The only remaining premises are stated on the literal slice
widths and their normalized matching; there is no assumed rank identity
or unidentified dimension or kernel size. -/
public theorem f05CoordinateRank_normalized_of_sliceData {K : Type*} [Field K]
    (baseCap : F06Exponent n) (j : Fin n) (hbase : baseCap j = 0)
    (w : MvPolynomial (Fin n) K) (c d u : Nat) (hw : w.IsHomogeneous u)
    (sliceData :
      let short := baseCap + Finsupp.single j c
      let original := baseCap + Finsupp.single j (c+1)
      let o := f05CoordinateMonomialOrder j
      let H := fun i => ((Finset.univ : Finset (F06LayerIndex original d)).filter
        fun a => a.val j = i).card
      let L := fun i => (f05StandardMonomials original o w d).filter (fun a => a.val j = i)
      let kept := (f05StandardMonomials short o w d).map (f05IncludeShortenedLayer baseCap j c d)
      (∀ i, 0 < i → i < c+1 → H (i-1) * H (i+1) ≤ H i * H i) ∧
      (∀ i k l, i ≤ k → k ≤ l → l ≤ c+1 → 0 < H i → 0 < H l → 0 < H k) ∧
      (∀ i < c+1, (L i ∩ kept).card * H (i+1) ≤ H i * (L (i+1)).card)) :
    let short := baseCap + Finsupp.single j c
    let original := baseCap + Finsupp.single j (c+1)
    (f06LayerProductMatrix short d (d+u) w).rank * Fintype.card (F06LayerIndex original d) ≤
      (f06LayerProductMatrix original d (d+u) w).rank * Fintype.card (F06LayerIndex short d) := by
  classical
  let short := baseCap + Finsupp.single j c
  let original := baseCap + Finsupp.single j (c+1)
  let o := f05CoordinateMonomialOrder j
  let H (i : Nat) := ((Finset.univ : Finset (F06LayerIndex original d)).filter
    fun a => a.val j = i).card
  let L (i : Nat) := (f05StandardMonomials original o w d).filter (fun a => a.val j = i)
  let kept := (f05StandardMonomials short o w d).map (f05IncludeShortenedLayer baseCap j c d)
  let loss := (∑ i ∈ Finset.range (c+1), (L i \ kept).card) + (L (c+1)).card
  let R := (f06LayerProductMatrix original d (d+u) w).rank
  let Rshort := (f06LayerProductMatrix short d (d+u) w).rank
  have hbound (i : Nat) : (L i).card ≤ H i := by
    apply Finset.card_le_card
    intro a ha
    have heq := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,heq⟩
  obtain ⟨hlog,hsupp,hmatch⟩ := sliceData
  have htor := f05CoordinateTorsion_of_sliceMatching (c+1) H L (fun _ => kept)
    (fun i _ => hbound i) hlog hsupp hmatch
  have hSlices := f05CoordinateRank_lossSlices baseCap j hbase w c d u hw
  change (∑ i ∈ Finset.range (c+2), H i) = Fintype.card (F06LayerIndex original d) ∧
    (∑ i ∈ Finset.range (c+2), (L i).card) = R ∧ Rshort + loss = R at hSlices
  obtain ⟨hamb, hrank, hLoss⟩ := hSlices
  change H (c+1) * (∑ i ∈ Finset.range (c+2), (L i).card) ≤
    (∑ i ∈ Finset.range (c+2), H i) * loss at htor
  rw [hrank,hamb,mul_comm _ loss] at htor
  have hspace := f05CoordinateAmbient_add_topSlice_card baseCap j c d hbase
  exact f05ShortenedRank_of_torsion _ _ (H (c+1)) R Rshort loss hspace hLoss htor

#print axioms f05CoordinateRank_normalized_of_sliceData

/-- In the actual coordinate slices, the support is automatic. Only
log-concavity and normalized matching remain as explicit premises. -/
public theorem f05CoordinateRank_normalized_of_sliceLogConcaveMatching {K : Type*} [Field K]
    (baseCap : F06Exponent n) (j : Fin n) (hbase : baseCap j = 0)
    (w : MvPolynomial (Fin n) K) (c d u : Nat) (hw : w.IsHomogeneous u)
    (sliceData :
      let short := baseCap + Finsupp.single j c
      let original := baseCap + Finsupp.single j (c+1)
      let o := f05CoordinateMonomialOrder j
      let H := fun i => ((Finset.univ : Finset (F06LayerIndex original d)).filter
        fun a => a.val j = i).card
      let L := fun i => (f05StandardMonomials original o w d).filter (fun a => a.val j = i)
      let kept := (f05StandardMonomials short o w d).map (f05IncludeShortenedLayer baseCap j c d)
      (∀ i, 0 < i → i < c+1 → H (i-1) * H (i+1) ≤ H i * H i) ∧
      (∀ i < c+1, (L i ∩ kept).card * H (i+1) ≤ H i * (L (i+1)).card)) :
    let short := baseCap + Finsupp.single j c
    let original := baseCap + Finsupp.single j (c+1)
    (f06LayerProductMatrix short d (d+u) w).rank * Fintype.card (F06LayerIndex original d) ≤
      (f06LayerProductMatrix original d (d+u) w).rank * Fintype.card (F06LayerIndex short d) :=
  f05CoordinateRank_normalized_of_sliceData baseCap j hbase w c d u hw
    ⟨sliceData.1,f05CoordinateSlice_width_noInternalZeros baseCap j (c+1) d hbase,sliceData.2⟩

#print axioms f05CoordinateRank_normalized_of_sliceLogConcaveMatching

end PublicationFormalization.H1053
