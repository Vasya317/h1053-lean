module

public import PublicationFormalization.H1053.F05B5DeficientMargins
public import PublicationFormalization.H1053.F05B5ResidualCoverPlan
public import PublicationFormalization.H1053.F05B5FinitePositiveKernel
public import PublicationFormalization.H1053.F05SquareQuadraticStratum

namespace PublicationFormalization.H1053

private theorem cubicCount (q c : Nat) :
    f05B5Hilbert q c 3 = (q + c).choose 3 + c * (q + c - 1) := by
  rw [f05B5Hilbert_eq _ _ _ (by decide)]
  have hc : ∀ x ∈ List.replicate q 1 ++ List.replicate c 2, x ≤ 2 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp [(List.mem_replicate.mp hx).2]
    · simp [(List.mem_replicate.mp hx).2]
  rw [(f05PowerCount_through_cubic _ hc).2.2.2]
  simp [f05PositiveCaps, List.countP_replicate, List.count_append, List.count_replicate]

private def touchesCubic {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (w : F06LayerIndex cap 3 → K) : Prop :=
  ∃ v : f05CubicQuadraticKernel cap w,
    ∃ e : F06LayerIndex cap 2, v.val e ≠ 0 ∧ ∃ i ∈ e.val.support, cap i = 2

private theorem squareSupport_of_not_touched {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (hc : ∀ i, cap i = 1 ∨ cap i = 2)
    (w : F06LayerIndex cap 3 → K) (hn : ¬ touchesCubic cap w) :
    ∀ v : f05CubicQuadraticKernel cap w, ∀ e, ¬ e.val ≤ f05SquareCap cap → v.val e = 0 := by
  intro v
  exact f05SquareSupport_of_noCubic cap hc v.val (fun h => hn ⟨v,h⟩)

/-- The two certified margin statements imply avoidance of every cubic
dual vector on one coefficient specialization. -/
public theorem f05B5Cubic_cover_of_bounds {K : Type*} [Field K] [Infinite K]
    (squares cubes m l p : Nat) (h6 : 6 ≤ squares + cubes)
    (hN : 11 ≤ 2 * cubes + squares)
    (hpos : F05B5PositiveMarginBounds (squares + cubes) cubes m l p)
    (hcheck : F05B5ConcreteMarginBounds (squares + cubes) cubes m l p) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let a := f05QuadraticMixedDegrees m l p
    let L := F05SocleCoefficientIndex cap 3 a
    f05B5Hilbert squares cubes 3 ≤ m * f05B5Hilbert squares cubes 2 + l * cs.length + p →
    ∃ z : L → K, ∀ w : F06LayerIndex cap 3 → K, w ≠ 0 →
      (f05MixedSocleConstraints cap a 3 w).mulVec z ≠ 0 := by
  classical
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let n := cs.length
  let cap := exponentOfList n cs
  let a := f05QuadraticMixedDegrees m l p
  let L := F05SocleCoefficientIndex cap 3 a
  let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  let H := f05B5Hilbert squares cubes 3
  let M := f05B5Hilbert squares cubes 2
  change H ≤ m * M + l * n + p → _
  intro hwid
  have hlen : n = squares + cubes := by simp [n, cs, Nat.add_comm]
  have hsq : n - cubes = squares := by omega
  have hlist : List.ofFn (fun i => cap i) = cs := listOfExponent rfl
  have hc (i : Fin n) : 1 ≤ cap i ∧ cap i ≤ 2 := f06MixedCaps_bounds cubes squares i
  have hmixed (i : Fin n) : cap i = 1 ∨ cap i = 2 := by have h := hc i; omega
  have hfirst := f05MixedCaps_cubicFirst cubes squares
  have hc1 : cs.count 1 = squares := by simp [cs, List.count_append, List.count_replicate]
  have hc2 : cs.count 2 = cubes := by simp [cs, List.count_append, List.count_replicate]
  have cardLayer (t : Nat) (ht : t ≤ 4) :
      Fintype.card (F06LayerIndex cap t) = f05B5Hilbert squares cubes t := by
    rw [f05LayerCard_ofFn, hlist, f05B5Hilbert_eq _ _ _ ht]
    exact f05PowerCount_perm List.perm_append_comm _
  let s (w : F06LayerIndex cap 3 → K) :=
    Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin)
  let k (w : F06LayerIndex cap 3 → K) := Module.finrank K (f05CubicQuadraticKernel cap w)
  let square (w : F06LayerIndex cap 3 → K) := s w = 0 ∧ 0 < k w ∧ ¬ touchesCubic cap w
  let cube (w : F06LayerIndex cap 3 → K) := s w = 0 ∧ touchesCubic cap w
  have rank_add (w : F06LayerIndex cap 3 → K) :
      (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank + k w = M :=
    (f05CubicQuadraticKernel_rank_add cap w).trans (cardLayer 2 (by decide))
  have rank_lower (w : F06LayerIndex cap 3 → K) (hw : w ≠ 0) :
      k w ≤ M - ((n - 3).choose 2 + cubes) := by
    have h := f05B5CubicQuadraticRank_lower cap (by omega) hc w hw
    rw [hlist, hc2] at h
    have hR := rank_add w
    omega
  have rank_constraints (w : F06LayerIndex cap 3 → K) (hw : w ≠ 0) (hs : s w = 0) :
      (f05MixedSocleConstraints cap a 3 w).rank = m * (M - k w) + l * n + p := by
    have h := rank_add w
    rw [f05QuadraticMixedConstraints_rank cap 3 m l p w hw,
      f05DegreeOne_rank_eq_linearKernel cap 3 w (fun i => (hc i).1)]
    change _ + l * (n - s w) + p = _
    have hr : (f06LayerProductMatrix cap 2 (3 + 2) (f06LayerRepresentative cap 3 w)).rank = M - k w := by
      change (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank = M - k w
      omega
    rw [hs, Nat.sub_zero, hr]
  rw [← hlen] at hcheck
  dsimp only [F05B5ConcreteMarginBounds] at hcheck
  obtain ⟨P, hP, _, hAvoid₀⟩ :=
    f05B5Cubic_avoidExtreme_of_positiveMargin (K := K) squares cubes m l p h6 hN hpos hwid
  obtain ⟨S, hS, _, hAvoid₁⟩ := f05CubicSquareStratum_avoid cap a
    (fun i => (hc i).1) (fun i => (hc i).2) hfirst square
    (fun w _ h => ⟨h.2.1, squareSupport_of_not_touched cap hmixed w h.2.2⟩) (by
    intro w hw he
    have hsupport := squareSupport_of_not_touched cap hmixed w he.2.2
    have hsize := Submodule.finrank_le (f05CubicSquareKernel cap w)
    rw [Module.finrank_fintype_fun_eq_card, f05SquareQuadratic_card, hlist, hc1] at hsize
    have hke := (f05CubicSquareKernel_equiv cap w hsupport).finrank_eq
    rw [hke] at hsize
    change k w ≤ squares.choose 2 at hsize
    have hsq2 : 2 ≤ squares := by
      by_contra! hs
      have hz := Nat.choose_eq_zero_of_lt hs
      have hpos := he.2.1
      omega
    have hmarg := hcheck false (k w) he.2.1 (by simpa [hsq] using hsq2)
    rw [hsq] at hmarg
    have hh := hmarg (rank_lower w hw) hsize
    have heq : f05B5Hilbert (squares - 2) cubes 3 = (n - 2).choose 3 + cubes * (n - 2 - 1) := by
      rw [cubicCount, show squares - 2 + cubes = n - 2 by omega]
    simp only [f05B5DeficientBudget, hsq, Bool.false_eq_true, ↓reduceIte, heq] at hh
    dsimp only
    rw [hlist, hc1, hc2, cardLayer 3 (by decide), rank_constraints w hw he.1]
    exact hh)
  obtain ⟨C, hC, _, hAvoid₂⟩ := f05CubicTouchedStratum_avoid cap a
    (fun i => (hc i).1) (fun i => (hc i).2) hfirst cube (fun _ _ h => h.2) (by
    intro w hw he
    obtain ⟨v, t, hv, i, _, hi⟩ := he.2
    have hcpos : 0 < cubes := by
      rw [← hc2, List.count_pos_iff, ← hlist]
      exact List.mem_ofFn.mpr ⟨i, hi⟩
    have hk : 0 < k w := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨v, fun hz => hv (by rw [hz]; rfl)⟩
    have hle : k w ≤ M := by have hh := rank_add w; omega
    have hmarg := hcheck true (k w) hk hcpos
    rw [hsq] at hmarg
    have hh := hmarg (rank_lower w hw) hle
    have heq : f05B5Hilbert squares (cubes - 1) 3 = (n - 1).choose 3 + (cubes - 1) * (n - 1 - 1) := by
      rw [cubicCount, show squares + (cubes - 1) = n - 1 by omega]
    simp only [f05B5DeficientBudget, hsq, ↓reduceIte, heq] at hh
    dsimp only
    rw [hlist, hc2, cardLayer 2 (by decide), cardLayer 3 (by decide), rank_constraints w hw he.1]
    exact hh)
  have hex : ∃ z, MvPolynomial.eval z (P * S * C) ≠ 0 := by
    by_contra! hz
    apply mul_ne_zero (mul_ne_zero hP hS) hC
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    exact hz z
  obtain ⟨z, hz⟩ := hex
  simp only [map_mul, mul_ne_zero_iff] at hz
  refine ⟨z ∘ e.symm, fun w hw => ?_⟩
  by_cases hs : 0 < s w
  · exact hAvoid₀ z hz.1.1 w hw (.inl hs)
  have hs0 : s w = 0 := by omega
  by_cases hk : k w = 0
  · have hr : (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank = M := by
      simpa only [hk, Nat.add_zero] using rank_add w
    exact hAvoid₀ z hz.1.1 w hw (.inr hr)
  by_cases hh : touchesCubic cap w
  · exact hAvoid₂ z hz.2 w hw ⟨hs0, hh⟩
  · exact hAvoid₁ z hz.1.2 w hw ⟨hs0, Nat.pos_of_ne_zero hk, hh⟩

public theorem f05B5Cubic_finiteCover_of_bounds {K : Type*} [Field K] [Infinite K]
    (squares cubes m l p : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) (hcheck : F05B5ConcreteMarginBounds (squares + cubes) cubes m l p) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let a := f05QuadraticMixedDegrees m l p
    let L := F05SocleCoefficientIndex cap 3 a
    f05B5Hilbert squares cubes 3 ≤ m * f05B5Hilbert squares cubes 2 + l * cs.length + p →
    ∃ z : L → K, ∀ w : F06LayerIndex cap 3 → K, w ≠ 0 →
      (f05MixedSocleConstraints cap a 3 w).mulVec z ≠ 0 :=
  f05B5Cubic_cover_of_bounds squares cubes m l p h6 hN
    (f05B5Finite_positiveMarginBounds _ _ m l p h6 h19 (by omega) (by omega)) hcheck

/-- The original uniform check is a sufficient instance of the concrete
check, for every covering width. -/
public theorem f05B5Cubic_finiteCover_of_margins {K : Type*} [Field K] [Infinite K]
    (squares cubes m l p : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) (hcheck : f05B5DeficientMarginsOK (squares + cubes) cubes = true) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let a := f05QuadraticMixedDegrees m l p
    let L := F05SocleCoefficientIndex cap 3 a
    f05B5Hilbert squares cubes 3 ≤ m * f05B5Hilbert squares cubes 2 + l * cs.length + p →
    ∃ z : L → K, ∀ w : F06LayerIndex cap 3 → K, w ≠ 0 →
      (f05MixedSocleConstraints cap a 3 w).mulVec z ≠ 0 := by
  let n := squares + cubes
  have hsq : n - cubes = squares := Nat.add_sub_cancel _ _
  have hM : 0 < f05B5Hilbert squares cubes 2 := by
    rw [f05B5Hilbert_eq _ _ _ (by decide)]
    apply f06BaselineCount_positive
    simp
    omega
  dsimp only
  intro hw
  have hw' : f05B5Hilbert squares cubes 3 ≤ m * f05B5Hilbert squares cubes 2 + l * n + p := by
    simpa [n, Nat.add_comm] using hw
  refine f05B5Cubic_finiteCover_of_bounds squares cubes m l p h6 h19 hN ?_ hw
  intro touch k hk ht hR hK
  have hc : f05B5DeficientMarginCheck n cubes touch = true := by
    cases touch
    · exact (Bool.and_eq_true_iff.mp hcheck).1
    · exact (Bool.and_eq_true_iff.mp hcheck).2
  have hh := f05B5Deficient_strict n cubes k m l p touch hc hk ht
  rw [hsq] at hh hR hK
  change f05B5DeficientBudget n cubes k touch < m * (f05B5Hilbert (n - cubes) cubes 2 - k) + l * n + p
  rw [hsq]
  exact hh hM hR hK hw'

end PublicationFormalization.H1053
