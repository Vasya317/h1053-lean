module

public import PublicationFormalization.H1053.F05B5CubicLeadingBound
public import PublicationFormalization.H1053.F05B5CubicLeadingMargins
public import PublicationFormalization.H1053.F05B5AnnihilatorBounds
public import PublicationFormalization.H1053.F05MixedSocleConstraints
public import PublicationFormalization.H1053.F06ArchiveRank

namespace PublicationFormalization.H1053

/-- Exclusion in the actual cubic dual space from a certified margin.
Every vector with positive linear annihilator, and every vector with
full quadratic multiplication rank, is excluded on one nonempty open
set of coefficients, for arbitrary width-covering multiplicities. -/
public theorem f05B5Cubic_avoidExtreme_of_positiveMargin {K : Type*} [Field K] [Infinite K]
    (squares cubes m l p : Nat) (h6 : 6 ≤ squares + cubes)
    (hN : 11 ≤ 2 * cubes + squares)
    (hmargin : F05B5PositiveMarginBounds (squares + cubes) cubes m l p) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let a := f05QuadraticMixedDegrees m l p
    let L := F05SocleCoefficientIndex cap 3 a
    let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    f05B5Hilbert squares cubes 3 ≤ m * f05B5Hilbert squares cubes 2 + l * cs.length + p →
    ∃ P : MvPolynomial (Fin (Fintype.card L)) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ w : F06LayerIndex cap 3 → K, w ≠ 0 →
        (0 < Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin) ∨
          (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank = f05B5Hilbert squares cubes 2) →
        (f05MixedSocleConstraints cap a 3 w).mulVec (z ∘ e.symm) ≠ 0 := by
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let n := cs.length
  let cap := exponentOfList n cs
  let d := f05QuadraticMixedDegrees m l p
  let H := f05B5Hilbert squares cubes 3
  let M := f05B5Hilbert squares cubes 2
  change H ≤ m * M + l * n + p → _
  intro hwid
  let eligible (w : F06LayerIndex cap 3 → K) :=
    0 < Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin) ∨
      (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank = M
  have hlen : n = squares + cubes := by simp [n, cs, Nat.add_comm]
  have hsum : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
  have hsq : n - cubes = squares := by omega
  have hlist : List.ofFn (fun i => cap i) = cs := listOfExponent rfl
  have hc (i : Fin n) : 1 ≤ cap i ∧ cap i ≤ 2 := f06MixedCaps_bounds cubes squares i
  have hmixed (i : Fin n) : cap i = 1 ∨ cap i = 2 := by have h := hc i; omega
  have hc1 : cs.count 1 = squares := by simp [cs, List.count_append, List.count_replicate]
  have hc2 : cs.count 2 = cubes := by simp [cs, List.count_append, List.count_replicate]
  have heq (t : Nat) (ht : t ≤ 4) : f06PowerCount cs t = f05B5Hilbert squares cubes t := by
    rw [f05B5Hilbert_eq _ _ _ ht]
    exact f05PowerCount_perm List.perm_append_comm _
  have hcard : Fintype.card (F06LayerIndex cap 3) = H := by
    rw [f05LayerCard_ofFn, hlist]
    exact heq 3 (by decide)
  have hM : 0 < M := by
    change 0 < f05B5Hilbert squares cubes 2
    rw [← heq 2 (by decide)]
    exact f06BaselineCount_positive cs 2 (by omega)
  apply f05MixedSocleConstraints_avoidLinearStrata cap d 3 eligible
  intro w hw he
  let U := LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin
  let s := Module.finrank K U
  let W := f06LinearAnnihilator cap 3 U
  let A := Module.finrank K W
  let r := (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank
  change s * (n - s) + (A - 1) < (f05MixedSocleConstraints cap d 3 w).rank
  rw [f05QuadraticMixedConstraints_rank cap 3 m l p w hw,
    f05DegreeOne_rank_eq_linearKernel cap 3 w (fun i => (hc i).1)]
  change _ < m * r + l * (n - s) + p
  by_cases hs : 0 < s
  · have hmem : w ∈ W := fun t => (f06FixedWLinearMatrix_mem_ker cap 3 w t.val).mp t.property
    have hA : 0 < A := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨w, hmem⟩, fun hz => hw (congrArg Subtype.val hz)⟩
    have hs3 : s ≤ 3 := by
      by_contra! hh
      exact (Nat.ne_of_gt hA) (f06LinearAnnihilator_zero_above_dimension cap 3 U (fun i => (hc i).1) hh)
    have hu := f05B5LinearAnnihilator_upper cap 3 (by decide) hmixed U
    rw [hlist, hc1, hc2] at hu
    let T := f05B5CoordinateMax squares cubes 3 s
    change A ≤ T at hu
    have hT : 0 < T := hA.trans_le hu
    rw [← hlen] at hmargin
    have hstrict := hmargin s ⟨hs, hs3⟩
    change 0 < f05B5Hilbert (n - cubes) cubes 2 →
      0 < f05B5CoordinateMax (n - cubes) cubes 3 s →
      f05B5Hilbert (n - cubes) cubes 3 ≤ m * f05B5Hilbert (n - cubes) cubes 2 + l * n + p → _ at hstrict
    rw [hsq] at hstrict
    have hlt := hstrict hM hT hwid
    have hr := f05B5CubicQuadraticRank_lower cap (by omega) hc w hw
    rw [hlist, hc2] at hr
    have hmul := Nat.mul_le_mul_left m hr
    change m * ((n - 3).choose 2 + cubes) ≤ m * r at hmul
    change ((s * (n - s) + T : Nat) : Int) - 1 <
      (↑(m * ((n - 3).choose 2 + cubes) + l * (n - s) + p) : Int) at hlt
    omega
  · have hs0 : s = 0 := by omega
    have hr : r = M := he.resolve_left hs
    have hA := Submodule.finrank_le W
    rw [Module.finrank_fintype_fun_eq_card, hcard] at hA
    rw [hs0, hr, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
    change A - 1 < m * M + l * n + p
    have hmem : w ∈ W := fun t => (f06FixedWLinearMatrix_mem_ker cap 3 w t.val).mp t.property
    have hpos : 0 < A := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨w, hmem⟩, fun hz => hw (congrArg Subtype.val hz)⟩
    change A ≤ H at hA
    omega

public theorem f05B5Cubic_finiteAvoidExtreme {K : Type*} [Field K] [Infinite K]
    (squares cubes m l p : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let a := f05QuadraticMixedDegrees m l p
    let L := F05SocleCoefficientIndex cap 3 a
    let e : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
    f05B5Hilbert squares cubes 3 ≤ m * f05B5Hilbert squares cubes 2 + l * cs.length + p →
    ∃ P : MvPolynomial (Fin (Fintype.card L)) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ w : F06LayerIndex cap 3 → K, w ≠ 0 →
        (0 < Module.finrank K (LinearMap.ker (f06FixedWLinearMatrix cap 3 w).mulVecLin) ∨
          (f06LayerProductMatrix cap 2 5 (f06LayerRepresentative cap 3 w)).rank = f05B5Hilbert squares cubes 2) →
        (f05MixedSocleConstraints cap a 3 w).mulVec (z ∘ e.symm) ≠ 0 :=
  f05B5Cubic_avoidExtreme_of_positiveMargin squares cubes m l p h6 hN
    (f05B5Finite_positiveMarginBounds _ _ m l p h6 h19 (by omega) (by omega))

end PublicationFormalization.H1053
