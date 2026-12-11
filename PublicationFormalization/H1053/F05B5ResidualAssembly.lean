module

public import PublicationFormalization.H1053.F05B5FiniteCubicMaxRank
public import PublicationFormalization.H1053.F05B5ResidualSelector
public import PublicationFormalization.H1053.F05B5ArchivePointBridge
public import PublicationFormalization.H1053.F05B5ResidualPivot07
public import PublicationFormalization.H1053.F05B5ResidualPivot08

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- Only the explicit residual rows need seed matrices. The analytic
branch and padding construction handle the other lists. -/
@[expose] public def F05B5ResidualRanksAt (K : Type*) [Field K] (n c : Nat) : Prop :=
  let cs := List.replicate c 2 ++ List.replicate (n - c) 1
  ∀ m l p, (n,c,m,l,p) ∈ f05B5ResidualCoverPlan →
    ∃ seed, ((f06ArchiveIntegralMatrix cs [p,l,m] 3 seed).map (Int.castRingHom K)).rank = f06PowerCount cs 3

/-- If a verified list covers the plan for `n`, each of its profiles
can use those exact seeds without guessing a positional correspondence. -/
public theorem f05B5ResidualRanksAt_of_table {K : Type*} [Field K]
    (n c : Nat) (rows : List F05B5ResidualPivot)
    (hshape : rows.map F05B5ResidualPivot.shape = (f05B5ResidualCoverPlan.filter (fun s => decide (s.1 = n))))
    (replay : ∀ r ∈ rows, ((f06ArchiveIntegralMatrix r.caps r.counts 3 r.seed).map (Int.castRingHom K)).rank =
      f06PowerCount r.caps 3) : F05B5ResidualRanksAt K n c := by
  intro m l p h
  have hmem : (n,c,m,l,p) ∈ rows.map F05B5ResidualPivot.shape := by
    rw [hshape]
    exact List.mem_filter.mpr ⟨h, decide_eq_true rfl⟩
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hmem
  obtain ⟨n', c', m', l', p', height, seed, encoded⟩ := r
  change (n',c',m',l',p') = (n,c,m,l,p) at he
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨seed, replay _ hr⟩

public theorem f05B5ResidualRanksAt06 {K : Type*} [Field K] [CharZero K] (c : Nat) :
    F05B5ResidualRanksAt K 6 c :=
  f05B5ResidualRanksAt_of_table _ c (f05B5ResidualPivotTable.take 3) (by decide +kernel) f05B5ResidualRank06

public theorem f05B5ResidualRanksAt07 {K : Type*} [Field K] [CharZero K] (c : Nat) :
    F05B5ResidualRanksAt K 7 c :=
  f05B5ResidualRanksAt_of_table _ c f05B5ResidualRows07 (by decide +kernel) f05B5ResidualRank07

public theorem f05B5ResidualRanksAt08 {K : Type*} [Field K] [CharZero K] (c : Nat) :
    F05B5ResidualRanksAt K 8 c :=
  f05B5ResidualRanksAt_of_table _ c f05B5ResidualRows08 (by decide +kernel) f05B5ResidualRank08

/-- Every covering list on a residual profile is handled either directly
by incidence, or by inclusion of a checked full-row-rank minor. -/
public theorem f05B5CoverChoices_of_residualRanks {K : Type*} [Field K] [Infinite K] [CharZero K]
    (squares cubes : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) (hE : cubes ∈ f05B5ExpectedDeficientExceptions (squares + cubes))
    (hOld : (squares + cubes,cubes) ∉ ([(6,5),(7,4),(11,0)] : List (Nat × Nat)))
    (checked : F05B5ResidualRanksAt K (squares + cubes) cubes) : F05B5CoverChoices K squares cubes := by
  let n := squares + cubes
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let H := f05B5Hilbert squares cubes 3
  let M := f05B5Hilbert squares cubes 2
  have hsq : n - cubes = squares := Nat.add_sub_cancel _ _
  have hlen : cs.length = n := by simp [cs, n, Nat.add_comm]
  have hsum : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
  have hM : 0 < M := by
    change 0 < f05B5Hilbert squares cubes 2
    rw [f05B5Hilbert_eq _ _ _ (by decide)]
    apply f06BaselineCount_positive
    simp
    omega
  dsimp only [F05B5CoverChoices]
  intro m l p hw
  change H ≤ m * M + l * cs.length + p at hw
  have hwidth : H ≤ m * M + l * n + p := by simpa only [hlen] using hw
  have hr := f05B5Cover_or_residual n cubes m l p h6 h19 (by omega) (by omega) hE hOld
  rw [hsq] at hr
  rcases hr hM hwidth with hb | ⟨a,b,d,hplan,ha,hl,hp⟩
  · exact f05B5Cubic_finiteCover_of_bounds squares cubes m l p h6 h19 hN hb hw
  · obtain ⟨seed, hcert⟩ := checked a b d hplan
    change ((f06ArchiveIntegralMatrix (List.replicate cubes 2 ++ List.replicate (n - cubes) 1)
      [d,b,a] 3 seed).map (Int.castRingHom K)).rank = _ at hcert
    rw [hsq] at hcert
    have hext := f05Archive_coverRank_of_subcounts (K := K) cs 3 (f06PowerCount cs 3)
      a b d m l p seed (f06Targets_count cs 3) ha hl hp hcert
    exact f05B5ArchiveFullRank_to_avoidance cs m l p seed (by omega) hext

/-- At any admissible finite profile, only its residual rows need to be
replayed; all other cases are handled by the uniform geometry. -/
public theorem f05B5Finite_lateRankWitness_of_residualRanks {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (checked : F05B5ResidualRanksAt K (squares + cubes) cubes)
    (hN : 11 ≤ 2 * cubes + squares) (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) := by
  by_cases h : f05B5FiniteCubicSupported (squares + cubes) cubes
  · exact f05B5Cubic_finiteSupportedWitness squares cubes h6 h19 hN h b hb
  have hE : cubes ∈ f05B5ExpectedDeficientExceptions (squares + cubes) := by
    by_contra he
    exact h (Or.inl he)
  have hOld : (squares + cubes,cubes) ∉ ([(6,5),(7,4),(11,0)] : List (Nat × Nat)) := by
    intro he
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    exact h (Or.inr he)
  exact f05B5CubicLateRankWitness_of_cover squares cubes hN
    (f05B5CoverChoices_of_residualRanks squares cubes h6 h19 hN hE hOld checked) b hb

/-- First three finite bands: previously proved exceptional profiles and
the newly replayed residual rows now cover every admissible profile. -/
public theorem f05B5SmallBands_lateRankWitness {K ι : Type*} [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (hn : 6 ≤ squares + cubes ∧ squares + cubes ≤ 8)
    (hN : 11 ≤ 2 * cubes + squares) (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) := by
  apply f05B5Finite_lateRankWitness_of_residualRanks squares cubes hn.1 (by omega) _ hN b hb
  have he : squares + cubes = 6 ∨ squares + cubes = 7 ∨ squares + cubes = 8 := by omega
  rcases he with he | (he | he)
  · rw [he]; exact f05B5ResidualRanksAt06 cubes
  · rw [he]; exact f05B5ResidualRanksAt07 cubes
  · rw [he]; exact f05B5ResidualRanksAt08 cubes

public theorem f05B5SmallBands_genericHilbertSeries {K ι : Type*} [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (hn : 6 ≤ squares + cubes ∧ squares + cubes ≤ 8)
    (hN : 11 ≤ 2 * cubes + squares) (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * (1 - ∑ i : ι, Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 :=
  f05B5GenericHilbertSeries_of_cubicWitness squares cubes hN b hb
    (f05B5SmallBands_lateRankWitness squares cubes hn hN b hb)

/-- Union of the uniformly supported profiles and the fully replayed
bands. The finite admissibility hypotheses are kept separate. -/
@[expose] public def f05B5ExpandedFiniteSupport (n c : Nat) : Prop :=
  f05B5FiniteCubicSupported n c ∨ n ≤ 8

public instance (n c : Nat) : Decidable (f05B5ExpandedFiniteSupport n c) := by
  unfold f05B5ExpandedFiniteSupport
  infer_instance

public theorem f05B5ExpandedFinite_lateRankWitness {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) (hs : f05B5ExpandedFiniteSupport (squares + cubes) cubes)
    (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) := by
  rcases hs with h | h
  · exact f05B5Cubic_finiteSupportedWitness squares cubes h6 h19 hN h b hb
  · exact f05B5SmallBands_lateRankWitness squares cubes ⟨h6,h⟩ hN b hb

end PublicationFormalization.H1053
