module

public import PublicationFormalization.H1053.F05B5ResidualAssembly
public import PublicationFormalization.H1053.F05B5ResidualLUCase16
public import PublicationFormalization.H1053.F05B5ResidualLUCase17
public import PublicationFormalization.H1053.F05B5ResidualLUCase18
public import PublicationFormalization.H1053.F05B5ResidualLUCase19
public import PublicationFormalization.H1053.F05B5ResidualLUCase20
public import PublicationFormalization.H1053.F05B5ResidualLUCase21
public import PublicationFormalization.H1053.F05B5ResidualLUCase22
public import PublicationFormalization.H1053.F05B5ResidualLUCase23
public import PublicationFormalization.H1053.F05B5ResidualLUCase24
public import PublicationFormalization.H1053.F05B5ResidualLUCase25

namespace PublicationFormalization.H1053

private def rows09 : List F05B5ResidualPivot := [
  f05B5ResidualPivotTable[15]'(by decide +kernel),
  f05B5ResidualPivotTable[16]'(by decide +kernel),
  f05B5ResidualPivotTable[17]'(by decide +kernel)]

/-- Characteristic-zero ranks for every exceptional row at n = 9. -/
public theorem f05B5ResidualRanksAt09 {K : Type*} [Field K] [CharZero K] (c : Nat) :
    F05B5ResidualRanksAt K 9 c := by
  refine f05B5ResidualRanksAt_of_table 9 c rows09 ?_ ?_
  · rw [f05B5ResidualCoverPlan_exact]
    decide +kernel
  · intro r hr
    simp only [rows09, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ResidualLU16.rank
    · exact ResidualLU17.rank
    · exact ResidualLU18.rank

@[expose] public def f05B5FiniteSupportThrough09 (n c : Nat) : Prop :=
  f05B5FiniteCubicSupported n c ∨ n ≤ 9

public instance (n c : Nat) : Decidable (f05B5FiniteSupportThrough09 n c) := by
  unfold f05B5FiniteSupportThrough09
  infer_instance

public theorem f05B5FiniteThrough09_lateRankWitness {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) (hs : f05B5FiniteSupportThrough09 (squares + cubes) cubes)
    (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) := by
  rcases hs with h | h
  · exact f05B5Cubic_finiteSupportedWitness squares cubes h6 h19 hN h b hb
  · by_cases hh : squares + cubes ≤ 8
    · exact f05B5SmallBands_lateRankWitness squares cubes ⟨h6,hh⟩ hN b hb
    · have hn : squares + cubes = 9 := by omega
      have hc : F05B5ResidualRanksAt K (squares + cubes) cubes := by
        rw [hn]
        exact f05B5ResidualRanksAt09 cubes
      exact f05B5Finite_lateRankWitness_of_residualRanks squares cubes h6 h19 hc hN b hb

private def rows10 : List F05B5ResidualPivot := [
  f05B5ResidualPivotTable[18]'(by decide +kernel),
  f05B5ResidualPivotTable[19]'(by decide +kernel)]

/-- Characteristic-zero ranks for every exceptional row at n = 10. -/
public theorem f05B5ResidualRanksAt10 {K : Type*} [Field K] [CharZero K] (c : Nat) :
    F05B5ResidualRanksAt K 10 c := by
  refine f05B5ResidualRanksAt_of_table 10 c rows10 ?_ ?_
  · rw [f05B5ResidualCoverPlan_exact]
    decide +kernel
  · intro r hr
    simp only [rows10, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ResidualLU19.rank
    · exact ResidualLU20.rank

@[expose] public def f05B5FiniteSupportThrough10 (n c : Nat) : Prop :=
  f05B5FiniteCubicSupported n c ∨ n ≤ 10

public instance (n c : Nat) : Decidable (f05B5FiniteSupportThrough10 n c) := by
  unfold f05B5FiniteSupportThrough10
  infer_instance

public theorem f05B5FiniteThrough10_lateRankWitness {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) (hs : f05B5FiniteSupportThrough10 (squares + cubes) cubes)
    (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) := by
  rcases hs with h | h
  · exact f05B5Cubic_finiteSupportedWitness squares cubes h6 h19 hN h b hb
  · by_cases hh : squares + cubes ≤ 9
    · exact f05B5FiniteThrough09_lateRankWitness squares cubes h6 h19 hN (Or.inr hh) b hb
    · have hn : squares + cubes = 10 := by omega
      have hc : F05B5ResidualRanksAt K (squares + cubes) cubes := by
        rw [hn]
        exact f05B5ResidualRanksAt10 cubes
      exact f05B5Finite_lateRankWitness_of_residualRanks squares cubes h6 h19 hc hN b hb

private def rows11 : List F05B5ResidualPivot := [
  f05B5ResidualPivotTable[20]'(by decide +kernel),
  f05B5ResidualPivotTable[21]'(by decide +kernel)]

public theorem f05B5ResidualRanksAt11 {K : Type*} [Field K] [CharZero K] (c : Nat) :
    F05B5ResidualRanksAt K 11 c := by
  refine f05B5ResidualRanksAt_of_table 11 c rows11 ?_ ?_
  · rw [f05B5ResidualCoverPlan_exact]
    decide +kernel
  · intro r hr
    simp only [rows11, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ResidualLU21.rank
    · exact ResidualLU22.rank

@[expose] public def f05B5FiniteSupportThrough11 (n c : Nat) : Prop :=
  f05B5FiniteCubicSupported n c ∨ n ≤ 11

public instance (n c : Nat) : Decidable (f05B5FiniteSupportThrough11 n c) := by
  unfold f05B5FiniteSupportThrough11
  infer_instance

public theorem f05B5FiniteThrough11_lateRankWitness {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) (hs : f05B5FiniteSupportThrough11 (squares + cubes) cubes)
    (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) := by
  rcases hs with h | h
  · exact f05B5Cubic_finiteSupportedWitness squares cubes h6 h19 hN h b hb
  · by_cases hh : squares + cubes ≤ 10
    · exact f05B5FiniteThrough10_lateRankWitness squares cubes h6 h19 hN (Or.inr hh) b hb
    · have hn : squares + cubes = 11 := by omega
      have hc : F05B5ResidualRanksAt K (squares + cubes) cubes := by
        rw [hn]
        exact f05B5ResidualRanksAt11 cubes
      exact f05B5Finite_lateRankWitness_of_residualRanks squares cubes h6 h19 hc hN b hb

private def rows12 : List F05B5ResidualPivot := [
  f05B5ResidualPivotTable[22]'(by decide +kernel),
  f05B5ResidualPivotTable[23]'(by decide +kernel),
  f05B5ResidualPivotTable[24]'(by decide +kernel)]

public theorem f05B5ResidualRanksAt12 {K : Type*} [Field K] [CharZero K] (c : Nat) :
    F05B5ResidualRanksAt K 12 c := by
  refine f05B5ResidualRanksAt_of_table 12 c rows12 ?_ ?_
  · rw [f05B5ResidualCoverPlan_exact]
    decide +kernel
  · intro r hr
    simp only [rows12, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ResidualLU23.rank
    · exact ResidualLU24.rank
    · exact ResidualLU25.rank

/-- Every admissible finite profile, without a supported-profile hypothesis. -/
public theorem f05B5Finite_lateRankWitness {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) := by
  by_cases hn : squares + cubes ≤ 11
  · exact f05B5FiniteThrough11_lateRankWitness squares cubes h6 h19 hN (Or.inr hn) b hb
  apply f05B5Finite_lateRankWitness_of_residualRanks squares cubes h6 h19 _ hN b hb
  by_cases ht : squares + cubes = 12
  · rw [ht]
    exact f05B5ResidualRanksAt12 cubes
  · have hall : f05B5ResidualCoverPlan.all (fun s => decide (s.1 ≤ 12)) = true := by
      rw [f05B5ResidualCoverPlan_exact]
      decide +kernel
    dsimp only [F05B5ResidualRanksAt]
    intro m l p hr
    have hle : squares + cubes ≤ 12 := of_decide_eq_true (List.all_eq_true.mp hall _ hr)
    omega

end PublicationFormalization.H1053
