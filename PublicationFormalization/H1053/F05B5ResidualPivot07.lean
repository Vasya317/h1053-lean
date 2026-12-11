module

public import PublicationFormalization.H1053.F05B5ResidualPivotTable

namespace PublicationFormalization.H1053

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

@[expose] public def f05B5ResidualRows07 : List F05B5ResidualPivot :=
  (f05B5ResidualPivotTable.drop 3).take 5

private theorem widths : f05B5ResidualRows07.all F05B5ResidualPivot.widthCheck = true := by
  decide +kernel

private theorem sweepA : (f05B5ResidualRows07.take 2).all F05B5ResidualPivot.sweepCheck = true := by
  decide +kernel

private theorem sweepB : ((f05B5ResidualRows07.drop 2).take 2).all F05B5ResidualPivot.sweepCheck = true := by
  decide +kernel

private theorem sweepC : (f05B5ResidualRows07.drop 4).all F05B5ResidualPivot.sweepCheck = true := by
  decide +kernel

private theorem checked : f05B5ResidualRows07.all F05B5ResidualPivot.sweepCheck = true := by
  have he : f05B5ResidualRows07 = f05B5ResidualRows07.take 2 ++ (f05B5ResidualRows07.drop 2).take 2 ++
      f05B5ResidualRows07.drop 4 := by
    have hdrop : f05B5ResidualRows07.drop 4 = (f05B5ResidualRows07.drop 2).drop 2 := by
      rw [List.drop_drop]
    symm
    rw [List.append_assoc, hdrop, List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [he]
  simp only [List.all_append, sweepA, sweepB, sweepC, Bool.and_self]

public theorem f05B5ResidualRank07 {K : Type*} [Field K] [CharZero K]
    (r : F05B5ResidualPivot) (hr : r ∈ f05B5ResidualRows07) :
    ((f06ArchiveIntegralMatrix r.caps r.counts 3 r.seed).map (Int.castRingHom K)).rank = f06PowerCount r.caps 3 :=
  r.rank_of_sweep (List.all_eq_true.mp widths _ hr) (List.all_eq_true.mp checked _ hr)

end PublicationFormalization.H1053
