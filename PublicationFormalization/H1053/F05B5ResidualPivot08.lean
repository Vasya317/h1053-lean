module

public import PublicationFormalization.H1053.F05B5ResidualPivotTable

namespace PublicationFormalization.H1053

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

@[expose] public def f05B5ResidualRows08 : List F05B5ResidualPivot :=
  (f05B5ResidualPivotTable.drop 8).take 7

private theorem widths : f05B5ResidualRows08.all F05B5ResidualPivot.widthCheck = true := by
  decide +kernel

private theorem sweepA : (f05B5ResidualRows08.take 2).all F05B5ResidualPivot.sweepCheck = true := by
  decide +kernel

private theorem sweepB : ((f05B5ResidualRows08.drop 2).take 2).all F05B5ResidualPivot.sweepCheck = true := by
  decide +kernel

private theorem sweepC : ((f05B5ResidualRows08.drop 4).take 2).all F05B5ResidualPivot.sweepCheck = true := by
  decide +kernel

private theorem sweepD : (f05B5ResidualRows08.drop 6).all F05B5ResidualPivot.sweepCheck = true := by
  decide +kernel

private theorem split_all {α : Type*} (xs : List α) (f : α → Bool) (t : Nat) :
    xs.all f = ((xs.take t).all f && (xs.drop t).all f) := by
  nth_rw 1 [← List.take_append_drop t xs]
  rw [List.all_append]

private theorem checked : f05B5ResidualRows08.all F05B5ResidualPivot.sweepCheck = true := by
  rw [split_all f05B5ResidualRows08 _ 2, sweepA,
    split_all (f05B5ResidualRows08.drop 2) _ 2, sweepB, List.drop_drop]
  change (true && (true && (f05B5ResidualRows08.drop 4).all F05B5ResidualPivot.sweepCheck)) = true
  rw [split_all (f05B5ResidualRows08.drop 4) _ 2, sweepC, List.drop_drop]
  change (true && (true && (true && (f05B5ResidualRows08.drop 6).all F05B5ResidualPivot.sweepCheck))) = true
  rw [sweepD]
  rfl

public theorem f05B5ResidualRank08 {K : Type*} [Field K] [CharZero K]
    (r : F05B5ResidualPivot) (hr : r ∈ f05B5ResidualRows08) :
    ((f06ArchiveIntegralMatrix r.caps r.counts 3 r.seed).map (Int.castRingHom K)).rank = f06PowerCount r.caps 3 :=
  r.rank_of_sweep (List.all_eq_true.mp widths _ hr) (List.all_eq_true.mp checked _ hr)

end PublicationFormalization.H1053
