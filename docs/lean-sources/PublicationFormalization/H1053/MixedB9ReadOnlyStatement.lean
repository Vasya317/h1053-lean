module

public import PublicationFormalization.H1053.F05B6LargeHilbertSeries

namespace PublicationFormalization.H1053

/-- Statement only. This definition names the proposition of the manuscript's
mixed fixed-base theorem; it does not assert or prove that proposition. -/
@[expose] public def MixedB9Statement : Prop :=
  forall (K I : Type*) [Field K] [CharZero K] [Fintype I],
    forall (squares cubics : Nat) (b : I -> Nat) (B : Nat),
      2 * B < 2 * cubics + squares -> (forall i, b i <= B) -> B <= 9 ->
      let cs := List.replicate cubics 2 ++ List.replicate squares 1
      F06MixedHilbertSumFormula K cs b

end PublicationFormalization.H1053
