module

public import PublicationFormalization.H1053.F06ArchiveRank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PublicationFormalization.H1053

/-- The quotient here is the coordinate target modulo the span of the
seeded product columns. Identification with the manuscript's full ideal
component is a separate, later obligation. -/
@[expose] public noncomputable def f06ArchiveCoordinateRelations (K : Type*) [Field K]
    (caps counts : List Nat) (u seed : Nat) : Submodule K (F06ArchiveRowIndex caps u → K) :=
  Submodule.span K (Set.range ((f06ArchiveIntegralMatrix caps counts u seed).map
    (Int.castRingHom K)).col)

public theorem f06ArchiveCoordinateCokernelDimension (K : Type*) [Field K]
    (caps counts : List Nat) (u seed rank : Nat)
    (hr : ((f06ArchiveIntegralMatrix caps counts u seed).map (Int.castRingHom K)).rank = rank) :
    Module.finrank K ((F06ArchiveRowIndex caps u → K) ⧸
      f06ArchiveCoordinateRelations K caps counts u seed) = (f06Targets caps u).length - rank := by
  have hrel : Module.finrank K (f06ArchiveCoordinateRelations K caps counts u seed) = rank := by
    unfold f06ArchiveCoordinateRelations
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact hr
  rw [Submodule.finrank_quotient, hrel, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end PublicationFormalization.H1053
