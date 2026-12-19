module

import PublicationFormalization.H1053.CoordinateShorteningManuscriptR2

open PublicationFormalization.H1053

namespace H1053Consumer

private noncomputable abbrev baseCap : F06Exponent 2 := Finsupp.single 0 2
private noncomputable abbrev box (c : ℕ) : F06Exponent 2 := baseCap + Finsupp.single 1 c
private noncomputable abbrev x : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0

private theorem sourceNonempty (c : ℕ) : 0 < Fintype.card (F06LayerIndex (box c) 2) := by
  have contained : baseCap ≤ box c := le_add_of_nonneg_right zero_le
  have weight : f06Weight baseCap = 2 := by
    simp [baseCap, f06Weight, Finsupp.single_apply]
  have member := (f06MemSupport (box c) baseCap 2).mpr ⟨contained, weight⟩
  exact Fintype.card_pos_iff.mpr ⟨⟨baseCap, member⟩⟩

/-- Multiplication by `x` from degree two to degree three has a weakly
smaller normalized rank after shortening the second cap from two to one. -/
theorem shortenSecondCap :
    ((f06LayerProductMatrix (box 1) 2 3 x).rank : ℚ) / Fintype.card (F06LayerIndex (box 1) 2) ≤
      ((f06LayerProductMatrix (box 2) 2 3 x).rank : ℚ) / Fintype.card (F06LayerIndex (box 2) 2) := by
  have baseZero : baseCap 1 = 0 := by
    simp [baseCap]
  exact h1053CoordinateShorteningManuscriptR2 baseCap 1 baseZero x 1 2 1
    (MvPolynomial.isHomogeneous_X ℚ 0) (sourceNonempty 1) (sourceNonempty 2)

#print axioms shortenSecondCap

end H1053Consumer
