module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

namespace PublicationFormalization.H1053

variable {m n t F : Type*}
  [Fintype t] [DecidableEq t]

/-- F06: a nonzero minor after reducing integral entries modulo 2 has a
nonzero integral determinant. No claim about primes is needed for this step. -/
public theorem integralMinorNeZeroOfModTwo (A : Matrix m n ℤ)
    (rows : t → m) (cols : t → n)
    (hmod : ((A.map (Int.castRingHom (ZMod 2))).submatrix rows cols).det ≠ 0) :
    (A.submatrix rows cols).det ≠ 0 := by
  intro hzero
  apply hmod
  rw [← (Int.castRingHom (ZMod 2)).map_det_submatrix, hzero, map_zero]

/-- The same minor remains nonzero after base change to any characteristic-zero field. -/
public theorem charZeroMinorNeZeroOfModTwo [Field F] [CharZero F] (A : Matrix m n ℤ)
    (rows : t → m) (cols : t → n)
    (hmod : ((A.map (Int.castRingHom (ZMod 2))).submatrix rows cols).det ≠ 0) :
    ((A.map (Int.castRingHom F)).submatrix rows cols).det ≠ 0 := by
  rw [← (Int.castRingHom F).map_det_submatrix]
  exact Int.cast_ne_zero.mpr (integralMinorNeZeroOfModTwo A rows cols hmod)

/-- F06: a modular witness of maximal-size nonzero minor implies full rank
for the integral presentation over every field of characteristic zero.
This theorem does not construct or verify any particular pivot transcript. -/
public theorem maximalRankOfModTwoMinor [Fintype m] [Fintype n] [Field F] [CharZero F]
    (A : Matrix m n ℤ) (rows : t → m) (cols : t → n)
    (hsize : Fintype.card t = min (Fintype.card m) (Fintype.card n))
    (hmod : ((A.map (Int.castRingHom (ZMod 2))).submatrix rows cols).det ≠ 0) :
    (A.map (Int.castRingHom F)).rank = min (Fintype.card m) (Fintype.card n) := by
  have hlow := Matrix.rank_submatrix_le (A.map (Int.castRingHom F)) rows cols
  rw [Matrix.rank_of_det_ne_zero (charZeroMinorNeZeroOfModTwo A rows cols hmod), hsize] at hlow
  exact le_antisymm
    (le_min (Matrix.rank_le_card_height _) (Matrix.rank_le_card_width _)) hlow

end PublicationFormalization.H1053
