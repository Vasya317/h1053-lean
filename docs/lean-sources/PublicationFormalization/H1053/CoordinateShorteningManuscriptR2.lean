module

public import PublicationFormalization.H1053.F05ChainMatching
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

namespace PublicationFormalization.H1053

/-- Normalized rank under shortening one coordinate of the monomial box.
The exponent layer enumerates the graded monomial basis and the two
product matrices use the same homogeneous lift in each quotient. -/
public theorem h1053CoordinateShorteningManuscriptR2 {K : Type*} [Field K]
    (baseCap : F06Exponent n) (j : Fin n) (hbase : baseCap j = 0)
    (w : MvPolynomial (Fin n) K) (c a e : Nat) (hw : w.IsHomogeneous e)
    (hShort : 0 < Fintype.card (F06LayerIndex (baseCap + Finsupp.single j c) a))
    (hOrig : 0 < Fintype.card (F06LayerIndex (baseCap + Finsupp.single j (c + 1)) a)) :
    ((f06LayerProductMatrix (baseCap + Finsupp.single j c) a (a + e) w).rank : ℚ) /
        (Fintype.card (F06LayerIndex (baseCap + Finsupp.single j c) a) : ℚ) ≤
      ((f06LayerProductMatrix (baseCap + Finsupp.single j (c + 1)) a (a + e) w).rank : ℚ) /
        (Fintype.card (F06LayerIndex (baseCap + Finsupp.single j (c + 1)) a) : ℚ) := by
  have hShortQ : (0 : ℚ) < Fintype.card (F06LayerIndex (baseCap + Finsupp.single j c) a) := by
    exact_mod_cast hShort
  have hOrigQ : (0 : ℚ) < Fintype.card (F06LayerIndex (baseCap + Finsupp.single j (c + 1)) a) := by
    exact_mod_cast hOrig
  apply (div_le_div_iff₀ hShortQ hOrigQ).mpr
  exact_mod_cast (f05CoordinateRank_normalized baseCap j hbase w c a e hw)

#print axioms h1053CoordinateShorteningManuscriptR2

end PublicationFormalization.H1053
