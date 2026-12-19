module

import PublicationFormalization.H1053.F06MixedB9ManuscriptCheckedV55

open PublicationFormalization.H1053

namespace H1053Companion

private def mixedB9ExampleOffset (i : Fin 17) : Nat :=
  if i.val < 2 then 8 else 9

private theorem mixedB9ExampleOffset_le (i : Fin 17) : mixedB9ExampleOffset i ≤ 9 := by
  unfold mixedB9ExampleOffset
  split <;> decide

-- Six cubics and seven quadrics have socle degree 19. Two late forms
-- have degree 11 and fifteen have degree 10, as in the Appendix A.1 witness.
theorem mixedB9Example :
    F06MixedHilbertSumFormula ℚ (List.replicate 6 2 ++ List.replicate 7 1)
      mixedB9ExampleOffset :=
  h1053MixedB9_manuscript ℚ (Fin 17) 7 6 mixedB9ExampleOffset 9 (by decide)
    mixedB9ExampleOffset_le (by decide)

#print axioms mixedB9Example

end H1053Companion
