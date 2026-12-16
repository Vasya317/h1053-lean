module

import PublicationFormalization.H1053.ConditionalTwoSharedOpenR5

open PublicationFormalization.H1053

namespace H1053Consumer

local notation "q(" J "," d ")" => Module.finrank ℚ (F06IdealLayerQuotient J d)

/-- Four forms in degree 10, followed by five in degree 11, on the profile
with socle degree 19. Supply the degree-10 group's maximal rank in degree 14. -/
example (J : Ideal (MvPolynomial (Fin 21) ℚ)) [FiniteDimensional ℚ (_ ⧸ J)]
    (profile : H1053TwoLateProfile J 19)
    (firstRank : H1053HasSecondAdjunctionOpen J 4 10 14 42504)
    (h3 : h1053LateGroupWidth J 8 5 = 1771)
    (h4 : h1053LateGroupWidth J 9 5 = 10626)
    (h5 : q(J,5) = 53127) :
    H1053HasTwoLateSharedOpen J 5 4 19 5 42504 51359 1768 := by
  have first : H1053HasSecondAdjunctionOpen J 4 (19 - 9) (19 - 5)
      (min (4 * h1053LateGroupWidth J 9 5) q(J,5)) := by
    rw [h4, h5]
    exact firstRank
  have conclusion := h1053TwoLateManuscript_both_ranks_coefficient_open
    (a := 5) (b := 4) (s := 19) (u := 5) J profile (by decide) (by decide) (by decide) first
  rw [h3, h4, h5] at conclusion
  exact conclusion

end H1053Consumer
