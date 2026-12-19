module

public import PublicationFormalization.H1053.ConditionalTwoPairedManuscript

namespace PublicationFormalization.H1053

variable {K : Type} [Field K]
local notation "P" => MvPolynomial (Fin 21) K
local notation "q(" J "," d ")" => Module.finrank K (F06IdealLayerQuotient J d)

public theorem h1053CompanionTheorem911MixedOnly [Infinite K] {a b s u : Nat}
    (J : Ideal P) [FiniteDimensional K (P ⧸ J)] (profile : H1053TwoLateProfile J s)
    (hs : 19 ≤ s) (hu : u ≤ s) (hb : 1 ≤ b)
    (hfirst : H1053HasSecondAdjunctionOpen J b (s - 9) (s - u)
      (min (b * h1053LateGroupWidth J 9 u) q(J,u))) :
    H1053HasTwoLateRankCoefficientOpen J a b s u
      (min (a * h1053LateGroupWidth J 8 u + b * h1053LateGroupWidth J 9 u) q(J,u))
      (q(J,u) - (a * h1053LateGroupWidth J 8 u + b * h1053LateGroupWidth J 9 u)) :=
  h1053TwoLateManuscript_rank_coefficient_open J profile hs hu hb hfirst

#print axioms h1053CompanionTheorem911MixedOnly

end PublicationFormalization.H1053
