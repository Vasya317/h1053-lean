module

public import PublicationFormalization.H1053.ConditionalTwoSharedOpenR5

open scoped BigOperators

namespace PublicationFormalization.H1053

noncomputable section

variable {K : Type} [Field K]
local notation "P" => MvPolynomial (Fin 21) K
local notation "A(" J ")" => h1053ImageLayer (Ideal.Quotient.mkₐ K J)
local notation "q(" J "," d ")" => Module.finrank K (F06IdealLayerQuotient J d)

public theorem h1053CompanionTheorem911 [Infinite K] {a b s u : Nat}
    (J : Ideal P) [FiniteDimensional K (P ⧸ J)] (profile : H1053TwoLateProfile J s)
    (hs : 19 ≤ s) (hu : u ≤ s) (hb : 1 ≤ b)
    (hfirst : H1053HasSecondAdjunctionOpen J b (s-9) (s-u)
      (min (b*h1053LateGroupWidth J 9 u) q(J,u))) :
    H1053HasTwoLateSharedOpen J a b s u
      (min (b*h1053LateGroupWidth J 9 u) q(J,u))
      (min (a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u) q(J,u))
      (q(J,u)-(a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u)) :=
  h1053TwoLateManuscript_both_ranks_coefficient_open J profile hs hu hb hfirst

public theorem h1053CompanionCorollary912 [Infinite K] {a b s u : Nat}
    (J J' : Ideal P) [FiniteDimensional K (P ⧸ J)] [FiniteDimensional K (P ⧸ J')]
    (first : H1053TwoLateProfile J s) (second : H1053TwoLateProfile J' s)
    (_ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 19 ≤ s) (hu : u ≤ s)
    (hHilbert : ∀ d, q(J,d) = q(J',d))
    (hsecond : H1053HasSecondAdjunctionOpen J b (s-9) (s-u)
      (min (b*h1053LateGroupWidth J 9 u) q(J,u)))
    (hsecond' : H1053HasSecondAdjunctionOpen J' b (s-9) (s-u)
      (min (b*h1053LateGroupWidth J' 9 u) q(J',u))) :
    ∃ r c, H1053HasTwoLateRankCoefficientOpen J a b s u r c ∧
      H1053HasTwoLateRankCoefficientOpen J' a b s u r c :=
  h1053TwoLatePairedManuscript J J' first second _ha hb hs hu hHilbert hsecond hsecond'

#print axioms h1053CompanionTheorem911
#print axioms h1053CompanionCorollary912

end

end PublicationFormalization.H1053
