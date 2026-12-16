module

public import PublicationFormalization.H1053.ConditionalTwoManuscriptTheorem

open scoped BigOperators

namespace PublicationFormalization.H1053

noncomputable section

variable {K : Type} [Field K]
local notation "P" => MvPolynomial (Fin 21) K
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin 21) K
local notation "A(" J ")" => h1053ImageLayer (Ideal.Quotient.mkₐ K J)
local notation "q(" J "," d ")" => Module.finrank K (F06IdealLayerQuotient J d)
local notation "i(" J "," d ")" => Module.finrank K
  (Submodule.restrictScalars K J ⊓ H d : Submodule K P)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The profile and socle premises of the theorem, with no hypothesis
on the first group's multiplication rank. -/
public structure H1053TwoLateProfile (J : Ideal P) (s : Nat) : Prop where
  homogeneous : J.IsHomogeneous H
  socleOne : Module.finrank K (A(J) s) = 1
  socleTop : ∀ x : P ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) → x ∈ A(J) s
  below : ∀ d < 5, i(J,d) = 0
  five : i(J,5) = 3
  six : i(J,6) = 63
  seven : i(J,7) = 693
  eight : i(J,8) = 5313

/-- Rank and coefficient on the same nonempty open in the true coefficient
space, for every choice of homogeneous representatives of its points. -/
@[expose] public def H1053HasTwoLateRankCoefficientOpen
    (J : Ideal P) (a b s u r c : Nat) : Prop :=
  ∃ (n₁ n₂ : Nat) (Y₁ : Module.Basis (Fin n₁) K (A(J) (s-8)))
    (Y₂ : Module.Basis (Fin n₂) K (A(J) (s-9)))
    (p : MvPolynomial (H1053TrueGroupParameters a b n₁ n₂) K),
    (∃ z, MvPolynomial.eval z p ≠ 0) ∧
    ∀ z, MvPolynomial.eval z p ≠ 0 →
      ∀ (g₁ : Fin a → P) (g₂ : Fin b → P)
        (hg₁ : ∀ i, (g₁ i).IsHomogeneous (s-8)) (hg₂ : ∀ i, (g₂ i).IsHomogeneous (s-9)),
        (∀ i, Ideal.Quotient.mk J (g₁ i) =
          ((∑ k, z (.inl (i,k)) • Y₁ k : A(J) (s-8))).val) →
        (∀ i, Ideal.Quotient.mk J (g₂ i) =
          ((∑ k, z (.inr (i,k)) • Y₂ k : A(J) (s-9))).val) →
        Module.finrank K (f06AdjunctionMap J (Sum.elim g₁ g₂) (h1053TwoDegreeProfile (s-8) (s-9))
          (h1053TwoDegreeHomogeneous g₁ g₂ (s-8) (s-9) hg₁ hg₂) (s-u)).range = r ∧
        q(J ⊔ Ideal.span (Set.range (Sum.elim g₁ g₂)),s-u) = c

public theorem h1053TwoLateManuscript_rank_coefficient_open [Infinite K] {a b s u : Nat}
    (J : Ideal P) [FiniteDimensional K (P ⧸ J)] (profile : H1053TwoLateProfile J s)
    (hs : 19 ≤ s) (hu : u ≤ s) (hb : 1 ≤ b)
    (hsecond : H1053HasSecondAdjunctionOpen J b (s-9) (s-u)
      (min (b*h1053LateGroupWidth J 9 u) q(J,u))) :
    H1053HasTwoLateRankCoefficientOpen J a b s u
      (min (a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u) q(J,u))
      (q(J,u)-(a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u)) := by
  obtain ⟨n₁,n₂,Y₁,Y₂,p,_,hp,openCoeff⟩ :=
    h1053TwoLateManuscript_coefficient (a := a) J profile.homogeneous hs hu hb
      profile.socleOne profile.socleTop profile.below profile.five profile.six profile.seven profile.eight hsecond
  refine ⟨n₁,n₂,Y₁,Y₂,p,hp,?_⟩
  intro z hz g₁ g₂ hg₁ hg₂ hz₁ hz₂
  have hc := openCoeff z hz g₁ g₂ (fun i => ⟨hg₁ i,hz₁ i⟩) (fun i => ⟨hg₂ i,hz₂ i⟩)
  exact ⟨h1053TwoLateManuscript_rank_of_coefficient J profile.homogeneous hu
    profile.socleOne profile.socleTop g₁ g₂ hg₁ hg₂ hc,hc⟩

/-- The unnumbered-in-source paired-base corollary, with independent
nonempty coefficient opens but shared numerical rank and coefficient. -/
public theorem h1053TwoLatePairedManuscript [Infinite K] {a b s u : Nat}
    (J J' : Ideal P) [FiniteDimensional K (P ⧸ J)] [FiniteDimensional K (P ⧸ J')]
    (first : H1053TwoLateProfile J s) (second : H1053TwoLateProfile J' s)
    (_ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 19 ≤ s) (hu : u ≤ s)
    (hHilbert : ∀ d, q(J,d) = q(J',d))
    (hsecond : H1053HasSecondAdjunctionOpen J b (s-9) (s-u)
      (min (b*h1053LateGroupWidth J 9 u) q(J,u)))
    (hsecond' : H1053HasSecondAdjunctionOpen J' b (s-9) (s-u)
      (min (b*h1053LateGroupWidth J' 9 u) q(J',u))) :
    ∃ r c, H1053HasTwoLateRankCoefficientOpen J a b s u r c ∧
      H1053HasTwoLateRankCoefficientOpen J' a b s u r c := by
  have hwidth (v : Nat) : h1053LateGroupWidth J v u = h1053LateGroupWidth J' v u := by
    by_cases h : u ≤ v
    · simpa only [h1053LateGroupWidth,ite_eq_left h] using hHilbert (v-u)
    · simp only [h1053LateGroupWidth,ite_eq_right h]
  have h₁ := h1053TwoLateManuscript_rank_coefficient_open (a := a) J first hs hu hb hsecond
  have h₂ := h1053TwoLateManuscript_rank_coefficient_open (a := a) J' second hs hu hb hsecond'
  rw [hwidth 8,hwidth 9,hHilbert u] at h₁
  exact ⟨_,_,h₁,h₂⟩

#print axioms h1053TwoLateManuscript_rank_coefficient_open
#print axioms h1053TwoLatePairedManuscript

end

end PublicationFormalization.H1053
