module

public import PublicationFormalization.H1053.ConditionalTwoManuscriptTheorem

set_option warningAsError false

open scoped BigOperators

namespace PublicationFormalization.H1053

noncomputable section

variable {K : Type} [Field K]
local notation "P" => MvPolynomial (Fin 21) K
local notation "A(" J ")" => h1053ImageLayer (Ideal.Quotient.mkₐ K J)
local notation "q(" J "," d ")" => Module.finrank K (F06IdealLayerQuotient J d)
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin 21) K
local notation "i(" J "," d ")" => Module.finrank K
  (Submodule.restrictScalars K J ⊓ H d : Submodule K P)
attribute [local instance] MvPolynomial.gradedAlgebra

public structure H1053TwoLateProfile (J : Ideal P) (s : Nat) : Prop where
  homogeneous : J.IsHomogeneous H
  socleOne : Module.finrank K (A(J) s) = 1
  socleTop : ∀ x : P ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) → x ∈ A(J) s
  below : ∀ d < 5, i(J,d) = 0
  five : i(J,5) = 3
  six : i(J,6) = 63
  seven : i(J,7) = 693
  eight : i(J,8) = 5313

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

@[expose] public def H1053HasTwoLateSharedOpen
    (J : Ideal P) (a b s u r₀ r c : Nat) : Prop :=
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
        Module.finrank K (f06AdjunctionMap J g₂ (fun _ => s-9) hg₂ (s-u)).range = r₀ ∧
        Module.finrank K (f06AdjunctionMap J (Sum.elim g₁ g₂) (h1053TwoDegreeProfile (s-8) (s-9))
          (h1053TwoDegreeHomogeneous g₁ g₂ (s-8) (s-9) hg₁ hg₂) (s-u)).range = r ∧
        q(J ⊔ Ideal.span (Set.range (Sum.elim g₁ g₂)),s-u) = c

public theorem h1053CompanionTheorem911 [Infinite K] {a b s u : Nat}
    (J : Ideal P) [FiniteDimensional K (P ⧸ J)] (profile : H1053TwoLateProfile J s)
    (hs : 19 ≤ s) (hu : u ≤ s) (hb : 1 ≤ b)
    (hfirst : H1053HasSecondAdjunctionOpen J b (s-9) (s-u)
      (min (b*h1053LateGroupWidth J 9 u) q(J,u))) :
    H1053HasTwoLateSharedOpen J a b s u
      (min (b*h1053LateGroupWidth J 9 u) q(J,u))
      (min (a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u) q(J,u))
      (q(J,u)-(a*h1053LateGroupWidth J 8 u+b*h1053LateGroupWidth J 9 u)) := by
  sorry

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
      H1053HasTwoLateRankCoefficientOpen J' a b s u r c := by
  sorry

end

end PublicationFormalization.H1053
