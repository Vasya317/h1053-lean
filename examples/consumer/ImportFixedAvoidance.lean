module

import PublicationFormalization.H1053.FixedAvoidProductsManuscript

open PublicationFormalization.H1053
open scoped BigOperators

namespace H1053Consumer

private def caps : List Nat := [1, 2, 2]
local notation "R" => MvPolynomial (Fin 3) ℚ
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin 3) ℚ
local notation "Hbar" => MvPolynomial.homogeneousSubmodule (Fin 3) (AlgebraicClosure ℚ)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- With defining degrees `(2,3,3)`, first-relation degree two, and one late
form of degree three, Theorem 9.4 yields a vanishing fourth layer when the
first and fourth base layers both have dimension three. The regular sequence
and product-avoidance hypotheses on the input base are kept explicit. -/
theorem fixedAvoidanceDegreeFour (G : Fin 3 → R)
    (homogeneous : ∀ i : Fin caps.length, (G i).IsHomogeneous (caps[i.val]+1))
    (regular : RingTheory.Sequence.IsRegular R (List.ofFn G))
    (avoidance : ∀ p ∈ Hbar 1, ∀ q ∈ Hbar 1,
      p * q ∈ (Ideal.span (Set.range G)).map
        (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))) → p = 0 ∨ q = 0)
    (first : Module.finrank ℚ (F06IdealLayerQuotient (Ideal.span (Set.range G)) 1) = 3)
    (fourth : Module.finrank ℚ (F06IdealLayerQuotient (Ideal.span (Set.range G)) 4) = 3) :
    ∃ cubic : R, cubic.IsHomogeneous 3 ∧
      Module.finrank ℚ
        (F06IdealLayerQuotient (Ideal.span (Set.range G) ⊔ Ideal.span {cubic}) 4) = 0 := by
  let J := Ideal.span (Set.range G)
  have hJ : J.IsHomogeneous H := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i, rfl⟩
    exact ⟨_, homogeneous i⟩
  have fullAvoidance : ∀ a c, 0 < a → 0 < c → a+c = 2 →
      ∀ p ∈ Hbar a, ∀ q ∈ Hbar c,
      p * q ∈ J.map (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ))) → p = 0 ∨ q = 0 := by
    intro a c ha hc hac
    have aOne : a = 1 := by omega
    have cOne : c = 1 := by omega
    subst a
    subst c
    exact avoidance
  let A := h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J)
  let _ : FiniteDimensional ℚ (R ⧸ J) :=
    (h1053FixedRegular_artinian_trace caps G homogeneous regular).1
  have socle (x : R ⧸ J) (annihilates : ∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) :
      x ∈ A 5 := by
    have socleEq : h1053VariableSocle J = A 5 :=
      h1053FixedRegular_socle caps G homogeneous regular
    have member := (h1053VariableSocle_mem J x).mpr annihilates
    rwa [socleEq] at member
  obtain ⟨_, _, ⟨z, hz⟩, formula⟩ := h1053FixedAvoidProducts_manuscript (I := Fin 1)
    caps (by decide) G homogeneous (by decide) regular 2 (by decide) (by decide)
    (fun _ => 2) (fun _ => le_rfl) fullAvoidance
  let family := h1053LateFamilyFromCoordinates J (fun _ : Fin 1 => 3)
    (fun _ => Module.finBasis ℚ (A 3)) z
  let Q := h1053WindowBaseSeries J 5 * (1 - Polynomial.X^3)
  have zeroCoefficient : Q.coeff 4 = 0 := by
    dsimp only [Q]
    rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow]
    rw [h1053WindowBaseSeries_coeff J hJ 5 socle 4,
      h1053WindowBaseSeries_coeff J hJ 5 socle 1, fourth, first]
    norm_num
  have stop : ¬ ∀ i : Fin 5, 0 < Q.coeff i := by
    intro positive
    have h := positive ⟨4, by decide⟩
    change 0 < Q.coeff 4 at h
    omega
  refine ⟨family 0, ?_, ?_⟩
  · exact h1053LateFamilyFromCoordinates_homogeneous J (fun _ : Fin 1 => 3)
      (fun _ => Module.finBasis ℚ (A 3)) z 0
  · have one : Set.range family = {family 0} := by
      ext f
      constructor
      · rintro ⟨i, rfl⟩
        have indexZero : i = 0 := Subsingleton.elim _ _
        subst i
        exact Set.mem_singleton _
      · intro same
        exact ⟨0, (Set.mem_singleton_iff.mp same).symm⟩
    have zero : Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range family)) 4) = 0 := by
      have evaluated := formula z hz 4
      simp only [Fin.prod_univ_one] at evaluated
      change Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range family)) 4) =
        (if ∀ i : Fin 5, 0 < Q.coeff i then (Q.coeff 4).toNat else 0) at evaluated
      simpa [stop] using evaluated
    rw [one] at zero
    exact zero

#print axioms fixedAvoidanceDegreeFour

end H1053Consumer
