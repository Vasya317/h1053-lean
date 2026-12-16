module

import PublicationFormalization.H1053.PrimeEarlyWindowManuscript

open PublicationFormalization.H1053
open scoped BigOperators

namespace H1053Consumer

local notation "R" => MvPolynomial (Fin 3) ℚ
local notation "A(" J ")" => h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J)
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin 3) ℚ
attribute [local instance] MvPolynomial.gradedAlgebra

/-- In the prime window with socle degree five, a degree-three form can
kill degree four when both the first and fourth base dimensions are three.
The early comparison and socle premises are explicit inputs. -/
example {L : Type} [Field L] [Algebra ℚ L] (J P : Ideal R)
    [FiniteDimensional ℚ (R ⧸ J)] (homogeneous : J.IsHomogeneous H)
    (comparison : P ≤ J) (prime : (P.map (MvPolynomial.map (algebraMap ℚ L))).IsPrime)
    (agree : ∀ d ≤ 2, ∀ f ∈ H d, f ∈ J → f ∈ P)
    (socle : ∀ x : R ⧸ J, (∀ i, x * Ideal.Quotient.mk J (MvPolynomial.X i) = 0) → x ∈ A(J) 5)
    (top : Module.finrank ℚ (A(J) 5) = 1)
    (h1 : Module.finrank ℚ (F06IdealLayerQuotient J 1) = 3)
    (h4 : Module.finrank ℚ (F06IdealLayerQuotient J 4) = 3) :
    ∃ coefficients : (Σ _ : Fin 1, Fin (Module.finrank ℚ (A(J) 3))) → ℚ,
      let family := h1053LateFamilyFromCoordinates J (fun _ : Fin 1 => 3)
        (fun _ => Module.finBasis ℚ (A(J) 3)) coefficients
      Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range family)) 4) = 0 := by
  obtain ⟨_, _, ⟨coefficients, hcoefficients⟩, hilbert⟩ :=
    h1053GeometricallyPrimeWindow_manuscript (I := Fin 1) (E := Fin 0) J P homogeneous 5 2
      (by decide) (fun _ => 2) (fun _ => le_rfl) comparison prime agree socle top
  let family := h1053LateFamilyFromCoordinates J (fun _ : Fin 1 => 3)
    (fun _ => Module.finBasis ℚ (A(J) 3)) coefficients
  let extra : Fin 0 → R := Fin.elim0
  have hrange : Set.range (Sum.elim family extra) = Set.range family := by
    ext f
    constructor
    · rintro ⟨i | i, rfl⟩
      · exact ⟨i, rfl⟩
      · exact Fin.elim0 i
    · rintro ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
  let Q := h1053WindowBaseSeries J 5 * (1 - Polynomial.X ^ 3)
  have fourth : Q.coeff 4 = 0 := by
    dsimp only [Q]
    rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow]
    rw [h1053WindowBaseSeries_coeff J homogeneous 5 socle 4,
      h1053WindowBaseSeries_coeff J homogeneous 5 socle 1, h4, h1]
    norm_num
  have stop : ¬ ∀ i : Fin 5, 0 < Q.coeff i := by
    intro positive
    have h := positive ⟨4, by decide⟩
    change 0 < Q.coeff 4 at h
    omega
  have formula := hilbert coefficients hcoefficients extra (fun _ => 6)
    (fun _ => by decide) (fun i => Fin.elim0 i) 4
  have zero : Module.finrank ℚ
      (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range (Sum.elim family extra))) 4) = 0 := by
    simpa [family, extra, Q, stop, Fin.prod_univ_one] using formula
  rw [hrange] at zero
  refine ⟨coefficients, ?_⟩
  exact zero

end H1053Consumer
