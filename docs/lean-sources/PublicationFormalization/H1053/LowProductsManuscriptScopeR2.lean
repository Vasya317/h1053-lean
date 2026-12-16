module

public import PublicationFormalization.H1053.FreeWindowCommon

namespace PublicationFormalization.H1053

open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K I : Type*} [Field K] [Infinite K] [Fintype I] {m : Nat}
variable {G : I → Type*} [∀ i, Fintype (G i)]
local notation "Poly" => MvPolynomial (Fin m) K
local notation "layer" => h1053ImageLayer

/-- Positive truncation on a fixed base with surviving low products.
The empty list uses first-zero propagation in the original quotient. -/
public theorem h1053LowProductsFullFiniteListR2
    (J : Ideal Poly) (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N B : Nat) (hN : 2*B < N)
    (b : I → Nat) (hb : ∀ i, b i ≤ B)
    (trace : (Poly ⧸ J) →ₗ[K] K)
    (hdis : ∀ t < N, Disjoint (layer (Ideal.Quotient.mkₐ K J) t)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : Poly ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) →
      x ∈ layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N) = 1)
    (htrace : ∃ x ∈ layer (Ideal.Quotient.mkₐ K J) N, trace x ≠ 0)
    (hprod : h1053LowProductsSurvive J B)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (H : Polynomial ℤ) (hH : ∀ t, H.coeff t = Module.finrank K (F06IdealLayerQuotient J t)) :
    let d := fun i => N-b i
    let Q := H * ∏ i : I, (1 - Polynomial.X ^ d i)
    ∃ P : MvPolynomial (Σ i, G i) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) T) =
          if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  classical
  rcases isEmpty_or_nonempty I with hi | hi
  · let _ : IsEmpty I := hi
    dsimp only
    refine ⟨1, one_ne_zero, ⟨fun _ => 0, by simp⟩, ?_⟩
    intro z _ T
    have hrange : Set.range (h1053LateFamilyFromCoordinates J (fun i => N-b i) bas z) =
        (∅ : Set Poly) := by
      ext q
      constructor
      · rintro ⟨i, _⟩
        exact isEmptyElim i
      · intro h
        exact h.elim
    have hprod' : (∏ i : I, (1-Polynomial.X^(N-b i) : Polynomial ℤ)) = 1 := by simp
    have hJz : J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J (fun i => N-b i) bas z)) = J := by
      rw [hrange,Ideal.span_empty,sup_bot_eq]
    refine (congrArg (fun I' : Ideal Poly => Module.finrank K (F06IdealLayerQuotient I' T)) hJz).trans ?_
    simp only [hprod',mul_one]
    by_cases hprefix : ∀ j : Fin (T+1), 0 < H.coeff j
    · rw [ite_eq_left hprefix,hH,Int.toNat_natCast]
    · rw [ite_eq_right hprefix]
      push Not at hprefix
      obtain ⟨j,hj⟩ := hprefix
      rw [hH] at hj
      have hz : Module.finrank K (F06IdealLayerQuotient J j.val) = 0 := by omega
      exact f06PolynomialQuotientZeroAbove J (Nat.le_of_lt_succ j.isLt) hz
  · let _ : Nonempty I := hi
    exact h1053TruncatedHilbertSeries_of_low_products J hJ N B hN b hb
      trace hdis hann hdim htrace hprod bas H hH

#print axioms h1053LowProductsFullFiniteListR2

end PublicationFormalization.H1053
