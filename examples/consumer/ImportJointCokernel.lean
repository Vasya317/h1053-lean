module

import PublicationFormalization.H1053.FixedCokernelJointProposition

open PublicationFormalization.H1053

namespace H1053Consumer

/-- When the joint quotient product rank is zero, Proposition 8.2 forces
the joint multiplication map to vanish separately on each fixed tuple. -/
theorem jointMapsVanishAtRankZero {R I T : Type*} [CommRing R] [Algebra ℚ R]
    [FiniteDimensional ℚ R] [Fintype I] [Fintype T]
    (A : ℕ → Submodule ℚ R) [GradedRing A] (multiplication : F02GradedMultiplication A)
    (one : (1 : R) ∈ A 0) (finite : ∀ j, FiniteDimensional ℚ (A j))
    {N : ℕ} (top : A N ≃ₗ[ℚ] ℚ) (step : H1053NoLowerSocle A N)
    (above : ∀ j, N < j → A j = ⊥) (a : I → ℕ) (u : ℕ) (W : Submodule ℚ (A u))
    (Q : Submodule ℚ (∀ i, A (a i))) (b : T → ℕ) (h : ∀ j, A (b j))
    (annihilates : ∀ j, (h j).val ∈ (Ideal.span ((A u).subtype '' (W : Set (A u)))).annihilator) :
    let F := h1053FixedCokernel_productTensor A multiplication a u Q
    let J := h1053FixedCokernel_gradedRelations A multiplication a u W
    let M := h1053FixedCokernel_gradedJoint A multiplication a u b h
    Module.finrank ℚ (F.range.map J.mkQ) = 0 →
      ∀ q : Q, (M.comp F).comp (TensorProduct.mk ℚ Q (A u) q) = 0 := by
  intro F J M quotientZero q
  let _ : ∀ (i : I) (j : T), FiniteDimensional ℚ (A (a i+u+b j)) := fun i j => finite _
  have bound := (h1053FixedCokernel_jointProposition A multiplication one finite top step above
    a u W Q b h annihilates).1 q
  change Module.finrank ℚ ((M.comp F).comp (TensorProduct.mk ℚ Q (A u) q)).range ≤
    Module.finrank ℚ (F.range.map J.mkQ) at bound
  rw [quotientZero] at bound
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero bound))

#print axioms jointMapsVanishAtRankZero

end H1053Consumer
