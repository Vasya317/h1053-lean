module

import PublicationFormalization.H1053.FixedCokernelVectorIdeal

open PublicationFormalization.H1053

namespace H1053Consumer

variable {I : Type*} [Fintype I]

/-- When the invariant source equals the kernel, a positive complementary
layer makes every kernel vector ideal proper. Corollary 8.4 rules out
the unit in degree zero by its strict floor bound. -/
theorem vectorIdealProperAtZeroBudget {n : ℕ} (cap : F06Exponent n)
    [Nontrivial (F06CapQuotient ℚ cap)]
    (order : MonomialOrder (Fin n)) (d u : ℕ) (sumDegree : d+u = f06Weight cap)
    (a : I → ℕ) (fits : ∀ i, a i ≤ d) (f : ∀ i, f06CapLayer ℚ cap (d-a i))
    (maximum : ∀ g, Module.finrank ℚ (h1053FixedCokernel_gradedFamily
      (f06CapLayer ℚ cap) (f06CapLayer_mul ℚ cap) a fits g).range ≤
      Module.finrank ℚ (h1053FixedCokernel_gradedFamily
        (f06CapLayer ℚ cap) (f06CapLayer_mul ℚ cap) a fits f).range)
    (positive : 0 < Module.finrank ℚ (f06CapLayer ℚ cap u)) :
    let A := f06CapLayer ℚ cap
    let m := f06CapLayer_mul ℚ cap
    letI : FiniteDimensional ℚ (A d) := h1053FixedCokernel_capLayer_finite cap d
    let F := h1053FixedCokernel_gradedFamily A m a fits
    let U := (F f).range
    let Q := (F f).ker
    let p := h1053GradedSocleDualEquiv A m (f06CapLayer_one ℚ cap)
      (h1053FixedCokernel_capTop cap) (h1053FixedCokernel_capNoLower cap) sumDegree
    let W := U.dualAnnihilator.comap p.toLinearMap
    let V := Submodule.pi Set.univ (fun i => h1053FixedCokernel_gradedCapAnn cap (a i) u W)
    V = Q → ∀ q : Q, h1053FixedCokernel_vectorIdeal cap a u W q.val ≠ ⊤ := by
  intro A m F U Q p W V equal q whole
  have dimensions : Module.finrank ℚ V = Module.finrank ℚ Q :=
    congrArg (fun T : Submodule ℚ (∀ i, A (a i)) => Module.finrank ℚ T) equal
  have strict : Module.finrank ℚ Q * (Module.finrank ℚ V - Module.finrank ℚ Q) *
      Module.finrank ℚ (A 0) < Module.finrank ℚ (A u) := by
    rw [dimensions, Nat.sub_self, Nat.mul_zero, Nat.zero_mul]
    exact positive
  let J := h1053FixedCokernel_vectorIdeal cap a u W q.val
  let D := (J.restrictScalars ℚ).comap (A 0).subtype
  have vanishes : D = ⊥ :=
    (h1053FixedCokernel_vectorIdeal_floor cap order d u sumDegree a fits f maximum 0 (by omega) q).2 strict
  let unit : A 0 := ⟨1, f06CapLayer_one ℚ cap⟩
  have member : unit ∈ D := by
    change (1 : F06CapQuotient ℚ cap) ∈ J
    change J = ⊤ at whole
    rw [whole]
    exact Submodule.mem_top
  rw [vanishes, Submodule.mem_bot] at member
  have value : (1 : F06CapQuotient ℚ cap) = 0 := congrArg Subtype.val member
  exact one_ne_zero value

#print axioms vectorIdealProperAtZeroBudget

end H1053Consumer
