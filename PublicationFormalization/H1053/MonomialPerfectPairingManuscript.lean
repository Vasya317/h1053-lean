module

public import PublicationFormalization.H1053.F03SoclePairing

namespace PublicationFormalization.H1053

/-- In the standard monomial coordinates of a truncated polynomial ring,
the coefficient of the socle monomial in the product gives an isomorphism
from each degree layer to the dual of the complementary layer. -/
public theorem h1053MonomialPerfectPairing {n : Nat} {K : Type*} [Field K]
    (cap : F06Exponent n) (a b : Nat) (hab : a + b = f06Weight cap) :
    ∃ E : (F06LayerIndex cap a → K) ≃ₗ[K] Module.Dual K (F06LayerIndex cap b → K),
      ∀ v w, E v w =
        (f06LayerRepresentative cap a v * f06LayerRepresentative cap b w).coeff cap := by
  classical
  let e := f06SocleComplement cap a b hab
  let B := Pi.basisFun K (F06LayerIndex cap b)
  let E : (F06LayerIndex cap a → K) ≃ₗ[K] Module.Dual K (F06LayerIndex cap b → K) :=
    (LinearEquiv.funCongrLeft K K e.symm).trans B.toDualEquiv
  refine ⟨E, ?_⟩
  intro v w
  rw [f06SoclePairing_coeff cap a b hab]
  have basis_eval (i : F06LayerIndex cap b) : E v (B i) = v (e.symm i) := by
    change ((LinearEquiv.funCongrLeft K K e.symm).trans B.toDualEquiv) v (B i) = _
    rw [LinearEquiv.trans_apply, Module.Basis.toDualEquiv_apply, Module.Basis.toDual_apply_left]
    rfl
  calc
    E v w = E v (∑ i, B.repr w i • B i) := congrArg (E v) (B.sum_repr w).symm
    _ = ∑ i, v (e.symm i) * w i := by
      simp only [map_sum, map_smul, smul_eq_mul, basis_eval, B, Pi.basisFun_repr, mul_comm]
    _ = _ := Fintype.sum_equiv e.symm _ _ (fun i => by
      change v (e.symm i) * w i = v (e.symm i) * w (e (e.symm i))
      rw [Equiv.apply_symm_apply])

#print axioms h1053MonomialPerfectPairing

end PublicationFormalization.H1053
