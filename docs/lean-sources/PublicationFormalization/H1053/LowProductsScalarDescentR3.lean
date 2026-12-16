module

public import PublicationFormalization.H1053.FreeWindowCommon
import all PublicationFormalization.H1053.FreeWindowCommon
public import PublicationFormalization.H1053.ConditionalTwoQuotientScalarMap

namespace PublicationFormalization.H1053

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {n : Nat}
local notation "P" => MvPolynomial (Fin n)
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin n)

private theorem ground_nonzero_preserved (J : Ideal (P K))
    (hJ : J.IsHomogeneous (H K)) (d : Nat) (p : H K d) (hp : p.val ∉ J) :
    MvPolynomial.map (algebraMap K E) p.val ∉ J.map (MvPolynomial.map (algebraMap K E)) := by
  classical
  let _ : Module.Finite K ↥(H K d) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg _ _ _)
  let _ : Module.Finite K (F06IdealLayerQuotient J d) :=
    Module.Finite.of_surjective (F06IdealLayer J d).mkQ (F06IdealLayer J d).mkQ_surjective
  let B := Module.finBasis K (F06IdealLayerQuotient J d)
  obtain ⟨L, C, hL, hC⟩ := h1053QuotientBasis_scalarExtension (E := E) J d
    (fun q hq => MvPolynomial.homogeneousComponent_mem_of_mem hJ hq d) B
  have hB (i) : h1053QuotientScalarMap (E := E) J d (B i) = C i := by
    rw [← hL i,h1053QuotientScalarMap_mkQ,hC]
  let v := (F06IdealLayer J d).mkQ p
  intro he
  have hv : h1053QuotientScalarMap (E := E) J d v = 0 := by
    change h1053QuotientScalarMap (E := E) J d ((F06IdealLayer J d).mkQ p) = 0
    rw [h1053QuotientScalarMap_mkQ]
    exact (Submodule.Quotient.mk_eq_zero _).mpr he
  have hz : v = 0 := by
    apply B.repr.injective
    ext i
    have h := h1053QuotientScalarMap_repr J d B C hB v i
    rw [hv,map_zero,Finsupp.zero_apply] at h
    rw [map_zero,Finsupp.zero_apply]
    apply (algebraMap K E).injective
    rw [map_zero]
    exact h.symm
  have hz' : (F06IdealLayer J d).mkQ p = 0 := hz
  change Submodule.Quotient.mk p = 0 at hz'
  exact hp ((Submodule.Quotient.mk_eq_zero (F06IdealLayer J d)).mp hz')

/-- Descent of the precise low-degree product condition, including along
the coefficient embedding into an algebraic closure. -/
public theorem h1053LowProductsSurvive_descendsR3 (J : Ideal (P K))
    (hJ : J.IsHomogeneous (H K)) (B : Nat)
    (hE : h1053LowProductsSurvive (J.map (MvPolynomial.map (algebraMap K E))) B) :
    h1053LowProductsSurvive J B := by
  unfold h1053LowProductsSurvive at hE ⊢
  intro r s hrs x y hx hy hx0 hy0 hxy
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := Submodule.mem_map.mp hy
  let f : P K →+* P E := MvPolynomial.map (algebraMap K E)
  let J' := J.map f
  let π := Ideal.Quotient.mkₐ E J'
  have hp0 : p ∉ J := fun h => hx0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hq0 : q ∉ J := fun h => hy0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have xp : π (f p) ∈ h1053ImageLayer π r :=
    Submodule.mem_map.mpr ⟨f p, MvPolynomial.IsHomogeneous.map hp (algebraMap K E), rfl⟩
  have yq : π (f q) ∈ h1053ImageLayer π s :=
    Submodule.mem_map.mpr ⟨f q, MvPolynomial.IsHomogeneous.map hq (algebraMap K E), rfl⟩
  have hx' : π (f p) ≠ 0 := fun h =>
    ground_nonzero_preserved J hJ r ⟨p,hp⟩ hp0 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hy' : π (f q) ≠ 0 := fun h =>
    ground_nonzero_preserved J hJ s ⟨q,hq⟩ hq0 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  apply hE r s hrs _ _ xp yq hx' hy'
  rw [← map_mul,← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_map_of_mem f
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul]
  exact hxy

#print axioms h1053LowProductsSurvive_descendsR3

end PublicationFormalization.H1053
