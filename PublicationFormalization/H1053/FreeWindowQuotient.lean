module

public import PublicationFormalization.H1053.FreeWindowRank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K A σ : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Actual degree pieces in the quotient presentation. -/
@[expose] public noncomputable def h1053ImageLayer (π : MvPolynomial σ K →ₐ[K] A) (d : Nat) : Submodule K A :=
  (MvPolynomial.homogeneousSubmodule σ K d).map π.toLinearMap

public theorem h1053ImageLayer_mul_mem (π : MvPolynomial σ K →ₐ[K] A)
    {d e : Nat} {x y : A} (hx : x ∈ h1053ImageLayer π d) (hy : y ∈ h1053ImageLayer π e) :
    x * y ∈ h1053ImageLayer π (d+e) := by
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := Submodule.mem_map.mp hy
  exact Submodule.mem_map.mpr ⟨p*q, MvPolynomial.IsHomogeneous.mul hp hq, π.map_mul p q⟩

/-- Vanishing of the relation space in the product degree suffices: take
homogeneous lifts and use that the polynomial ring is a domain. -/
public theorem h1053ImageLayer_mul_ne_zero_of_free (π : MvPolynomial σ K →ₐ[K] A)
    {d e : Nat} {x y : A} (hx : x ∈ h1053ImageLayer π d) (hy : y ∈ h1053ImageLayer π e)
    (hnx : x ≠ 0) (hny : y ≠ 0)
    (hfree : ∀ p ∈ MvPolynomial.homogeneousSubmodule σ K (d+e), π p = 0 → p = 0) :
    x * y ≠ 0 := by
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := Submodule.mem_map.mp hy
  have hp0 : p ≠ 0 := fun h => hnx (by simp [h])
  have hq0 : q ≠ 0 := fun h => hny (by simp [h])
  intro h
  exact mul_ne_zero hp0 hq0 (hfree (p*q) (MvPolynomial.IsHomogeneous.mul hp hq) (by simpa using h))

/-- Nonzero products still survive through the first relation degree if
its relation space contains no product of two nonzero positive-degree
forms. Degree-zero factors are handled separately, without assuming
the boundary condition applies to them. -/
public theorem h1053ImageLayer_mul_ne_zero_of_first_relation_avoidance
    (π : MvPolynomial σ K →ₐ[K] A) {B d e : Nat} {x y : A}
    (hde : d + e ≤ B) (hx : x ∈ h1053ImageLayer π d) (hy : y ∈ h1053ImageLayer π e)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hfree : ∀ s < B, ∀ p ∈ MvPolynomial.homogeneousSubmodule σ K s, π p = 0 → p = 0)
    (havoid : ∀ a b, 0 < a → 0 < b → a + b = B →
      ∀ p ∈ MvPolynomial.homogeneousSubmodule σ K a,
      ∀ q ∈ MvPolynomial.homogeneousSubmodule σ K b,
      π (p*q) = 0 → p = 0 ∨ q = 0) :
    x*y ≠ 0 := by
  rcases lt_or_eq_of_le hde with hlt | heq
  · exact h1053ImageLayer_mul_ne_zero_of_free π hx hy hx0 hy0 (hfree (d+e) hlt)
  have scalarLeft {s : Nat} {v w : A} (hv : v ∈ h1053ImageLayer π s)
      (hs : s = 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0) : v*w ≠ 0 := by
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hv
    have hpH : p.IsHomogeneous s := hp
    have ht : p.totalDegree = 0 := Nat.eq_zero_of_le_zero (hs ▸ hpH.totalDegree_le)
    let c := p.coeff 0
    have hc : p = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ht
    rw [hc] at hv0 ⊢
    have hc0 : c ≠ 0 := by
      intro h
      exact hv0 (by simp [h])
    change π (MvPolynomial.C c) * w ≠ 0
    simpa only [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, Algebra.smul_def] using
      (smul_ne_zero hc0 hw0 : c • w ≠ 0)
  by_cases hd : d = 0
  · exact scalarLeft hx hd hx0 hy0
  by_cases he : e = 0
  · simpa only [mul_comm] using scalarLeft hy he hy0 hx0
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := Submodule.mem_map.mp hy
  intro hkill
  have hk : π (p*q) = 0 := (π.map_mul p q).trans hkill
  rcases havoid d e (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he) heq p hp q hq hk with h | h
  · exact hx0 (by simp [h])
  · exact hy0 (by simp [h])

private theorem sumBasis_ne_zero {ι : Type*} [Fintype ι] {U : Submodule K A}
    (b : Module.Basis ι K U) (v : ι → K) (hv : v ≠ 0) :
    (∑ i, v i • (b i : A)) ≠ 0 := by
  intro hzero
  apply hv
  apply b.equivFun.symm.injective
  rw [map_zero]
  apply Subtype.ext
  simpa only [b.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
    using hzero

/-- The rank argument uses survival of nonzero products, not the
stronger condition that the entire relation space is zero. -/
public theorem h1053Rank_in_quotient_of_low_products [Infinite K]
    {I R : Type*} [Fintype I] [Fintype R] {S G : I → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (G i)] {n : Nat}
    (π : MvPolynomial σ K →ₐ[K] A) (trace : A →ₗ[K] K)
    (e : Fin n ≃ (Σ i, G i)) (N u : Nat) (a : I → Nat)
    (dual : Module.Basis R K (h1053ImageLayer π u))
    (src : (i : I) → Module.Basis (S i) K (h1053ImageLayer π (a i)))
    (forms : (i : I) → Module.Basis (G i) K (h1053ImageLayer π (N-(u+a i))))
    (hprod : ∀ i x y, x ∈ h1053ImageLayer π u → y ∈ h1053ImageLayer π (a i) →
      x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (hsocle : ∀ i, ∀ x ∈ h1053ImageLayer π (u+a i), x ≠ 0 →
      ∃ y ∈ h1053ImageLayer π (N-(u+a i)), trace (x*y) ≠ 0) :
    let M := h1053TraceTensor trace e (fun r => (dual r : A))
      (fun i t => (src i t : A)) (fun i t => (forms i t : A))
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 →
        (h1053ParameterMatrix M z).rank = min (Fintype.card R) (Fintype.card (Σ i, S i)) := by
  classical
  dsimp only
  apply h1053FreeWindowLayerRank trace e _ _ _ (fun i => h1053ImageLayer π (u+a i))
  · intro i r t
    exact h1053ImageLayer_mul_mem π (dual r).property (src i t).property
  · intro i v w hv hw
    apply hprod i _ _ _ _ (sumBasis_ne_zero dual v hv) (sumBasis_ne_zero (src i) w hw)
    · exact Submodule.sum_mem _ fun r _ => (h1053ImageLayer π u).smul_mem _ (dual r).property
    · exact Submodule.sum_mem _ fun t _ => (h1053ImageLayer π (a i)).smul_mem _ (src i t).property
  · intro i x hx h0
    obtain ⟨y,hy,ht⟩ := hsocle i x hx h0
    by_contra! hz
    let y' : h1053ImageLayer π (N-(u+a i)) := ⟨y,hy⟩
    have hrep : (∑ k, (forms i).equivFun y' k • (forms i k : A)) = y := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val ((forms i).sum_equivFun y')
    apply ht
    rw [← hrep]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero]

/-- One-layer rank for the original free polynomial window. -/
public theorem h1053FreeWindowRank_in_quotient [Infinite K]
    {I R : Type*} [Fintype I] [Fintype R] {S G : I → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (G i)] {n : Nat}
    (π : MvPolynomial σ K →ₐ[K] A) (trace : A →ₗ[K] K)
    (e : Fin n ≃ (Σ i, G i)) (N B u : Nat) (a : I → Nat)
    (dual : Module.Basis R K (h1053ImageLayer π u))
    (src : (i : I) → Module.Basis (S i) K (h1053ImageLayer π (a i)))
    (forms : (i : I) → Module.Basis (G i) K (h1053ImageLayer π (N-(u+a i))))
    (hbound : ∀ i, u+a i ≤ B)
    (hfree : ∀ d ≤ B, ∀ p ∈ MvPolynomial.homogeneousSubmodule σ K d, π p = 0 → p = 0)
    (hsocle : ∀ i, ∀ x ∈ h1053ImageLayer π (u+a i), x ≠ 0 →
      ∃ y ∈ h1053ImageLayer π (N-(u+a i)), trace (x*y) ≠ 0) :
    let M := h1053TraceTensor trace e (fun r => (dual r : A))
      (fun i t => (src i t : A)) (fun i t => (forms i t : A))
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 →
        (h1053ParameterMatrix M z).rank = min (Fintype.card R) (Fintype.card (Σ i, S i)) :=
  h1053Rank_in_quotient_of_low_products π trace e N u a dual src forms
    (fun i _ _ hx hy hx0 hy0 =>
      h1053ImageLayer_mul_ne_zero_of_free π hx hy hx0 hy0 (hfree _ (hbound i))) hsocle

#print axioms h1053ImageLayer_mul_ne_zero_of_free
#print axioms h1053ImageLayer_mul_ne_zero_of_first_relation_avoidance
#print axioms h1053FreeWindowRank_in_quotient

end PublicationFormalization.H1053
