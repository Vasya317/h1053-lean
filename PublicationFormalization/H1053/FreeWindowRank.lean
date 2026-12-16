module

public import PublicationFormalization.H1053.ProjectiveIncidence

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

section

variable {K A I R : Type*} [Field K] [CommRing A] [Algebra K A]
variable {S G : I → Type*} {n : Nat}

/-- A column from generator block `i` depends only on the independent
parameters of the same block. The row basis is dual to the target layer. -/
@[expose] public noncomputable def h1053TraceTensor (trace : A →ₗ[K] K)
    (e : Fin n ≃ (Σ i, G i)) (dual : R → A) (src : (i : I) → S i → A)
    (forms : (i : I) → G i → A) (r : R) (j : Fin n) (t : Σ i, S i) : K := by
  classical
  exact if t.1 = (e j).1 then trace (dual r * src t.1 t.2 * forms (e j).1 (e j).2) else 0

variable [Fintype I]

/-- The parameter matrix is the matrix of the actual generator products
read in the dual target coordinates, not a matrix of matching dimensions. -/
public theorem h1053TraceTensor_parameterAt [∀ i, Fintype (G i)] (trace : A →ₗ[K] K)
    (e : Fin n ≃ (Σ i, G i)) (dual : R → A) (src : (i : I) → S i → A)
    (forms : (i : I) → G i → A) (z : Fin n → K) (r : R) (i : I) (t : S i) :
    h1053ParameterMatrix (h1053TraceTensor trace e dual src forms) z r ⟨i,t⟩ =
      trace (dual r * src i t * (∑ k, z (e.symm ⟨i,k⟩) • forms i k)) := by
  classical
  let term (q : Σ j, G j) : K :=
    (if i = q.1 then trace (dual r * src i t * forms q.1 q.2) else 0) * z (e.symm q)
  change (∑ j, h1053TraceTensor trace e dual src forms r j ⟨i,t⟩ * z j) = _
  have hsum : (∑ j, h1053TraceTensor trace e dual src forms r j ⟨i,t⟩ * z j) = ∑ q, term q := by
    calc
      _ = ∑ j, term (e j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [term, h1053TraceTensor]
      _ = _ := Equiv.sum_comp e term
  rw [hsum, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [term, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro _ _
    ac_rfl
  · intro j _ hj
    simp [term, Ne.symm hj]
  · simp

variable [Fintype R] [∀ i, Fintype (S i)]

/-- The scalar found by testing a nonzero product in one block is the
corresponding coordinate of the full incidence contraction. No splitting
or independence of different projective test vectors is assumed. -/
public theorem h1053TraceTensor_contractionAt (trace : A →ₗ[K] K)
    (e : Fin n ≃ (Σ i, G i)) (dual : R → A) (src : (i : I) → S i → A)
    (forms : (i : I) → G i → A) (v : R → K) (w : (Σ i, S i) → K) (i : I) (k : G i) :
    (h1053IncidenceMatrix (h1053TraceTensor trace e dual src forms) w)ᵀ.mulVec v
      (e.symm ⟨i,k⟩) =
      trace (((∑ r, v r • dual r) * (∑ t, w ⟨i,t⟩ • src i t)) * forms i k) := by
  classical
  have hblock (r : R) :
      (∑ t : (Σ i, S i), h1053TraceTensor trace e dual src forms r (e.symm ⟨i,k⟩) t * w t) =
        ∑ t : S i, trace (dual r * src i t * forms i k) * w ⟨i,t⟩ := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · apply Finset.sum_congr rfl
      intro t _
      unfold h1053TraceTensor
      rw [e.apply_symm_apply]
      simp
    · intro j _ hj
      simp [h1053TraceTensor, hj]
    · simp
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, h1053IncidenceMatrix,
    Matrix.of_apply, hblock]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ac_rfl

/-- Full mixed maximal rank in one degree of a free window, once low
products are known to have no nonzero zero-products and the socle pairing
separates the low layer from the proposed generators. Row coordinates are
read by the dual vectors; the assumptions state precisely why the
matrix method applies over an infinite field of any characteristic. -/
public theorem h1053FreeWindowLayerRank [Infinite K] (trace : A →ₗ[K] K)
    (e : Fin n ≃ (Σ i, G i)) (dual : R → A) (src : (i : I) → S i → A)
    (forms : (i : I) → G i → A) (low : I → Submodule K A)
    (hdeg : ∀ i r t, dual r * src i t ∈ low i)
    (hprod : ∀ (i : I) (v : R → K) (w : S i → K), v ≠ 0 → w ≠ 0 →
      (∑ r, v r • dual r) * (∑ t, w t • src i t) ≠ 0)
    (hpair : ∀ (i : I) (x : A), x ∈ low i → x ≠ 0 →
      ∃ k : G i, trace (x * forms i k) ≠ 0) :
    let a := h1053TraceTensor trace e dual src forms
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 →
        (h1053ParameterMatrix a z).rank = min (Fintype.card R) (Fintype.card (Σ i, S i)) := by
  classical
  dsimp only
  apply h1053GenericRank_of_noZeroPair
  intro v w hv hw hzero
  obtain ⟨t,ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  let i := t.1
  let wi : S i → K := fun j => w ⟨i,j⟩
  have hwi : wi ≠ 0 := fun h => ht (congrFun h t.2)
  let x := (∑ r, v r • dual r) * (∑ j, wi j • src i j)
  have hx : x ∈ low i := by
    dsimp only [x]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Submodule.sum_mem _ fun j _ => (low i).smul_mem _
      (Submodule.sum_mem _ fun r _ => (low i).smul_mem _ (hdeg i r j))
  obtain ⟨k,hk⟩ := hpair i x hx (hprod i v wi hv hwi)
  apply hk
  rw [← h1053TraceTensor_contractionAt trace e dual src forms v w i k]
  exact congrFun hzero (e.symm ⟨i,k⟩)

#print axioms h1053FreeWindowLayerRank
#print axioms h1053TraceTensor_parameterAt

end

end PublicationFormalization.H1053
