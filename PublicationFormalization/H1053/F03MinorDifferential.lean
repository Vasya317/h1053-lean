module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Basic

namespace PublicationFormalization.H1053

open Matrix TrivSqZeroExt

variable {K m n p : Type*} [CommRing K]

/-- Entrywise multiplication by the nilpotent infinitesimal. -/
public def f03Infinitesimal (A : Matrix m n K) : Matrix m n (DualNumber K) :=
  A.map fun a => inr a

private theorem infinitesimal_mul [Fintype n] (A : Matrix m n K) (B : Matrix n p K) :
    f03Infinitesimal A * f03Infinitesimal B = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero (fun k _ => inr_mul_inr K (A i k) (B k j))

/-- An `(r+1)`-minor at `diag(I_r,0)` differentiated over the dual numbers.
The infinitesimal determinant is exactly the bottom-right perturbation,
unaffected by changes of any of the others entries in the minor. -/
public theorem f03BorderedMinorDifferential [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (B : Matrix m Unit K) (C : Matrix Unit m K) (d : K) :
    (Matrix.fromBlocks (1 + f03Infinitesimal A) (f03Infinitesimal B) (f03Infinitesimal C)
      (fun _ _ : Unit => (TrivSqZeroExt.inr d : DualNumber K))).det = TrivSqZeroExt.inr d := by
  let A' := (1 : Matrix m m (DualNumber K)) + f03Infinitesimal A
  let B' := f03Infinitesimal B
  let C' := f03Infinitesimal C
  let D' : Matrix Unit Unit (DualNumber K) := fun _ _ => inr d
  let G := Matrix.fromBlocks (1 : Matrix m m (DualNumber K)) 0 (-C')
    (1 : Matrix Unit Unit (DualNumber K))
  have hG : G.det = 1 := by
    simp [G, Matrix.det_fromBlocks_zero₁₂]
  have hCA : C' * A' = C' := by
    change (f03Infinitesimal C) * (1 + f03Infinitesimal A) = _
    rw [Matrix.mul_add, Matrix.mul_one, infinitesimal_mul, add_zero]
  have hCB : C' * B' = 0 := infinitesimal_mul C B
  have hrow : G * Matrix.fromBlocks A' B' C' D' = Matrix.fromBlocks A' B' 0 D' := by
    simp [G, Matrix.fromBlocks_multiply, hCA, hCB]
  have hdet : (Matrix.fromBlocks A' B' C' D').det = A'.det * D'.det := by
    calc
      _ = (G * Matrix.fromBlocks A' B' C' D').det := by rw [Matrix.det_mul, hG, one_mul]
      _ = _ := by rw [hrow, Matrix.det_fromBlocks_zero₂₁]
  let F : DualNumber K →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
  have hmap : F.mapMatrix A' = 1 := by
    ext i j
    by_cases h : i = j <;>
      simp [A', F, f03Infinitesimal, RingHom.mapMatrix_apply, Matrix.one_apply, h]
  have hfst : A'.det.fst = 1 := by
    change F A'.det = 1
    rw [F.map_det, hmap, Matrix.det_one]
  change (Matrix.fromBlocks A' B' C' D').det = _
  rw [hdet, Matrix.det_unique D']
  apply TrivSqZeroExt.ext
  · simp [D', hfst]
  · simp [D', hfst]

section Normalized

variable {V R S : Type*} [AddCommGroup V] [Module K V]
  [Fintype m] [DecidableEq m]

/-- The minor with all pivot rows and columns, and one extra row and column.
`D` is the direction matrix and the base matrix is `diag(I,0)`. -/
public noncomputable def f03NormalizedMinor (D : Matrix (m ⊕ R) (m ⊕ S) K)
    (i : R) (j : S) : DualNumber K :=
  (Matrix.fromBlocks (1 + f03Infinitesimal D.toBlocks₁₁)
    (f03Infinitesimal (fun k (_ : Unit) => D (Sum.inl k) (Sum.inr j)))
    (f03Infinitesimal (fun (_ : Unit) k => D (Sum.inr i) (Sum.inl k)))
    (fun _ _ : Unit => inr (D (Sum.inr i) (Sum.inr j)))).det

public theorem f03NormalizedMinor_eq (D : Matrix (m ⊕ R) (m ⊕ S) K) (i : R) (j : S) :
    f03NormalizedMinor D i j = inr (D (Sum.inr i) (Sum.inr j)) :=
  f03BorderedMinorDifferential _ _ _ _

/-- The determinant equations from all the bordered minors are exactly the
vanishing of the bottom-right block at first order. -/
public theorem f03NormalizedMinorVanishing (D : Matrix (m ⊕ R) (m ⊕ S) K) :
    (∀ i j, f03NormalizedMinor D i j = 0) ↔ (∀ i j, D (Sum.inr i) (Sum.inr j) = 0) := by
  simp_rw [f03NormalizedMinor_eq]
  constructor
  · intro h i j
    exact congrArg TrivSqZeroExt.snd (h i j)
  · intro h i j
    simpa only [h i j] using (show (inr (0 : K) : DualNumber K) = 0 from rfl)

/-- Every bottom-right entry of a direction matrix is a linear functional
in the parameters. It vanishes on any tangent subspace satisfying the
first-order equations of the bordered minors. -/
public def f03CornerFunctional (M : V →ₗ[K] Matrix (m ⊕ R) (m ⊕ S) K)
    (i : R) (j : S) : Module.Dual K V :=
  (LinearMap.proj (Sum.inr j)).comp ((LinearMap.proj (Sum.inr i)).comp M)

public theorem f03CornerFunctionalMemConormal (M : V →ₗ[K] Matrix (m ⊕ R) (m ⊕ S) K)
    (T : Submodule K V)
    (hT : ∀ v ∈ T, ∀ i j, f03NormalizedMinor (M v) i j = 0) (i : R) (j : S) :
    f03CornerFunctional M i j ∈ T.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  intro v hv
  exact (f03NormalizedMinorVanishing (M v)).1 (hT v hv) i j

/-- The conormal functional associated with an arbitrary kernel vector and
cokernel covector, each written in its nonpivot coordinates. -/
public def f03KernelCokernelFunctional [Fintype R] [Fintype S]
    (M : V →ₗ[K] Matrix (m ⊕ R) (m ⊕ S) K) (lambda : R → K) (u : S → K) :
    Module.Dual K V :=
  ∑ i, ∑ j, (lambda i * u j) • f03CornerFunctional M i j

omit [Fintype m] [DecidableEq m] in
public theorem f03KernelCokernelFunctional_apply [Fintype R] [Fintype S]
    (M : V →ₗ[K] Matrix (m ⊕ R) (m ⊕ S) K) (lambda : R → K) (u : S → K) (v : V) :
    f03KernelCokernelFunctional M lambda u v =
      ∑ i, ∑ j, lambda i * u j * (M v) (.inr i) (.inr j) := by
  simp only [f03KernelCokernelFunctional, f03CornerFunctional, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, LinearMap.proj_apply]
  rfl

public theorem f03KernelCokernelFunctionalMemConormal [Fintype R] [Fintype S]
    (M : V →ₗ[K] Matrix (m ⊕ R) (m ⊕ S) K) (T : Submodule K V)
    (hT : ∀ v ∈ T, ∀ i j, f03NormalizedMinor (M v) i j = 0)
    (lambda : R → K) (u : S → K) :
    f03KernelCokernelFunctional M lambda u ∈ T.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  intro v hv
  rw [f03KernelCokernelFunctional_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact Finset.sum_eq_zero fun j _ => by
    rw [(f03NormalizedMinorVanishing (M v)).1 (hT v hv) i j, mul_zero]

end Normalized

/-- At a matrix over a field of coefficients, differentiating the
right-kernel equation and contracting with any left-kernel vector
kills the correction from the differentiated right-kernel vector.
No change of bases or smoothness of the rank locus is required. -/
public theorem f03Derivation_mulVec_contract {L : Type*} [Field L] [Algebra K L]
    [Fintype m] [Fintype n] (D : Derivation K L L) (A : Matrix m n L)
    (u : n → L) (v : m → L) (hu : A.mulVec u = 0) (hv : A.transpose.mulVec v = 0) :
    (∑ i, ((A.map D).mulVec u) i * v i) = 0 := by
  have hdiff : (A.map D).mulVec u + A.mulVec (D ∘ u) = 0 := by
    funext i
    have h := congrArg D (congrFun hu i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      Pi.add_apply, Pi.zero_apply, map_sum, D.leibniz, smul_eq_mul, Finset.sum_add_distrib,
      map_zero] at h ⊢
    simpa only [mul_comm (D _) (_ : L), add_comm] using h
  have hz : dotProduct (A.mulVec (D ∘ u)) v = 0 := by
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, hv, dotProduct, Finset.sum_eq_zero]
    intro i _
    rw [Pi.zero_apply, mul_zero]
  have h := congrArg (fun x => dotProduct x v) hdiff
  rw [add_dotProduct, hz, add_zero, zero_dotProduct] at h
  exact h

#print axioms f03Derivation_mulVec_contract

end PublicationFormalization.H1053
