module

public import PublicationFormalization.H1053.F06GrassmannCharts
public import PublicationFormalization.H1053.F06ProjectiveKernelCharts
public import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

/-- Matrix of multiplication from degree u to u+1 in the monomial cap
quotient, stacked over an arbitrary family of linear forms. -/
@[expose] public noncomputable def f06LinearAnnihilatorMatrix
    {R ι : Type*} [Semiring R] (cap : F06Exponent n) (u : Nat) (a : ι → Fin n → R) :
    Matrix (ι × F06LayerIndex cap (u + 1)) (F06LayerIndex cap u) R := by
  classical
  exact fun t e => ∑ j : Fin n, if Finsupp.single j 1 + e.val = t.2.val then a t.1 j else 0

public theorem f06LinearAnnihilatorMatrix_map {R T ι : Type*} [Semiring R] [Semiring T]
    (f : R →+* T) (cap : F06Exponent n) (u : Nat) (a : ι → Fin n → R) :
    (f06LinearAnnihilatorMatrix cap u a).map f =
      f06LinearAnnihilatorMatrix cap u (fun i j => f (a i j)) := by
  classical
  ext t e
  simp only [Matrix.map_apply, f06LinearAnnihilatorMatrix, map_sum, apply_ite f, map_zero]

/-- These are the actual retained coefficients of the polynomial
product, not a dimension proxy for its multiplication map. -/
public theorem f06LinearAnnihilatorMatrix_mulVec {ι : Type*} (cap : F06Exponent n) (u : Nat)
    (a : ι → Fin n → K) (v : F06LayerIndex cap u → K) (t : ι × F06LayerIndex cap (u + 1)) :
    (f06LinearAnnihilatorMatrix cap u a).mulVec v t =
      (f06LinearForm (a t.1) * f06LayerRepresentative cap u v).coeff t.2.val := by
  classical
  change (∑ e : F06LayerIndex cap u,
      (∑ j : Fin n, if Finsupp.single j 1 + e.val = t.2.val then a t.1 j else 0) * v e) = _
  rw [show f06LayerRepresentative cap u v =
    ∑ e : F06LayerIndex cap u, MvPolynomial.monomial e.val (v e) from rfl,
    f06LinearForm, Finset.sum_mul, MvPolynomial.coeff_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.coeff_monomial, ite_mul, zero_mul]
  rw [Finset.sum_comm]

private theorem f06LinearProduct_homogeneous (cap : F06Exponent n) (u : Nat)
    (a : Fin n → K) (v : F06LayerIndex cap u → K) :
    (f06LinearForm a * f06LayerRepresentative cap u v).IsHomogeneous (u + 1) := by
  have hlinear : (f06LinearForm a).IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    apply MvPolynomial.isHomogeneous_monomial
    rw [Finsupp.degree_eq_sum]
    exact f06Weight_single i 1
  have hrep := f06LayerRepresentative_homogeneous cap u v
  simpa only [Nat.add_comm 1 u] using hlinear.mul hrep

public theorem f06LinearAnnihilatorMatrix_mem_ker {ι : Type*} (cap : F06Exponent n) (u : Nat)
    (a : ι → Fin n → K) (v : F06LayerIndex cap u → K) :
    v ∈ LinearMap.ker (f06LinearAnnihilatorMatrix cap u a).mulVecLin ↔
      ∀ i, f06LinearForm (a i) * f06LayerRepresentative cap u v ∈ f06CapIdeal cap := by
  constructor
  · intro hv i
    apply (f06MemCapIdealIff cap _).mpr
    intro e he
    by_cases hdeg : e.degree = u + 1
    · have hw : f06Weight e = u + 1 := by
        rwa [Finsupp.degree_eq_sum] at hdeg
      let t : F06LayerIndex cap (u + 1) := ⟨e, (f06MemSupport cap e (u + 1)).mpr ⟨he, hw⟩⟩
      rw [← f06LinearAnnihilatorMatrix_mulVec cap u a v (i, t)]
      exact congrFun (LinearMap.mem_ker.mp hv) (i, t)
    · exact (f06LinearProduct_homogeneous cap u (a i) v).coeff_eq_zero hdeg
  · intro ha
    apply LinearMap.mem_ker.mpr
    funext t
    rw [Matrix.mulVecLin_apply, f06LinearAnnihilatorMatrix_mulVec]
    exact (f06MemCapIdealIff cap _).mp (ha t.1) _
      ((f06MemSupport cap t.2.val (u + 1)).mp t.2.property).1

/-- If the family spans U, the matrix kernel is the actual common
annihilator of U. Both inclusions use annihilation in the cap ideal. -/
public theorem f06LinearAnnihilatorMatrix_ker_eq {ι : Type*} [Fintype ι]
    (cap : F06Exponent n) (u : Nat) (U : Submodule K (Fin n → K)) (a : ι → Fin n → K)
    (hspan : ∀ v : Fin n → K, v ∈ U ↔ ∃ c : ι → K, v = fun j => ∑ i, c i * a i j) :
    LinearMap.ker (f06LinearAnnihilatorMatrix cap u a).mulVecLin =
      f06LinearAnnihilator cap u U := by
  classical
  ext v
  rw [f06LinearAnnihilatorMatrix_mem_ker]
  change (∀ i, f06LinearForm (a i) * f06LayerRepresentative cap u v ∈ f06CapIdeal cap) ↔
    (∀ w : U, f06LinearForm w.val * f06LayerRepresentative cap u v ∈ f06CapIdeal cap)
  constructor
  · intro hv w
    obtain ⟨c, hc⟩ := (hspan w.val).mp w.property
    have hform : f06LinearForm w.val = ∑ i, c i • f06LinearForm (a i) := by
      simp_rw [hc, f06LinearForm, map_sum, Finset.smul_sum,
        MvPolynomial.smul_monomial, smul_eq_mul]
      rw [Finset.sum_comm]
    rw [hform, Finset.sum_mul]
    apply Ideal.sum_mem
    intro i _
    rw [Algebra.smul_mul_assoc]
    exact Submodule.smul_mem ((f06CapIdeal cap : Ideal (MvPolynomial (Fin n) K)).restrictScalars K)
      (c i) (hv i)
  · intro hv i
    have hi : a i ∈ U := by
      apply (hspan (a i)).mpr
      refine ⟨Pi.single i 1, ?_⟩
      funext j
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        simp [Pi.single_eq_of_ne hbi]
      · simp
    exact hv ⟨a i, hi⟩

/-- Polynomial matrix in the free coordinates of a Grassmann chart;
its indices were fixed before any specialization. -/
@[expose] public noncomputable def f06GrassmannAnnihilatorMatrix (cap : F06Exponent n) (u : Nat)
    (S : Finset (Fin n)) : Matrix (S × F06LayerIndex cap (u + 1)) (F06LayerIndex cap u)
      (MvPolynomial (S × (Sᶜ : Finset (Fin n))) K) :=
  f06LinearAnnihilatorMatrix cap u (f06GrassmannVector S MvPolynomial.X)

public theorem f06GrassmannAnnihilatorMatrix_eval (cap : F06Exponent n) (u : Nat)
    (S : Finset (Fin n)) (z : S × (Sᶜ : Finset (Fin n)) → K) :
    (f06GrassmannAnnihilatorMatrix cap u S).map (MvPolynomial.eval z) =
      f06LinearAnnihilatorMatrix cap u (f06GrassmannVector S z) := by
  rw [f06GrassmannAnnihilatorMatrix, f06LinearAnnihilatorMatrix_map]
  congr 1
  funext i j
  by_cases hj : j ∈ S
  · simp only [f06GrassmannVector, dite_eq_left hj]
    simp only [Pi.single_apply, apply_ite (MvPolynomial.eval z), map_zero, map_one]
  · simp [f06GrassmannVector, hj]

/-- Every actual annihilator in §22 is recovered as a specialization of
one of these finitely indexed polynomial matrices. -/
public theorem f06GrassmannAnnihilatorMatrix_covers (cap : F06Exponent n) (u : Nat)
    (U : Submodule K (Fin n → K)) :
    ∃ (S : Finset (Fin n)) (z : S × (Sᶜ : Finset (Fin n)) → K),
      S.card = Module.finrank K U ∧
      LinearMap.ker (((f06GrassmannAnnihilatorMatrix cap u S).map (MvPolynomial.eval z)).mulVecLin) =
        f06LinearAnnihilator cap u U := by
  obtain ⟨S, z, hcard, hspan⟩ := f06GrassmannChart_covers U
  refine ⟨S, z, hcard, ?_⟩
  rw [f06GrassmannAnnihilatorMatrix_eval]
  exact f06LinearAnnihilatorMatrix_ker_eq cap u U (f06GrassmannVector S z) hspan

/-- Each nonzero annihilator vector is represented up to scale by a chart
whose discrete choices are a Grassmann pivot set, a free-coordinate set,
a normalizing coordinate and pivot rows. The parameter count uses the
dimension of the actual annihilator, not that of the ambient degree layer. -/
public theorem f06GrassmannProjectiveAnnihilator_covers (cap : F06Exponent n) (u h : Nat)
    (U : Submodule K (Fin n → K)) (e : Fin h ≃ F06LayerIndex cap u)
    (v : f06LinearAnnihilator cap u U) (hv : v ≠ 0) :
    ∃ (S : Finset (Fin n)) (F : Finset (Fin h)) (p : F)
      (r : (Fᶜ : Finset (Fin h)) ↪ S × F06LayerIndex cap (u + 1))
      (c : K) (y : F06ProjectiveParameters (S × (Sᶜ : Finset (Fin n))) p → K),
      c ≠ 0 ∧ S.card = Module.finrank K U ∧
      Fintype.card (F06ProjectiveParameters (S × (Sᶜ : Finset (Fin n))) p) =
        S.card * (n - S.card) + (Module.finrank K (f06LinearAnnihilator cap u U) - 1) ∧
      let P := f06ProjectiveKernelFormula
        ((f06GrassmannAnnihilatorMatrix cap u S).submatrix id e) F p r
      MvPolynomial.eval y P.1 ≠ 0 ∧
        (fun j => c * v.val (e j)) = fun j => MvPolynomial.eval y (P.2 j) / MvPolynomial.eval y P.1 := by
  classical
  obtain ⟨S, z, hS, hker⟩ := f06GrassmannAnnihilatorMatrix_covers cap u U
  let M := f06GrassmannAnnihilatorMatrix (K := K) cap u S
  let M' := M.submatrix id e
  let E := LinearEquiv.funCongrLeft K K e
  let W := f06LinearAnnihilator cap u U
  let T := LinearMap.ker ((M'.map (MvPolynomial.eval z)).mulVecLin)
  have hT : T = W.map (E : (_ → K) →ₗ[K] (Fin h → K)) := by
    have heq : M'.map (MvPolynomial.eval z) = (M.map (MvPolynomial.eval z)).submatrix id e := rfl
    rw [show T = LinearMap.ker (M'.map (MvPolynomial.eval z)).mulVecLin from rfl, heq,
      Matrix.mulVecLin_submatrix]
    ext a
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · intro ha
      refine ⟨E.symm a, ?_, E.apply_symm_apply a⟩
      change E.symm a ∈ f06LinearAnnihilator cap u U
      rw [← hker, LinearMap.mem_ker]
      exact ha
    · rintro ⟨b, hb, rfl⟩
      change b ∈ f06LinearAnnihilator cap u U at hb
      rw [← hker, LinearMap.mem_ker] at hb
      exact (show _ = (M.map (MvPolynomial.eval z)).mulVecLin b from by
        change (M.map (MvPolynomial.eval z)).mulVecLin (E.symm (E b)) = _
        rw [E.symm_apply_apply]).trans hb
  let w : T := ⟨E v.val, hT.symm ▸ Submodule.mem_map.mpr ⟨v.val, v.property, rfl⟩⟩
  have hw : w ≠ 0 := by
    intro hz
    apply hv
    apply Subtype.ext
    apply E.injective
    exact (congrArg Subtype.val hz).trans (map_zero E).symm
  obtain ⟨F, p, r, c, y, hc, hcount, _, hp, hcoord⟩ := f06ProjectiveKernelFormula_covers M' z w hw
  refine ⟨S, F, p, r, c, y, hc, hS, ?_, hp, hcoord⟩
  rw [hcount, f06GrassmannParameterCount, show Module.finrank K T = Module.finrank K W from
    hT ▸ E.finrank_map_eq W]

end PublicationFormalization.H1053
