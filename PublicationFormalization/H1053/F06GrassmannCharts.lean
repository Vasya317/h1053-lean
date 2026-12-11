module

public import PublicationFormalization.H1053.F06LinearAnnihilatorPivot
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Sort

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K] {n : Nat}

/-- Leading coordinates are free coordinates, not simply an injective
projection. Inverting this map gives a normalized basis. -/
@[expose] public noncomputable def f06LinearPivotEquiv (U : Submodule K (Fin n → K)) :
    U ≃ₗ[K] (f06LinearPivotSet U → K) := by
  have hd : Module.finrank K U = Module.finrank K (f06LinearPivotSet U → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, f06LinearPivotSet_card]
  exact LinearEquiv.ofBijective (f06LinearPivotRestriction U)
    ⟨f06LinearPivotRestriction_injective U,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
        (f06LinearPivotRestriction_injective U)⟩

/-- Off-pivot coordinates of a normalized subspace basis are the
unconstrained coordinates of its Grassmann chart. -/
public theorem f06GrassmannParameterCount (S : Finset (Fin n)) :
    Fintype.card (S × (Sᶜ : Finset (Fin n))) = S.card * (n - S.card) := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

/-- The normalized chart is an identity block on S, with one independent
entry for each ordered pair (pivot, non-pivot) off S. -/
@[expose] public def f06GrassmannVector {R : Type*} [Semiring R] (S : Finset (Fin n))
    (z : S × (Sᶜ : Finset (Fin n)) → R) (i : S) (j : Fin n) : R :=
  if hj : j ∈ S then (Pi.single i (1 : R) : S → R) ⟨j, hj⟩
  else z (i, ⟨j, Finset.mem_compl.mpr hj⟩)

public theorem f06GrassmannVector_on_pivots (S : Finset (Fin n))
    (z : S × (Sᶜ : Finset (Fin n)) → K) (i j : S) :
    f06GrassmannVector S z i j.val = (Pi.single i (1 : K) : S → K) j := by
  simp [f06GrassmannVector, j.property]

/-- Every subspace is the image of one of these finitely indexed charts:
the subset S is discrete chart data. The entire vector, including all
off-pivot coordinates, is recovered from its coordinates on S. -/
public theorem f06GrassmannChart_covers (U : Submodule K (Fin n → K)) :
    ∃ (S : Finset (Fin n)) (z : S × (Sᶜ : Finset (Fin n)) → K),
      S.card = Module.finrank K U ∧
      ∀ v : Fin n → K, v ∈ U ↔ ∃ a : S → K, v = fun j => ∑ i : S,
        a i * f06GrassmannVector S z i j := by
  classical
  let S := f06LinearPivotSet U
  let e := f06LinearPivotEquiv U
  let b (i : S) : U := e.symm (Pi.single i 1)
  let z (ij : S × (Sᶜ : Finset (Fin n))) : K := (b ij.1).val ij.2.val
  have hcoord (i j : S) : (b i).val j.val = (Pi.single i (1 : K) : S → K) j := by
    exact congrFun (e.apply_symm_apply (Pi.single i 1)) j
  have hvector (i : S) (j : Fin n) : f06GrassmannVector S z i j = (b i).val j := by
    by_cases hj : j ∈ S
    · exact (f06GrassmannVector_on_pivots S z i ⟨j, hj⟩).trans (hcoord i ⟨j, hj⟩).symm
    · simp only [f06GrassmannVector, dite_eq_right hj, z]
  have hpoint (a : S → K) : ∑ i : S, a i • b i = e.symm a := by
    apply e.injective
    rw [map_sum, e.apply_symm_apply]
    ext j
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, e.apply_symm_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  have hexpand (a : S → K) : (fun j => ∑ i : S, a i * f06GrassmannVector S z i j) =
      (e.symm a).val := by
    funext j
    rw [← hpoint]
    change ∑ i : S, a i * f06GrassmannVector S z i j =
      ((U.subtype : U →ₗ[K] (Fin n → K)) (∑ i : S, a i • b i)) j
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvector]
    rfl
  refine ⟨S, z, f06LinearPivotSet_card U, fun v => ⟨?_, ?_⟩⟩
  · intro hv
    exact ⟨e ⟨v, hv⟩, by rw [hexpand, e.symm_apply_apply]⟩
  · rintro ⟨a, rfl⟩
    rw [hexpand]
    exact (e.symm a).property

/-- A nonzero kernel or other subspace vector has a nonzero free
coordinate. Normalizing that coordinate leaves exactly dim(U)-1 free
coordinates. The eliminated coordinate becomes the constant 1. -/
public theorem f06LinearPivotProjective_normalize (U : Submodule K (Fin n → K))
    (v : U) (hv : v ≠ 0) :
    ∃ (i : f06LinearPivotSet U) (c : K) (a : {j : f06LinearPivotSet U // j ≠ i} → K),
      c ≠ 0 ∧ c * v.val i.val = 1 ∧
      (f06LinearPivotRestriction U) (c • v) =
        (fun j => if h : j = i then 1 else a ⟨j, h⟩) ∧
      Fintype.card {j : f06LinearPivotSet U // j ≠ i} = Module.finrank K U - 1 := by
  classical
  have hnonzero : ∃ i : f06LinearPivotSet U, v.val i.val ≠ 0 := by
    by_contra h
    apply hv
    apply f06LinearPivotRestriction_injective U
    funext i
    change v.val i.val = 0
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hnonzero
  let a (j : {j : f06LinearPivotSet U // j ≠ i}) := (v.val i.val)⁻¹ * v.val j.val.val
  refine ⟨i, (v.val i.val)⁻¹, a, inv_ne_zero hi, inv_mul_cancel₀ hi, ?_, ?_⟩
  · funext j
    change (v.val i.val)⁻¹ * v.val j.val = _
    by_cases hj : j = i
    · subst j
      rw [dite_eq_left rfl, inv_mul_cancel₀ hi]
    · rw [dite_eq_right hj]
  · rw [Fintype.card_subtype_compl (p := fun j : f06LinearPivotSet U => j = i),
      Fintype.card_subtype_eq, Fintype.card_coe, f06LinearPivotSet_card]

end PublicationFormalization.H1053
