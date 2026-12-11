module

public import PublicationFormalization.H1053.F06GrassmannCharts
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K] {n m : Nat}

private noncomputable def extendColumns (C : Finset (Fin n)) :
    (C → K) →ₗ[K] (Fin n → K) := by
  classical
  exact ∑ j : C, (LinearMap.proj j : (C → K) →ₗ[K] K).smulRight
    (Pi.single j.val (1 : K))

private theorem extendColumns_apply (C : Finset (Fin n)) (v : C → K) (i : Fin n) :
    extendColumns C v i = if h : i ∈ C then v ⟨i, h⟩ else 0 := by
  classical
  simp only [extendColumns, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split
  · rename_i hi
    rw [Finset.sum_eq_single (⟨i, hi⟩ : C)]
    · simp
    · intro j _ hj
      have h : i ≠ j.val := fun e => hj (Subtype.ext e.symm)
      simp [Pi.single_eq_of_ne h]
    · simp
  · rename_i hi
    apply Finset.sum_eq_zero
    intro j _
    have h : i ≠ j.val := fun e => hi (e.symm ▸ j.property)
    simp [Pi.single_eq_of_ne h]

private theorem mulVec_extendColumns (M : Matrix (Fin m) (Fin n) K)
    (C : Finset (Fin n)) (v : C → K) (i : Fin m) :
    M.mulVecLin (extendColumns C v) i = ∑ j : C, M i j.val * v j := by
  classical
  simp only [extendColumns, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, mul_comm]

/-- The complement of the free coordinates of a kernel gives independent
columns. One can select the same number of rows to obtain a nonzero minor.
Both choices are finite discrete data, independent of the field size. -/
public theorem f06KernelPivotMinor (M : Matrix (Fin m) (Fin n) K) :
    let F := f06LinearPivotSet (LinearMap.ker M.mulVecLin)
    let C : Finset (Fin n) := Fᶜ
    ∃ r : C ↪ Fin m, (M.submatrix r Subtype.val).det ≠ 0 := by
  classical
  let W := LinearMap.ker M.mulVecLin
  let F := f06LinearPivotSet W
  let C : Finset (Fin n) := Fᶜ
  let A := M.mulVecLin.comp (extendColumns C)
  have hA : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro a ha
    have hv : extendColumns C a ∈ W := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp ha)
    let v : W := ⟨extendColumns C a, hv⟩
    have hp : f06LinearPivotRestriction W v = 0 := by
      funext i
      have hi : i.val ∉ C := by simp [C]
      change extendColumns C a i.val = 0
      rw [extendColumns_apply, dite_eq_right hi]
    have hz : v = 0 := f06LinearPivotRestriction_injective W (hp.trans (map_zero _).symm)
    rw [Submodule.mem_bot]
    funext j
    have hj := congrArg (fun x : W => x.val j.val) hz
    change extendColumns C a j.val = 0 at hj
    rw [extendColumns_apply, dite_eq_left j.property] at hj
    exact hj
  let U := LinearMap.range A
  let S := f06LinearPivotSet U
  have hcard : S.card = C.card := by
    rw [f06LinearPivotSet_card, LinearMap.finrank_range_of_inj hA,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  let e : C ≃ S := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let r : C ↪ Fin m := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨r, ?_⟩
  intro hz
  obtain ⟨a, ha, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let v : U := ⟨A a, LinearMap.mem_range_self A a⟩
  have hp : f06LinearPivotRestriction U v = 0 := by
    funext i
    change M.mulVecLin (extendColumns C a) i.val = 0
    rw [mulVec_extendColumns]
    have hh := congrFun hm (e.symm i)
    change (∑ j : C, M ((e (e.symm i)).val) j.val * a j) = 0 at hh
    simpa only [e.apply_symm_apply] using hh
  have hzero : v = 0 := f06LinearPivotRestriction_injective U (hp.trans (map_zero _).symm)
  apply ha
  apply hA
  exact (congrArg Subtype.val hzero).trans (map_zero A).symm

/-- Relabeling a finite row set by Fin does not change the kernel; the
selected minor thus uses genuine rows from the original row set. -/
public theorem f06KernelPivotMinorFintype {ρ : Type*} [Fintype ρ]
    (A : Matrix ρ (Fin n) K) :
    let F := f06LinearPivotSet (LinearMap.ker A.mulVecLin)
    ∃ r : (Fᶜ : Finset (Fin n)) ↪ ρ, (A.submatrix r Subtype.val).det ≠ 0 := by
  classical
  let W := LinearMap.ker A.mulVecLin
  let F := f06LinearPivotSet W
  let e := Fintype.equivFin ρ
  let B := A.submatrix e.symm (id : Fin n → Fin n)
  have hker : LinearMap.ker B.mulVecLin = W := by
    ext w
    simp only [W, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      funext i
      have hi := congrFun h (e i)
      simpa [B, Matrix.mulVec, dotProduct] using hi
    · intro h
      funext j
      exact congrFun h (e.symm j)
  have hex : ∃ r : (Fᶜ : Finset (Fin n)) ↪ Fin (Fintype.card ρ),
      (B.submatrix r Subtype.val).det ≠ 0 := by
    unfold F
    rw [← hker]
    exact f06KernelPivotMinor B
  obtain ⟨r, hminor⟩ := hex
  exact ⟨r.trans e.symm.toEmbedding, hminor⟩

end PublicationFormalization.H1053
