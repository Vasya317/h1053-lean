module

public import PublicationFormalization.H1053.F06ProjectiveKernelCharts
import Mathlib.Algebra.MvPolynomial.Rename

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {K ρ σ : Type*} [Field K] {n : Nat}

public noncomputable def f06AffinePivotBlock (M : Matrix ρ (Fin n) (MvPolynomial σ K))
    (F : Finset (Fin n)) (r : (Fᶜ : Finset (Fin n)) → ρ) :
    Matrix (Fᶜ : Finset (Fin n)) (Fᶜ : Finset (Fin n)) (MvPolynomial (σ ⊕ F) K) :=
  fun i j => MvPolynomial.rename Sum.inl (M (r i) j.val)

public noncomputable def f06AffinePivotRhs (M : Matrix ρ (Fin n) (MvPolynomial σ K))
    (F : Finset (Fin n)) (r : (Fᶜ : Finset (Fin n)) → ρ) :
    (Fᶜ : Finset (Fin n)) → MvPolynomial (σ ⊕ F) K :=
  fun i => - ∑ j : F, MvPolynomial.rename Sum.inl (M (r i) j.val) * MvPolynomial.X (Sum.inr j)

/-- Affine solutions use all free coordinates, including when the target
solution is zero. Only the earlier projective witness loses one parameter. -/
@[expose] public noncomputable def f06AffineKernelFormula
    (M : Matrix ρ (Fin n) (MvPolynomial σ K)) (F : Finset (Fin n))
    (r : (Fᶜ : Finset (Fin n)) → ρ) :
    MvPolynomial (σ ⊕ F) K × (Fin n → MvPolynomial (σ ⊕ F) K) := by
  classical
  let A := f06AffinePivotBlock M F r
  let b := f06AffinePivotRhs M F r
  exact ⟨A.det, fun j => if h : j ∈ F then MvPolynomial.X (R := K) (Sum.inr ⟨j, h⟩ : σ ⊕ F) * A.det
    else A.adjugate.mulVec b ⟨j, Finset.mem_compl.mpr h⟩⟩

public theorem f06AffineKernelFormula_eval (M : Matrix ρ (Fin n) (MvPolynomial σ K))
    (F : Finset (Fin n)) (r : (Fᶜ : Finset (Fin n)) → ρ) (x : σ → K) (v : Fin n → K)
    (hv : (M.map (MvPolynomial.eval x)).mulVec v = 0)
    (hminor : ((M.map (MvPolynomial.eval x)).submatrix r Subtype.val).det ≠ 0) :
    let y : σ ⊕ F → K := Sum.elim x (fun j => v j.val)
    let P := f06AffineKernelFormula M F r
    MvPolynomial.eval y P.1 ≠ 0 ∧
      v = fun j => MvPolynomial.eval y (P.2 j) / MvPolynomial.eval y P.1 := by
  classical
  let y : σ ⊕ F → K := Sum.elim x (fun j => v j.val)
  let A := f06AffinePivotBlock M F r
  let b := f06AffinePivotRhs M F r
  have hA : A.map (MvPolynomial.eval y) = (M.map (MvPolynomial.eval x)).submatrix r Subtype.val := by
    ext i j
    change MvPolynomial.eval y (MvPolynomial.rename Sum.inl (M (r i) j.val)) =
      MvPolynomial.eval x (M (r i) j.val)
    rw [MvPolynomial.eval_rename]
    rfl
  have hd : MvPolynomial.eval y A.det ≠ 0 := by
    rw [(MvPolynomial.eval y).map_det]
    change (A.map (MvPolynomial.eval y)).det ≠ 0
    rw [hA]
    exact hminor
  have hsolve : (A.map (MvPolynomial.eval y)).mulVec (fun j => v j.val) =
      fun i => MvPolynomial.eval y (b i) := by
    funext i
    rw [hA]
    let f := fun j => MvPolynomial.eval x (M (r i) j) * v j
    have hz : ∑ j : Fin n, f j = 0 := congrFun hv (r i)
    have hs : (∑ j : F, f j.val) + (∑ j : (Fᶜ : Finset (Fin n)), f j.val) = 0 := by
      simpa only [Finset.sum_coe_sort, Finset.sum_add_sum_compl] using hz
    change (∑ j : (Fᶜ : Finset (Fin n)), f j.val) = MvPolynomial.eval y (b i)
    have hb : MvPolynomial.eval y (b i) = - ∑ j : F, f j.val := by
      simp only [b, f06AffinePivotRhs, map_neg, map_sum, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X, f, y,
        Sum.elim_comp_inl, Sum.elim_inr]
    rw [hb]
    exact eq_neg_of_add_eq_zero_right hs
  have hden : (f06AffineKernelFormula M F r).1 = A.det := rfl
  dsimp only
  rw [hden]
  refine ⟨hd, ?_⟩
  funext j
  have hnum : (f06AffineKernelFormula M F r).2 j = (if h : j ∈ F then
      MvPolynomial.X (R := K) (Sum.inr ⟨j, h⟩ : σ ⊕ F) * A.det
      else A.adjugate.mulVec b ⟨j, Finset.mem_compl.mpr h⟩) := rfl
  rw [hnum]
  by_cases hj : j ∈ F
  · rw [dite_eq_left hj, map_mul, MvPolynomial.eval_X, mul_div_cancel_right₀ _ hd]
    rfl
  · rw [dite_eq_right hj]
    exact f06LinearPivotChartCoordinates A b y (fun j => v j.val) hd hsolve
      ⟨j, Finset.mem_compl.mpr hj⟩

public theorem f06AffineKernelFormula_covers [Fintype ρ]
    (M : Matrix ρ (Fin n) (MvPolynomial σ K)) (x : σ → K) (v : Fin n → K)
    (hv : (M.map (MvPolynomial.eval x)).mulVec v = 0) :
    ∃ (F : Finset (Fin n)) (r : (Fᶜ : Finset (Fin n)) ↪ ρ) (y : σ ⊕ F → K),
      F.card = Module.finrank K (LinearMap.ker (M.map (MvPolynomial.eval x)).mulVecLin) ∧
      let P := f06AffineKernelFormula M F r
      MvPolynomial.eval y P.1 ≠ 0 ∧ v = fun j => MvPolynomial.eval y (P.2 j) / MvPolynomial.eval y P.1 := by
  let A := M.map (MvPolynomial.eval x)
  let W := LinearMap.ker A.mulVecLin
  let F := f06LinearPivotSet W
  obtain ⟨r, hminor⟩ := f06KernelPivotMinorFintype A
  exact ⟨F, r, Sum.elim x (fun j => v j.val), f06LinearPivotSet_card W,
    f06AffineKernelFormula_eval M F r x v hv hminor⟩

/-- Reindex the parameter variables, so the finite-union theorem can be
applied without introducing extra parameters. -/
@[expose] public noncomputable def f06FiniteParameterChart [Fintype σ]
    (hn : Fintype.card σ < n) (d : MvPolynomial σ K) (hd : d ≠ 0)
    (q : Fin n → MvPolynomial σ K) : F06RationalChart K n := by
  let e := Fintype.equivFin σ
  refine ⟨Fintype.card σ, hn, MvPolynomial.rename e d, ?_, fun i => MvPolynomial.rename e (q i)⟩
  intro he
  exact hd (MvPolynomial.rename_injective _ e.injective (he.trans (map_zero _).symm))

public theorem f06FiniteParameterChart_mem [Fintype σ]
    (hn : Fintype.card σ < n) (d : MvPolynomial σ K) (hd : d ≠ 0)
    (q : Fin n → MvPolynomial σ K) (y : σ → K) (hy : MvPolynomial.eval y d ≠ 0) :
    (fun i => MvPolynomial.eval y (q i) / MvPolynomial.eval y d) ∈
      (f06FiniteParameterChart hn d hd q).regularImage := by
  let e := Fintype.equivFin σ
  have hc : (y ∘ e.symm) ∘ e = y := by
    funext i
    exact congrArg y (e.symm_apply_apply i)
  have h (P : MvPolynomial σ K) :
      MvPolynomial.eval (y ∘ e.symm) (MvPolynomial.rename e P) = MvPolynomial.eval y P := by
    rw [MvPolynomial.eval_rename, hc]
  refine ⟨y ∘ e.symm, ?_, ?_⟩
  · exact fun hz => hy ((h d).symm.trans hz)
  · funext i
    change _ = MvPolynomial.eval (y ∘ e.symm) (MvPolynomial.rename e (q i)) /
      MvPolynomial.eval (y ∘ e.symm) (MvPolynomial.rename e d)
    rw [h, h]

/-- Finite families of polynomial systems: if the rank at a specialization
strictly exceeds the number of parameters describing that specialization,
the corresponding kernels can all be excluded by a single nonzero
polynomial. Low-rank specializations are not counted by this theorem. -/
public theorem f06FinitePolynomialKernelsAvoided {ι : Type*} [Finite ι] [Infinite K]
    {σ ρ : ι → Type*} [∀ i, Fintype (σ i)] [∀ i, Fintype (ρ i)]
    (M : ∀ i, Matrix (ρ i) (Fin n) (MvPolynomial (σ i) K)) :
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ (∃ v, MvPolynomial.eval v P ≠ 0) ∧
      ∀ v, MvPolynomial.eval v P ≠ 0 → ∀ i (x : σ i → K),
        Fintype.card (σ i) < (M i |>.map (MvPolynomial.eval x)).rank →
          (M i |>.map (MvPolynomial.eval x)).mulVec v ≠ 0 := by
  classical
  let I := Σ i : ι, Σ F : Finset (Fin n), (Fᶜ : Finset (Fin n)) ↪ ρ i
  let d (i : I) := (f06AffineKernelFormula (M i.1) i.2.1 i.2.2).1
  let q (i : I) := (f06AffineKernelFormula (M i.1) i.2.1 i.2.2).2
  let J := {i : I // Fintype.card (σ i.1) + i.2.1.card < n ∧ d i ≠ 0}
  let _ : Fintype J := Fintype.ofFinite J
  have hs (i : J) : Fintype.card (σ i.val.1 ⊕ (i.val.2.1 : Type)) < n := by
    rw [Fintype.card_sum, Fintype.card_coe]
    exact i.property.1
  let chart : J → F06RationalChart K n := fun i =>
    f06FiniteParameterChart (hs i) (d i.val) i.property.2 (q i.val)
  obtain ⟨P, hP, hn, havoid⟩ := f06FiniteRationalChartsAvoided Finset.univ chart
  refine ⟨P, hP, hn, fun v hv i x hr hz => ?_⟩
  obtain ⟨F, r, y, hcard, hd, hcoords⟩ := f06AffineKernelFormula_covers (M i) x v hz
  let k : I := ⟨i, F, r⟩
  have hn' : Fintype.card (σ i) + F.card < n := by
    have h := ((M i).map (MvPolynomial.eval x)).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hcard] at h
    omega
  let j : J := ⟨k, hn', fun hh => hd (by simp [d, k, hh])⟩
  apply havoid v hv j (Finset.mem_univ _)
  exact hcoords ▸ f06FiniteParameterChart_mem (hs j) (d k) j.property.2 (q k) y hd

end PublicationFormalization.H1053
