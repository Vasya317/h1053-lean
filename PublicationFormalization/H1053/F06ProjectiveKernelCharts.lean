module

public import PublicationFormalization.H1053.F06RationalIncidence
public import PublicationFormalization.H1053.F06KernelPivotMinor
import Mathlib.Algebra.MvPolynomial.Rename

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {K ρ σ : Type*} [Field K] {n : Nat}

public abbrev F06ProjectiveParameters (σ : Type*) {F : Finset (Fin n)} (p : F) :=
  σ ⊕ {j : F // j ≠ p}

public noncomputable def f06ProjectiveFreePolynomial (F : Finset (Fin n)) (p j : F) :
    MvPolynomial (F06ProjectiveParameters σ p) K :=
  if h : j = p then 1 else MvPolynomial.X (Sum.inr ⟨j, h⟩)

public noncomputable def f06ProjectivePivotBlock (M : Matrix ρ (Fin n) (MvPolynomial σ K))
    (F : Finset (Fin n)) (p : F) (r : (Fᶜ : Finset (Fin n)) → ρ) :
    Matrix (Fᶜ : Finset (Fin n)) (Fᶜ : Finset (Fin n))
      (MvPolynomial (F06ProjectiveParameters σ p) K) :=
  fun i j => MvPolynomial.rename Sum.inl (M (r i) j.val)

public noncomputable def f06ProjectivePivotRhs (M : Matrix ρ (Fin n) (MvPolynomial σ K))
    (F : Finset (Fin n)) (p : F) (r : (Fᶜ : Finset (Fin n)) → ρ) :
    (Fᶜ : Finset (Fin n)) → MvPolynomial (F06ProjectiveParameters σ p) K :=
  fun i => - ∑ j : F, MvPolynomial.rename Sum.inl (M (r i) j.val) * f06ProjectiveFreePolynomial F p j

/-- Each discrete choice of free coordinates, normalizer and pivot rows
gives one common determinant and one polynomial numerator per coordinate. -/
@[expose] public noncomputable def f06ProjectiveKernelFormula
    (M : Matrix ρ (Fin n) (MvPolynomial σ K)) (F : Finset (Fin n)) (p : F)
    (r : (Fᶜ : Finset (Fin n)) → ρ) :
    MvPolynomial (F06ProjectiveParameters σ p) K ×
      (Fin n → MvPolynomial (F06ProjectiveParameters σ p) K) := by
  classical
  let A := f06ProjectivePivotBlock M F p r
  let b := f06ProjectivePivotRhs M F p r
  exact ⟨A.det, fun j => if h : j ∈ F then f06ProjectiveFreePolynomial F p ⟨j, h⟩ * A.det
    else A.adjugate.mulVec b ⟨j, Finset.mem_compl.mpr h⟩⟩

/-- Extension of coefficients commutes with the exact chart denominator
and all its numerators. The pivots and parameter set stay unchanged. -/
public theorem f06ProjectiveKernelFormula_map {L : Type*} [Field L] (f : K →+* L)
    (M : Matrix ρ (Fin n) (MvPolynomial σ K)) (F : Finset (Fin n)) (p : F)
    (r : (Fᶜ : Finset (Fin n)) → ρ) :
    let U := f06ProjectiveKernelFormula M F p r
    let V := f06ProjectiveKernelFormula (M.map (MvPolynomial.map f)) F p r
    V.1 = MvPolynomial.map f U.1 ∧ ∀ j, V.2 j = MvPolynomial.map f (U.2 j) := by
  classical
  dsimp only
  let g := MvPolynomial.map (σ := F06ProjectiveParameters σ p) f
  let M' := M.map (MvPolynomial.map f)
  let A := f06ProjectivePivotBlock M F p r
  let A' := f06ProjectivePivotBlock M' F p r
  let b := f06ProjectivePivotRhs M F p r
  let b' := f06ProjectivePivotRhs M' F p r
  have hfree (j : F) : g (f06ProjectiveFreePolynomial F p j) =
      (f06ProjectiveFreePolynomial F p j : MvPolynomial (F06ProjectiveParameters σ p) L) := by
    by_cases h : j = p <;> simp [g, f06ProjectiveFreePolynomial, h]
  have hA : A.map g = A' := by
    apply Matrix.ext
    intro i j
    exact MvPolynomial.map_rename f Sum.inl (M (r i) j.val)
  have hb : g ∘ b = b' := by
    funext i
    simp only [Function.comp_apply, b, b', f06ProjectivePivotRhs, map_neg, map_sum, map_mul, hfree]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show g (MvPolynomial.rename Sum.inl (M (r i) j.val)) =
      MvPolynomial.rename Sum.inl (M' (r i) j.val) from MvPolynomial.map_rename f Sum.inl _]
  have hdet : g A.det = A'.det := (RingHom.map_det g A).trans (congrArg Matrix.det hA)
  have hadj : A.adjugate.map g = A'.adjugate :=
    (RingHom.map_adjugate g A).trans (congrArg Matrix.adjugate hA)
  refine ⟨hdet.symm, fun j => ?_⟩
  by_cases hj : j ∈ F
  · change (if h : j ∈ F then f06ProjectiveFreePolynomial F p ⟨j,h⟩ * A'.det
      else A'.adjugate.mulVec b' ⟨j, Finset.mem_compl.mpr h⟩) =
      g (if h : j ∈ F then f06ProjectiveFreePolynomial F p ⟨j,h⟩ * A.det
        else A.adjugate.mulVec b ⟨j, Finset.mem_compl.mpr h⟩)
    rw [dite_eq_left hj, dite_eq_left hj, map_mul, hfree, hdet]
  · change (if h : j ∈ F then f06ProjectiveFreePolynomial F p ⟨j,h⟩ * A'.det
      else A'.adjugate.mulVec b' ⟨j, Finset.mem_compl.mpr h⟩) =
      g (if h : j ∈ F then f06ProjectiveFreePolynomial F p ⟨j,h⟩ * A.det
        else A.adjugate.mulVec b ⟨j, Finset.mem_compl.mpr h⟩)
    rw [dite_eq_right hj, dite_eq_right hj, RingHom.map_mulVec, hadj, hb]

#print axioms f06ProjectiveKernelFormula_map

/-- Specialized kernel vectors satisfying the projective normalization
and lying in the indicated minor's open set are recovered exactly. -/
public theorem f06ProjectiveKernelFormula_eval
    (M : Matrix ρ (Fin n) (MvPolynomial σ K)) (F : Finset (Fin n)) (p : F)
    (r : (Fᶜ : Finset (Fin n)) → ρ) (x : σ → K) (v : Fin n → K)
    (hv : (M.map (MvPolynomial.eval x)).mulVec v = 0) (hp : v p.val = 1)
    (hminor : ((M.map (MvPolynomial.eval x)).submatrix r Subtype.val).det ≠ 0) :
    let y : F06ProjectiveParameters σ p → K := Sum.elim x (fun j => v j.val.val)
    let P := f06ProjectiveKernelFormula M F p r
    MvPolynomial.eval y P.1 ≠ 0 ∧
      v = fun j => MvPolynomial.eval y (P.2 j) / MvPolynomial.eval y P.1 := by
  classical
  let y : F06ProjectiveParameters σ p → K := Sum.elim x (fun j => v j.val.val)
  let A := f06ProjectivePivotBlock M F p r
  let b := f06ProjectivePivotRhs M F p r
  have hfree (j : F) : MvPolynomial.eval y (f06ProjectiveFreePolynomial F p j) = v j.val := by
    by_cases h : j = p
    · subst j
      simp [f06ProjectiveFreePolynomial, hp]
    · rw [f06ProjectiveFreePolynomial, dite_eq_right h, MvPolynomial.eval_X]
      rfl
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
      simp only [b, f06ProjectivePivotRhs, map_neg, map_sum, map_mul, MvPolynomial.eval_rename, hfree, f, y,
        Sum.elim_comp_inl]
    rw [hb]
    exact eq_neg_of_add_eq_zero_right hs
  refine ⟨hd, ?_⟩
  funext j
  change v j = MvPolynomial.eval y (if h : j ∈ F then
    f06ProjectiveFreePolynomial F p ⟨j, h⟩ * A.det
    else A.adjugate.mulVec b ⟨j, Finset.mem_compl.mpr h⟩) / MvPolynomial.eval y A.det
  by_cases hj : j ∈ F
  · rw [dite_eq_left hj, map_mul, hfree, mul_div_cancel_right₀ _ hd]
  · rw [dite_eq_right hj]
    exact f06LinearPivotChartCoordinates A b y (fun j => v j.val) hd hsolve
      ⟨j, Finset.mem_compl.mpr hj⟩

/-- Every nonzero kernel vector, up to nonzero scalar, is given by one
of the formulas indexed by the finite choices of F, p and r. The number
of free parameters is the old parameter count plus the corank minus one. -/
public theorem f06ProjectiveKernelFormula_covers [Fintype ρ] [Fintype σ]
    (M : Matrix ρ (Fin n) (MvPolynomial σ K)) (x : σ → K)
    (v : LinearMap.ker (M.map (MvPolynomial.eval x)).mulVecLin) (hv : v ≠ 0) :
    ∃ (F : Finset (Fin n)) (p : F) (r : (Fᶜ : Finset (Fin n)) ↪ ρ)
      (c : K) (y : F06ProjectiveParameters σ p → K),
      c ≠ 0 ∧ Fintype.card (F06ProjectiveParameters σ p) =
        Fintype.card σ + (Module.finrank K (LinearMap.ker (M.map (MvPolynomial.eval x)).mulVecLin) - 1) ∧
      (∀ i, y (Sum.inl i) = x i) ∧
      let P := f06ProjectiveKernelFormula M F p r
      MvPolynomial.eval y P.1 ≠ 0 ∧
        (c • v.val) = fun j => MvPolynomial.eval y (P.2 j) / MvPolynomial.eval y P.1 := by
  classical
  let A := M.map (MvPolynomial.eval x)
  let W := LinearMap.ker A.mulVecLin
  let F := f06LinearPivotSet W
  obtain ⟨p, c, _, hc, hp, _, hcard⟩ := f06LinearPivotProjective_normalize W v hv
  obtain ⟨r, hminor⟩ := f06KernelPivotMinorFintype A
  let w : W := c • v
  have hw : A.mulVec w.val = 0 := LinearMap.mem_ker.mp w.property
  let y : F06ProjectiveParameters σ p → K := Sum.elim x (fun j => w.val j.val.val)
  refine ⟨F, p, r, c, y, hc, ?_, fun _ => rfl, ?_⟩
  · rw [Fintype.card_sum, hcard]
  · exact f06ProjectiveKernelFormula_eval M F p r x w.val hw hp hminor

end PublicationFormalization.H1053
