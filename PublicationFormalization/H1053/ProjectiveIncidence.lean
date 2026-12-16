module

public import PublicationFormalization.H1053.F06AffineKernelCharts

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

/-- Coefficients of a homogeneous family of linear constraints, with
rows indexed by equations and columns indexed by free coefficients. -/
@[expose] public def h1053IncidenceMatrix {K ρ ι : Type*} [Field K] [Fintype ι] {n : Nat}
    (a : ρ → Fin n → ι → K) (w : ι → K) : Matrix ρ (Fin n) K :=
  .of fun r j => ∑ t, a r j t * w t

/-- An unrestricted projective test vector has `card ι - 1` free
parameters. If its constraint rank is at least `card ι`, a single
nonempty principal open avoids all nonzero test vectors. No hypothesis
on the characteristic and no independence between different test vectors
are needed. The empty test space is also allowed. -/
public theorem h1053GenericProjectiveAvoidance {K ρ ι : Type*} [Field K] [Infinite K]
    [Fintype ρ] [Fintype ι] {n : Nat} (a : ρ → Fin n → ι → K)
    (hrank : ∀ w : ι → K, w ≠ 0 → Fintype.card ι ≤ (h1053IncidenceMatrix a w).rank) :
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ w, w ≠ 0 →
        (h1053IncidenceMatrix a w).mulVec z ≠ 0 := by
  classical
  let σ (i : ι) := {t : ι // t ≠ i}
  let _ (i : ι) : Fintype (σ i) := by dsimp [σ]; infer_instance
  let coord (i : ι) (t : ι) : MvPolynomial (σ i) K :=
    if h : t ≠ i then .X ⟨t,h⟩ else 1
  let M (i : ι) : Matrix ρ (Fin n) (MvPolynomial (σ i) K) :=
    .of fun r j => ∑ t, MvPolynomial.C (a r j t) * coord i t
  obtain ⟨P,hP,hpoint,havoid⟩ := f06FinitePolynomialKernelsAvoided M
  refine ⟨P,hP,hpoint,?_⟩
  intro z hz w hw hzero
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  let x : σ i → K := fun t => (w i)⁻¹ * w t.val
  have hcoord (t : ι) : MvPolynomial.eval x (coord i t) = (w i)⁻¹ * w t := by
    by_cases he : t ≠ i
    · simp [coord, he, x]
    · have heq : t = i := of_not_not he
      subst t
      simp [coord, hi]
  have heval : (M i).map (MvPolynomial.eval x) = (w i)⁻¹ • h1053IncidenceMatrix a w := by
    ext r j
    change MvPolynomial.eval x (∑ t, MvPolynomial.C (a r j t) * coord i t) =
      (w i)⁻¹ * ∑ t, a r j t * w t
    simp only [map_sum, map_mul, MvPolynomial.eval_C, hcoord, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ac_rfl
  have hsize : Fintype.card (σ i) < Fintype.card ι := by
    change Fintype.card {t : ι // ¬ t = i} < Fintype.card ι
    rw [Fintype.card_subtype_compl (fun t : ι => t = i)]
    simp only [Fintype.card_subtype_eq]
    let _ : Nonempty ι := ⟨i⟩
    have hc := Fintype.card_pos (α := ι)
    omega
  have hm : Fintype.card (σ i) < ((M i).map (MvPolynomial.eval x)).rank := by
    rw [heval, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_iff_ne_zero.mpr (inv_ne_zero hi))]
    exact hsize.trans_le (hrank w hw)
  apply havoid z hz i x hm
  rw [heval, Matrix.smul_mulVec, hzero]
  simp

/-- The variable-coefficient matrix of the bilinear equations. -/
@[expose] public def h1053ParameterMatrix {K ρ ι : Type*} [Field K] {n : Nat}
    (a : ρ → Fin n → ι → K) (z : Fin n → K) : Matrix ρ ι K :=
  .of fun r t => ∑ j, a r j t * z j

private theorem contract_swap {K ρ ι : Type*} [Field K] [Fintype ι] {n : Nat}
    (a : ρ → Fin n → ι → K) (z : Fin n → K) (w : ι → K) :
    (h1053ParameterMatrix a z).mulVec w = (h1053IncidenceMatrix a w).mulVec z := by
  funext r
  simp only [h1053ParameterMatrix, h1053IncidenceMatrix, Matrix.mulVec, Matrix.of_apply,
    dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ac_rfl

private theorem fullColumnsOfAvoidance {K ρ ι : Type*} [Field K] [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι K) (h : ∀ w : ι → K, w ≠ 0 → A.mulVec w ≠ 0) :
    A.rank = Fintype.card ι := by
  classical
  have hinj : Function.Injective A.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro w hw
    rw [Submodule.mem_bot]
    by_contra hne
    exact h w hne (LinearMap.mem_ker.mp hw)
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

/-- The two projective incidences from the free early-window proof:
control right-kernel vectors in the tall case and left-kernel vectors
in the wide case. In either orientation the bound yields maximum rank
on a nonempty principal open. This lemma proves the matrix mechanism,
not that the Hilbert-layer products satisfy its hypotheses. -/
public theorem h1053GenericIncidenceMaximalRank {K ρ ι : Type*} [Field K] [Infinite K]
    [Fintype ρ] [Fintype ι] {n : Nat} (a : ρ → Fin n → ι → K)
    (hcol : Fintype.card ι ≤ Fintype.card ρ → ∀ w : ι → K, w ≠ 0 →
      Fintype.card ι ≤ (h1053IncidenceMatrix a w).rank)
    (hrow : Fintype.card ρ ≤ Fintype.card ι → ∀ v : ρ → K, v ≠ 0 →
      Fintype.card ρ ≤ (h1053IncidenceMatrix (fun t j r => a r j t) v).rank) :
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 →
        (h1053ParameterMatrix a z).rank = min (Fintype.card ρ) (Fintype.card ι) := by
  classical
  by_cases h : Fintype.card ι ≤ Fintype.card ρ
  · obtain ⟨P,hP,hex,hforce⟩ := h1053GenericProjectiveAvoidance a (hcol h)
    refine ⟨P,hP,hex,fun z hz => ?_⟩
    rw [min_eq_right h]
    apply fullColumnsOfAvoidance
    intro w hw
    rw [contract_swap]
    exact hforce z hz w hw
  · have hh := (Nat.lt_of_not_ge h).le
    let a' := fun t j r => a r j t
    obtain ⟨P,hP,hex,hforce⟩ := h1053GenericProjectiveAvoidance a' (hrow hh)
    refine ⟨P,hP,hex,fun z hz => ?_⟩
    rw [min_eq_left hh, ← Matrix.rank_transpose]
    change (h1053ParameterMatrix a' z).rank = _
    apply fullColumnsOfAvoidance
    intro v hv
    rw [contract_swap]
    exact hforce z hz v hv

/-- If the low product of a nonzero dual vector and a nonzero source
vector has a nonzero coefficient against the parameter space, both
rank assumptions of the projective argument follow. This is the form
needed for graded perfect pairings in the free-window argument. -/
public theorem h1053GenericRank_of_noZeroPair {K ρ ι : Type*} [Field K] [Infinite K]
    [Fintype ρ] [Fintype ι] {n : Nat} (a : ρ → Fin n → ι → K)
    (hprod : ∀ (v : ρ → K) (w : ι → K), v ≠ 0 → w ≠ 0 →
      (h1053IncidenceMatrix a w)ᵀ.mulVec v ≠ 0) :
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 →
        (h1053ParameterMatrix a z).rank = min (Fintype.card ρ) (Fintype.card ι) := by
  apply h1053GenericIncidenceMaximalRank a
  · intro h w hw
    have hr := fullColumnsOfAvoidance (h1053IncidenceMatrix a w)ᵀ
      (fun v hv => hprod v w hv hw)
    rw [Matrix.rank_transpose] at hr
    exact h.trans_eq hr.symm
  · intro h v hv
    let A := h1053IncidenceMatrix (fun t j r => a r j t) v
    have hr : Aᵀ.rank = Fintype.card ι := by
      apply fullColumnsOfAvoidance
      intro w hw
      have he : Aᵀ.mulVec w = (h1053IncidenceMatrix a w)ᵀ.mulVec v := by
        funext j
        simp only [A, h1053IncidenceMatrix, Matrix.mulVec, Matrix.transpose_apply,
          Matrix.of_apply, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro _ _
        apply Finset.sum_congr rfl
        intro _ _
        ac_rfl
      exact he ▸ hprod v w hv hw
    rw [Matrix.rank_transpose] at hr
    exact h.trans_eq hr.symm

#print axioms h1053GenericProjectiveAvoidance
#print axioms h1053GenericIncidenceMaximalRank
#print axioms h1053GenericRank_of_noZeroPair

end PublicationFormalization.H1053
