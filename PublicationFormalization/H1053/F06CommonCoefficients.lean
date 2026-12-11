module

public import PublicationFormalization.H1053.F06HilbertSeries
public import PublicationFormalization.H1053.GenericRanks

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {n : Nat} {K ι : Type*} [Field K]

/-- Shared parameters: each generator has one variable for each surviving
coefficient of its degree. This type is independent of the target layer. -/
public abbrev F06CoefficientIndex (cap : F06Exponent n) (degree : ι → Nat) :=
  Σ i : ι, F06LayerIndex cap (degree i)

/-- The actual homogeneous family produced by specializing the shared
coefficients. Its support lies in the cap box. -/
public noncomputable def f06FamilyFromCoefficients (cap : F06Exponent n) (degree : ι → Nat)
    (point : F06CoefficientIndex cap degree → K) (i : ι) : MvPolynomial (Fin n) K :=
  ∑ e : F06LayerIndex cap (degree i), MvPolynomial.monomial e.val (point ⟨i, e⟩)

public theorem f06FamilyFromCoefficients_homogeneous (cap : F06Exponent n) (degree : ι → Nat)
    (point : F06CoefficientIndex cap degree → K) (i : ι) :
    (f06FamilyFromCoefficients cap degree point i).IsHomogeneous (degree i) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro e _
  apply MvPolynomial.isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  exact ((f06MemSupport cap e.val (degree i)).mp e.property).2

public theorem f06FamilyFromCoefficients_coeff (cap : F06Exponent n) (degree : ι → Nat)
    (point : F06CoefficientIndex cap degree → K) (i : ι) (e : F06LayerIndex cap (degree i)) :
    (f06FamilyFromCoefficients cap degree point i).coeff e.val = point ⟨i, e⟩ := by
  classical
  rw [f06FamilyFromCoefficients, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro e' _ hne
    simp [MvPolynomial.coeff_monomial, show e'.val ≠ e.val from fun h => hne (Subtype.ext h)]
  · simp

/-- Genuine columns in ordinary degree T: active generator index and one
allowed multiplier monomial. Inactive generators contribute no columns. -/
public abbrev F06ActiveColumn (cap : F06Exponent n) (degree : ι → Nat) (T : Nat) :=
  Σ i : {i // degree i ≤ T}, F06LayerIndex cap (T - degree i.val)

private theorem coefficientDifferenceAllowed (cap : F06Exponent n) (degree : ι → Nat) (T : Nat)
    (e : F06LayerIndex cap T) (j : F06ActiveColumn cap degree T) (h : j.2.val ≤ e.val) :
    e.val - j.2.val ∈ f06Support cap (degree j.1.val) := by
  obtain ⟨hcap, hT⟩ := (f06MemSupport cap e.val T).mp e.property
  have hD := ((f06MemSupport cap j.2.val (T - degree j.1.val)).mp j.2.property).2
  refine (f06MemSupport cap _ _).mpr ⟨tsub_le_self.trans hcap, ?_⟩
  rw [f06WeightSub _ _ h, hT, hD]
  have hj := j.1.property
  omega

/-- Entry is the coefficient variable of the monomial quotient, or zero
if the multiplier does not divide the target. -/
public noncomputable def f06SharedCoefficientMatrix (cap : F06Exponent n) (degree : ι → Nat) (T : Nat) :
    Matrix (F06LayerIndex cap T) (F06ActiveColumn cap degree T)
      (MvPolynomial (F06CoefficientIndex cap degree) K) := by
  classical
  exact fun e j => if h : j.2.val ≤ e.val then
    MvPolynomial.X ⟨j.1.val, ⟨e.val - j.2.val, coefficientDifferenceAllowed cap degree T e j h⟩⟩
  else 0

/-- Exact specialization of a symbolic entry to a coefficient of a
monomial multiple of the actual homogeneous polynomial family. -/
public theorem f06SharedCoefficientMatrix_eval (cap : F06Exponent n) (degree : ι → Nat) (T : Nat)
    (point : F06CoefficientIndex cap degree → K) (e : F06LayerIndex cap T)
    (j : F06ActiveColumn cap degree T) :
    MvPolynomial.eval point (f06SharedCoefficientMatrix cap degree T e j) =
      f06LayerProjection cap T
        (MvPolynomial.monomial j.2.val 1 * f06FamilyFromCoefficients cap degree point j.1.val) e := by
  classical
  rw [f06LayerProjection_apply, MvPolynomial.coeff_monomial_mul']
  by_cases h : j.2.val ≤ e.val
  · rw [f06SharedCoefficientMatrix, dite_eq_left h, MvPolynomial.eval_X, ite_eq_left h, one_mul]
    exact (f06FamilyFromCoefficients_coeff cap degree point j.1.val
      ⟨_, coefficientDifferenceAllowed cap degree T e j h⟩).symm
  · rw [f06SharedCoefficientMatrix, dite_eq_right h, map_zero, ite_eq_right h]

/-- Extract the shared point from any proposed witness family. Only its
coefficients surviving the cap can affect a retained product column. -/
public noncomputable def f06PointOfFamily (cap : F06Exponent n) (degree : ι → Nat)
    (g : ι → MvPolynomial (Fin n) K) : F06CoefficientIndex cap degree → K :=
  fun i => (g i.1).coeff i.2.val

public theorem f06SharedCoefficientMatrix_eval_witness (cap : F06Exponent n) (degree : ι → Nat) (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) (e : F06LayerIndex cap T) (j : F06ActiveColumn cap degree T) :
    MvPolynomial.eval (f06PointOfFamily cap degree g) (f06SharedCoefficientMatrix cap degree T e j) =
      f06LayerProjection cap T (MvPolynomial.monomial j.2.val 1 * g j.1.val) e := by
  classical
  rw [f06LayerProjection_apply, MvPolynomial.coeff_monomial_mul']
  by_cases h : j.2.val ≤ e.val
  · rw [f06SharedCoefficientMatrix, dite_eq_left h, MvPolynomial.eval_X, ite_eq_left h, one_mul]
    rfl
  · rw [f06SharedCoefficientMatrix, dite_eq_right h, map_zero, ite_eq_right h]

/-- The evaluated matrix spans exactly the degree relations, not just a
subspace of convenient columns. Inactive columns vanish by homogeneity. -/
public theorem f06EvaluatedColumnSpan_eq_relations (cap : F06Exponent n) (degree : ι → Nat) (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) (hg : ∀ i, (g i).IsHomogeneous (degree i)) :
    Submodule.span K (Set.range
      ((f06SharedCoefficientMatrix cap degree T).map (MvPolynomial.eval (f06PointOfFamily cap degree g))).col) =
        f06LayerRelations cap T g degree := by
  classical
  have hcol (j : F06ActiveColumn cap degree T) :
      ((f06SharedCoefficientMatrix cap degree T).map (MvPolynomial.eval (f06PointOfFamily cap degree g))).col j =
      f06LayerProjection cap T (MvPolynomial.monomial j.2.val 1 * g j.1.val) := by
    funext e
    exact f06SharedCoefficientMatrix_eval_witness cap degree T g e j
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨j, rfl⟩
    rw [hcol]
    exact Submodule.subset_span ⟨j.1.val, j.2.val, j.2.property, rfl⟩
  · rintro v ⟨i, a, ha, rfl⟩
    by_cases hi : degree i ≤ T
    · let j : F06ActiveColumn cap degree T := ⟨⟨i, hi⟩, ⟨a, ha⟩⟩
      exact Submodule.subset_span ⟨j, hcol j⟩
    · rw [f06ProjectedNewGeneratorZero cap (Nat.lt_of_not_ge hi) a (g i) (hg i)]
      exact Submodule.zero_mem _

public theorem f06EvaluatedMatrixRank_eq_relations [Fintype ι]
    (cap : F06Exponent n) (degree : ι → Nat) (T : Nat)
    (g : ι → MvPolynomial (Fin n) K) (hg : ∀ i, (g i).IsHomogeneous (degree i)) :
    ((f06SharedCoefficientMatrix cap degree T).map (MvPolynomial.eval (f06PointOfFamily cap degree g))).rank =
      Module.finrank K (f06LayerRelations cap T g degree) := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols, f06EvaluatedColumnSpan_eq_relations cap degree T g hg]

public theorem f06ActiveColumn_count [Fintype ι] (caps : List Nat) (b : ι → Nat) (T : Nat) :
    Fintype.card (F06ActiveColumn (exponentOfList caps.length caps) (fun i => caps.sum - b i) T) =
      lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T := by
  classical
  rw [Fintype.card_sigma]
  simp only [f06BaselineLayer_card, lateRankLoad]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (fun i : ι => caps.sum - b i ≤ T))
    (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun i => f06PowerCount caps (T - (caps.sum - b i)))).symm

/-- A single nonvanishing polynomial suffices for all specified layers of
the actual monomial quotient. Witness families can differ by layer; the
output family is parameterized by one and the same point in every layer. -/
public theorem f06CommonMaximalRankOpen [Infinite K] [Fintype ι]
    (caps : List Nat) (b : ι → Nat) (layers : Finset Nat)
    (witness : ∀ T ∈ layers, ∃ g : ι → MvPolynomial (Fin caps.length) K,
      (∀ i, (g i).IsHomogeneous (caps.sum - b i)) ∧
      Module.finrank K (f06LayerRelations (exponentOfList caps.length caps) T g
        (fun i => caps.sum - b i)) =
        min (f06PowerCount caps T) (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T)) :
    ∃ p : MvPolynomial (F06CoefficientIndex (exponentOfList caps.length caps) (fun i => caps.sum - b i)) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T ∈ layers,
        Module.finrank K (f06LayerRelations (exponentOfList caps.length caps) T
          (f06FamilyFromCoefficients (exponentOfList caps.length caps) (fun i => caps.sum - b i) x)
          (fun i => caps.sum - b i)) =
          min (f06PowerCount caps T) (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T) := by
  classical
  let cap := exponentOfList caps.length caps
  let degree (i : ι) := caps.sum - b i
  let σ := F06CoefficientIndex cap degree
  let R (T : Nat) := min (f06PowerCount caps T) (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T)
  have localCert (t : {T // T ∈ layers}) : ∃ p : MvPolynomial σ K,
      (∃ point, MvPolynomial.eval point p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 →
        Module.finrank K (f06LayerRelations cap t.val (f06FamilyFromCoefficients cap degree x) degree) =
          R t.val := by
    obtain ⟨g, hg, hr⟩ := witness t.val t.property
    have hRank : ((f06SharedCoefficientMatrix cap degree t.val).map
        (MvPolynomial.eval (f06PointOfFamily cap degree g))).rank =
          min (Fintype.card (F06LayerIndex cap t.val)) (Fintype.card (F06ActiveColumn cap degree t.val)) := by
      rw [f06EvaluatedMatrixRank_eq_relations cap degree t.val g hg, hr,
        show Fintype.card (F06LayerIndex cap t.val) = _ from f06BaselineLayer_card caps t.val,
        show Fintype.card (F06ActiveColumn cap degree t.val) = _ from f06ActiveColumn_count caps b t.val]
    obtain ⟨p, hp, hforce⟩ := maximalRankPolynomial _ _ hRank
    refine ⟨p, ⟨_, hp⟩, fun x hx => ?_⟩
    have hpoint : f06PointOfFamily cap degree (f06FamilyFromCoefficients cap degree x) = x := by
      funext j
      exact f06FamilyFromCoefficients_coeff cap degree x j.1 j.2
    rw [← f06EvaluatedMatrixRank_eq_relations cap degree t.val _
      (f06FamilyFromCoefficients_homogeneous cap degree x), hpoint, hforce x hx]
    rw [show Fintype.card (F06LayerIndex cap t.val) = _ from f06BaselineLayer_card caps t.val,
      show Fintype.card (F06ActiveColumn cap degree t.val) = _ from f06ActiveColumn_count caps b t.val]
  choose p hp hforce using localCert
  refine ⟨∏ t, p t, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := existsCommonNonvanishing Finset.univ p (fun t _ => hp t)
    exact ⟨x, (evalProductNeZeroIff Finset.univ p x).mpr hx⟩
  · intro x hx T hT
    exact hforce ⟨T, hT⟩ x ((evalProductNeZeroIff Finset.univ p x).mp hx ⟨T, hT⟩ (Finset.mem_univ _))

/-- Complete *conditional* §736 assembly: separate witnesses in the relevant
ordinary degrees imply the Hilbert formula on one nonempty principal open
set of the coefficient space. Finding the witnesses is the input. -/
public theorem f06GenericHilbertSeriesFromLayerWitnesses [Infinite K] [Fintype ι]
    (caps : List Nat) (b : ι → Nat) {B : Nat}
    (hsocle : 2 * B < caps.sum) (hdegrees : ∀ i, b i ≤ B)
    (witness : ∀ T ≤ caps.sum,
      (∀ i < T, lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b i < f06PowerCount caps i) →
      ∃ g : ι → MvPolynomial (Fin caps.length) K,
        (∀ i, (g i).IsHomogeneous (caps.sum - b i)) ∧
        Module.finrank K (f06LayerRelations (exponentOfList caps.length caps) T g
          (fun i => caps.sum - b i)) =
          min (f06PowerCount caps T) (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T)) :
    ∃ p : MvPolynomial (F06CoefficientIndex (exponentOfList caps.length caps) (fun i => caps.sum - b i)) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial caps * ∏ i : ι, (1 - Polynomial.X ^ (caps.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin caps.length) K T ⧸
          f06IdealDegreeRelations (exponentOfList caps.length caps) T
            (f06FamilyFromCoefficients (exponentOfList caps.length caps) (fun i => caps.sum - b i) x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  let load := lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b
  let layers := (Finset.range (caps.sum + 1)).filter
    (fun t => ∀ j : Fin t, load j < f06PowerCount caps j)
  obtain ⟨p, hp, hforce⟩ := f06CommonMaximalRankOpen caps b layers (by
    intro t ht
    obtain ⟨hsize, hbefore⟩ := Finset.mem_filter.mp ht
    exact witness t (Nat.le_of_lt_succ (Finset.mem_range.mp hsize)) (fun i hi => hbefore ⟨i, hi⟩))
  refine ⟨p, hp, fun x hx T => ?_⟩
  apply f06HilbertSeriesMonomialFromMaximalRanks caps _ b hsocle hdegrees
    (f06FamilyFromCoefficients_homogeneous _ _ x)
  intro t ht hprefix
  exact hforce x hx t (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht), fun i => hprefix i i.isLt⟩)

end PublicationFormalization.H1053
