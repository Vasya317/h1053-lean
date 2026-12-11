module

public import PublicationFormalization.H1053.FixedCokernelGradedIdeal
import all PublicationFormalization.H1053.FixedCokernelGradedIdeal
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

open scoped BigOperators Pointwise

namespace PublicationFormalization.H1053

variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype ι]

private def lateBlock (A : ℕ → Submodule K R) (hA : F02GradedMultiplication A)
    (e : ι → ℕ) (g : ∀ i, A (e i)) (s : ℕ) (i : {i // e i ≤ s}) : A (s-e i.val) →ₗ[K] A s :=
  f02GradedMul A hA (s-e i.val) s (Nat.sub_le _ _)
    ⟨(g i.val).val, by rw [Nat.sub_sub_self i.property]; exact (g i.val).property⟩

/-- Sum of the homogeneous multiplication blocks, with exactly those
indices whose source degree is nonnegative. -/
public noncomputable def h1053LateGradedLayerMap
    (A : ℕ → Submodule K R) (hA : F02GradedMultiplication A)
    (e : ι → ℕ) (g : ∀ i, A (e i)) (s : ℕ) :
    (∀ i : {i // e i ≤ s}, A (s-e i.val)) →ₗ[K] A s := by
  classical
  exact LinearMap.lsum K (fun i : {i // e i ≤ s} => A (s-e i.val)) K (lateBlock A hA e g s)

public def h1053HomogeneousIdealPart (A : ℕ → Submodule K R) (I : Ideal R) (s : ℕ) :
    Submodule K (A s) := (I.restrictScalars K).comap (A s).subtype

/-- The degree-s part of the ideal of the late generators is exactly the
range of the manuscript's multiplication map, including inactive blocks. -/
public theorem h1053LateGradedLayerMap_range
    (A : ℕ → Submodule K R) [GradedRing A] (hA : F02GradedMultiplication A)
    (e : ι → ℕ) (g : ∀ i, A (e i)) (s : ℕ) :
    (h1053LateGradedLayerMap A hA e g s).range =
      h1053HomogeneousIdealPart A (Ideal.span (Set.range fun i => (g i).val)) s := by
  classical
  let S : Set R := Set.range fun i => (g i).val
  let I := Ideal.span S
  let M := h1053LateGradedLayerMap A hA e g s
  let P := h1053FixedCokernel_gradeProjection A s
  have hr : I.restrictScalars K = Submodule.span K ((Set.univ : Set R) • S) := by
    exact (Submodule.span_smul_of_span_eq_top (R := K) (S := R)
      (@Submodule.span_univ K R _ _ _) S).symm
  have oneBlock (i : {i // e i ≤ s}) (x : A (s-e i.val)) :
      M (Pi.single i x) = lateBlock A hA e g s i x := by
    change (h1053LateGradedLayerMap A hA e g s) (Pi.single i x) = _
    rw [h1053LateGradedLayerMap, LinearMap.lsum_piSingle]
  have hP : (I.restrictScalars K).map P ≤ M.range := by
    rw [hr, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨r, _, _, ⟨i, rfl⟩, rfl⟩, rfl⟩
    by_cases hi : e i ≤ s
    · let j : {i // e i ≤ s} := ⟨i, hi⟩
      let x : A (s-e i) := DirectSum.decompose A r (s-e i)
      refine ⟨Pi.single j x, ?_⟩
      rw [oneBlock]
      apply Subtype.ext
      change (f02GradedMul A hA (s-e i) s _ _ x).val = (DirectSum.decompose A (r*(g i).val) s : R)
      rw [f02GradedMul_val, mul_comm]
      exact (DirectSum.coe_decompose_mul_of_right_mem_of_le A (g i).property hi).symm
    · have h : (P (r*(g i).val)).val = 0 :=
        DirectSum.coe_decompose_mul_of_right_mem_of_not_le A (g i).property hi
      exact (Subtype.ext h : P (r*(g i).val) = 0) ▸ M.range.zero_mem
  change M.range = (I.restrictScalars K).comap (A s).subtype
  refine le_antisymm ?_ ?_
  · rintro _ ⟨q, rfl⟩
    change (M q).val ∈ I
    have he : M q = ∑ i, lateBlock A hA e g s i (q i) := by
      unfold M h1053LateGradedLayerMap
      simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [he]
    change (A s).subtype (∑ i, lateBlock A hA e g s i (q i)) ∈ I
    rw [map_sum]
    apply I.sum_mem
    intro i _
    change (f02GradedMul A hA (s-e i.val) s _ _ (q i)).val ∈ I
    rw [f02GradedMul_val, mul_comm]
    exact I.mul_mem_left _ (Ideal.subset_span ⟨i.val, rfl⟩)
  · intro x hx
    have h := hP (Submodule.mem_map_of_mem hx)
    change P x.val ∈ M.range at h
    have he : P x.val = x := Subtype.ext (DirectSum.decompose_of_mem_same A x.property)
    rwa [he] at h

private theorem homogeneousIdealPart_zero_above [FiniteDimensional K R]
    (A : ℕ → Submodule K R) (gen : ∀ s, A (s+1) ≤ A 1 * A s) (I : Ideal R)
    {s t : ℕ} (st : s ≤ t) (zero : Module.finrank K (A s ⧸ h1053HomogeneousIdealPart A I s) = 0) :
    Module.finrank K (A t ⧸ h1053HomogeneousIdealPart A I t) = 0 := by
  have htop : h1053HomogeneousIdealPart A I s = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := (h1053HomogeneousIdealPart A I s).finrank_quotient_add_finrank
    rwa [zero, zero_add] at h
  have hin : A s ≤ I.restrictScalars K := by
    intro x hx
    have h : (⟨x, hx⟩ : A s) ∈ h1053HomogeneousIdealPart A I s := by rw [htop]; exact Submodule.mem_top
    exact h
  have hs : A t ≤ I.restrictScalars K := by
    induction t, st using Nat.le_induction with
    | base => exact hin
    | succ y _ hy =>
      apply (gen y).trans
      apply Submodule.mul_le.mpr
      intro x _ z hz
      exact I.mul_mem_left x (hy hz)
  have ht : h1053HomogeneousIdealPart A I t = ⊤ := by
    apply top_le_iff.mp
    intro x _
    exact hs x.property
  have h := (h1053HomogeneousIdealPart A I t).finrank_quotient_add_finrank
  rw [ht, finrank_top] at h
  rw [ht]
  omega

private theorem lateSum_coeff (e : ι → ℕ) (H : Polynomial ℤ) (s : ℕ) :
    (H*(1-∑ i, Polynomial.X^(e i))).coeff s =
      H.coeff s - ∑ i : {i // e i ≤ s}, H.coeff (s-e i.val) := by
  classical
  rw [mul_sub, mul_one, Finset.mul_sum, Polynomial.coeff_sub]
  congr 1
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  simp_rw [Polynomial.coeff_mul_X_pow']
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter (fun i : ι => e i≤s))
    (fun i => by simp) (fun i => H.coeff (s-e i))

/-- First half of the rank-to-series lemma. Maximal rank in each layer
through the top proves the actual quotient's Hilbert formula, with the
first nonpositive coefficient deleting all subsequent terms. The statement
also covers an empty list and does not assume signs after the first zero. -/
public theorem h1053HilbertSeries_from_gradedRanks [FiniteDimensional K R]
    (A : ℕ → Submodule K R) [GradedRing A] (hA : F02GradedMultiplication A)
    (gen : ∀ s, A (s+1) ≤ A 1 * A s) (N : ℕ) (above : ∀ s, N < s → A s = ⊥)
    (e : ι → ℕ) (g : ∀ i, A (e i)) (H : Polynomial ℤ)
    (hH : ∀ s, H.coeff s = Module.finrank K (A s))
    (maxRank : ∀ s ≤ N, Module.finrank K (h1053LateGradedLayerMap A hA e g s).range =
      min (Module.finrank K (A s)) (∑ i : {i // e i ≤ s}, Module.finrank K (A (s-e i.val)))) :
    let I := Ideal.span (Set.range fun i => (g i).val)
    let P := H*(1-∑ i, Polynomial.X^(e i))
    ∀ t, Module.finrank K (A t ⧸ h1053HomogeneousIdealPart A I t) =
      if ∀ s : Fin (t+1), 0 < P.coeff s then (P.coeff t).toNat else 0 := by
  classical
  let I := Ideal.span (Set.range fun i => (g i).val)
  let P := H*(1-∑ i, Polynomial.X^(e i))
  let dim (s : ℕ) := Module.finrank K (A s ⧸ h1053HomogeneousIdealPart A I s)
  let load (s : ℕ) := ∑ i : {i // e i ≤ s}, Module.finrank K (A (s-e i.val))
  have hraw (s : ℕ) : P.coeff s = (Module.finrank K (A s) : ℤ) - (load s : ℤ) := by
    change (H*(1-∑ i, Polynomial.X^(e i))).coeff s = _
    simp only [lateSum_coeff, hH, load, Nat.cast_sum]
  have hbelow (s : ℕ) (hs : s ≤ N) : dim s = (P.coeff s).toNat := by
    have h := (h1053HomogeneousIdealPart A I s).finrank_quotient_add_finrank
    have hR : Module.finrank K (h1053HomogeneousIdealPart A I s) =
        min (Module.finrank K (A s)) (load s) := by
      rw [← h1053LateGradedLayerMap_range A hA e g s, maxRank s hs]
    rw [hR] at h
    rw [hraw]
    change dim s + min (Module.finrank K (A s)) (load s) = _ at h
    omega
  have hup (s : ℕ) (hs : N < s) : Module.finrank K (A s) = 0 := by rw [above s hs, finrank_bot]
  have hzero (s : ℕ) (hs : N < s) : dim s = 0 := by
    have h := (h1053HomogeneousIdealPart A I s).finrank_quotient_add_finrank
    rw [hup s hs] at h
    exact Nat.eq_zero_of_add_eq_zero_right h
  dsimp only
  intro t
  change dim t = if ∀ s : Fin (t+1), 0 < P.coeff s then (P.coeff t).toNat else 0
  split
  · rename_i hpos
    apply hbelow
    by_contra ht
    have hp := hpos ⟨t, Nat.lt_succ_self _⟩
    change 0 < P.coeff t at hp
    rw [hraw, hup _ (Nat.lt_of_not_ge ht)] at hp
    omega
  · rename_i hnot
    push Not at hnot
    obtain ⟨s, hs⟩ := hnot
    have hst : s.val ≤ t := Nat.le_of_lt_succ s.isLt
    by_cases ht : N < t
    · exact hzero t ht
    · apply homogeneousIdealPart_zero_above A gen I hst
      rw [show Module.finrank K (A s.val ⧸ h1053HomogeneousIdealPart A I s.val) = dim s.val from rfl,
        hbelow _ (hst.trans (Nat.le_of_not_gt ht))]
      exact Int.toNat_of_nonpos hs

#print axioms h1053LateGradedLayerMap_range
#print axioms h1053HilbertSeries_from_gradedRanks

end PublicationFormalization.H1053
