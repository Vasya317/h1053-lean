module

public import PublicationFormalization.H1053.GradedRankToHilbert
import all PublicationFormalization.H1053.GradedRankToHilbert
public import PublicationFormalization.H1053.GenericRanks
import Mathlib.LinearAlgebra.Matrix.Basis

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K]

/-- Separate witnesses for finitely many linear operator families on
one shared parameter space give a single nonempty principal open of
simultaneous maximal rank. Source and target dimensions may vary. -/
public theorem h1053LinearFamilies_commonRankOpen [Infinite K]
    {E I : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype I]
    {S T : I → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    [∀ i, FiniteDimensional K (S i)] [∀ i, FiniteDimensional K (T i)]
    (F : ∀ i, E →ₗ[K] (S i →ₗ[K] T i))
    (witness : ∀ i, ∃ e : E, Module.finrank K (F i e).range =
      min (Module.finrank K (T i)) (Module.finrank K (S i))) :
    let b := Module.finBasis K E
    ∃ P : MvPolynomial (Fin (Module.finrank K E)) K, P ≠ 0 ∧
      (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ i,
        Module.finrank K (F i (b.equivFun.symm z)).range =
          min (Module.finrank K (T i)) (Module.finrank K (S i)) := by
  classical
  let b := Module.finBasis K E
  let bs (i : I) := Module.finBasis K (S i)
  let bt (i : I) := Module.finBasis K (T i)
  let M (i : I) : Matrix (Fin (Module.finrank K (T i))) (Fin (Module.finrank K (S i)))
      (MvPolynomial (Fin (Module.finrank K E)) K) := fun r c =>
    ∑ k, MvPolynomial.C ((bt i).repr (F i (b k) (bs i c)) r) * MvPolynomial.X k
  have hm (i : I) (z : Fin (Module.finrank K E) → K) :
      (M i).map (MvPolynomial.eval z) =
        LinearMap.toMatrix (bs i) (bt i) (F i (b.equivFun.symm z)) := by
    ext r c
    let l : E →ₗ[K] K := ((bt i).coord r).comp
      ((LinearMap.applyₗ (R := K) (M₂ := T i) (bs i c)).comp (F i))
    rw [Matrix.map_apply, LinearMap.toMatrix_apply]
    change (MvPolynomial.eval z) (∑ k, MvPolynomial.C (l (b k)) * MvPolynomial.X k) =
      l (b.equivFun.symm z)
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Module.Basis.equivFun_symm_apply, map_smul, smul_eq_mul, mul_comm]
  have hr (i : I) (z : Fin (Module.finrank K E) → K) :
      ((M i).map (MvPolynomial.eval z)).rank = Module.finrank K (F i (b.equivFun.symm z)).range := by
    rw [hm, Matrix.rank_eq_finrank_range_toLin _ (bt i) (bs i), Matrix.toLin_toMatrix]
  have localOpen (i : I) : ∃ p : MvPolynomial (Fin (Module.finrank K E)) K,
      (∃ z, MvPolynomial.eval z p ≠ 0) ∧ ∀ z, MvPolynomial.eval z p ≠ 0 →
        Module.finrank K (F i (b.equivFun.symm z)).range =
          min (Module.finrank K (T i)) (Module.finrank K (S i)) := by
    obtain ⟨e, he⟩ := witness i
    let z := b.equivFun e
    have h : ((M i).map (MvPolynomial.eval z)).rank =
        min (Fintype.card (Fin (Module.finrank K (T i)))) (Fintype.card (Fin (Module.finrank K (S i)))) := by
      rw [hr, show b.equivFun.symm z = e from b.equivFun.symm_apply_apply e,
        Fintype.card_fin, Fintype.card_fin]
      exact he
    obtain ⟨p, hp, hall⟩ := maximalRankPolynomial (M i) z h
    refine ⟨p, ⟨z, hp⟩, fun x hx => ?_⟩
    simpa only [hr, Fintype.card_fin] using hall x hx
  choose p hp h using localOpen
  let P := ∏ i, p i
  obtain ⟨z, hz⟩ := existsCommonNonvanishing Finset.univ p (fun i _ => hp i)
  have hP : MvPolynomial.eval z P ≠ 0 := (evalProductNeZeroIff Finset.univ p z).mpr hz
  dsimp only
  refine ⟨P, fun h0 => hP (by rw [h0, map_zero]), ⟨z, hP⟩, ?_⟩
  intro y hy i
  apply h i
  exact (evalProductNeZeroIff Finset.univ p y).mp hy i (Finset.mem_univ _)

section Graded

variable {R ι : Type*} [CommRing R] [Algebra K R] [Fintype ι]

private noncomputable def lateLayerFamily (A : ℕ → Submodule K R)
    (hA : F02GradedMultiplication A) (e : ι → ℕ) (s : ℕ) :
    (∀ i, A (e i)) →ₗ[K] ((∀ i : {i // e i ≤ s}, A (s-e i.val)) →ₗ[K] A s) := by
  classical
  refine { toFun := fun g => h1053LateGradedLayerMap A hA e g s, map_add' := ?_, map_smul' := ?_ }
  · intro g g'
    simp only [h1053LateGradedLayerMap, ← map_add]
    congr 1
    funext i
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (f02GradedMul A hA (s-e i.val) s _ _ x).val =
      ((lateBlock A hA e g s i) x).val + ((lateBlock A hA e g' s i) x).val
    rw [f02GradedMul_val]
    simp only [lateBlock, f02GradedMul_val, Pi.add_apply, AddMemClass.coe_add, add_mul]
  · intro a g
    simp only [h1053LateGradedLayerMap, ← map_smul]
    congr 1
    funext i
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (f02GradedMul A hA (s-e i.val) s _ _ x).val =
      a • ((lateBlock A hA e g s i) x).val
    rw [f02GradedMul_val]
    simp only [lateBlock, f02GradedMul_val, Pi.smul_apply, SetLike.val_smul, smul_mul_assoc]

/-- Full common-open assertion for the actual late graded maps. The
same coefficient tuple gives maximal rank in every layer through `N`. -/
public theorem h1053LateGraded_commonOpen [FiniteDimensional K R] [Infinite K]
    (A : ℕ → Submodule K R) (hA : F02GradedMultiplication A) (N : ℕ) (e : ι → ℕ)
    (witness : ∀ s ≤ N, ∃ g : ∀ i, A (e i),
      Module.finrank K (h1053LateGradedLayerMap A hA e g s).range =
        min (Module.finrank K (A s)) (∑ i : {i // e i ≤ s}, Module.finrank K (A (s-e i.val)))) :
    letI : ∀ i, FiniteDimensional K (A (e i)) := fun _ => inferInstance
    let b := Module.finBasis K (∀ i, A (e i))
    ∃ P : MvPolynomial (Fin (Module.finrank K (∀ i, A (e i)))) K, P ≠ 0 ∧
      (∃ z, MvPolynomial.eval z P ≠ 0) ∧ ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ s ≤ N,
        Module.finrank K (h1053LateGradedLayerMap A hA e (b.equivFun.symm z) s).range =
          min (Module.finrank K (A s)) (∑ i : {i // e i ≤ s}, Module.finrank K (A (s-e i.val))) := by
  classical
  let _ : ∀ i, FiniteDimensional K (A (e i)) := fun i => inferInstance
  let F (i : Fin (N+1)) := lateLayerFamily A hA e i.val
  let S (s : Fin (N+1)) := ∀ i : {i // e i ≤ s.val}, A (s.val-e i.val)
  let _ : ∀ s, AddCommGroup (S s) := fun _ => inferInstance
  let _ : ∀ s, Module K (S s) := fun _ => inferInstance
  let _ : ∀ s : Fin (N+1), FiniteDimensional K (A s.val) := fun _ => inferInstance
  let _ : ∀ s : Fin (N+1), ∀ i : {i // e i ≤ s.val}, FiniteDimensional K (A (s.val-e i.val)) :=
    fun _ _ => inferInstance
  let _ : ∀ s, FiniteDimensional K (S s) := fun _ => inferInstance
  have hS (s : Fin (N+1)) : Module.finrank K (S s) =
      ∑ i : {i // e i ≤ s.val}, Module.finrank K (A (s.val-e i.val)) := by
    let _ : ∀ i : {i // e i ≤ s.val}, Module.Free K (A (s.val-e i.val)) :=
      fun i => Module.Free.of_basis (Module.Basis.ofVectorSpace K (A (s.val-e i.val)))
    let _ : ∀ i : {i // e i ≤ s.val}, Module.Finite K (A (s.val-e i.val)) := fun _ => inferInstance
    change Module.finrank K (∀ i : {i // e i ≤ s.val}, A (s.val-e i.val)) = _
    exact Module.finrank_pi_fintype K
  obtain ⟨P, hP, hp, hall⟩ := h1053LinearFamilies_commonRankOpen (S := S)
    (T := fun s : Fin (N+1) => A s.val) F (by
      intro s
      rw [hS]
      exact witness s.val (Nat.le_of_lt_succ s.isLt))
  dsimp only
  refine ⟨P, hP, hp, ?_⟩
  intro z hz s hs
  have h := hall z hz ⟨s, Nat.lt_succ_of_le hs⟩
  rwa [hS] at h

/-- Full generic conclusion of the rank-to-series lemma on one nonempty
principal open, with the exact graded quotients in every coefficient. -/
public theorem h1053HilbertSeries_on_commonRankOpen [FiniteDimensional K R] [Infinite K]
    (A : ℕ → Submodule K R) [GradedRing A] (hA : F02GradedMultiplication A)
    (gen : ∀ s, A (s+1) ≤ A 1 * A s) (N : ℕ) (above : ∀ s, N < s → A s = ⊥)
    (e : ι → ℕ) (H : Polynomial ℤ) (hH : ∀ s, H.coeff s = Module.finrank K (A s))
    (witness : ∀ s ≤ N, ∃ g : ∀ i, A (e i),
      Module.finrank K (h1053LateGradedLayerMap A hA e g s).range =
        min (Module.finrank K (A s)) (∑ i : {i // e i ≤ s}, Module.finrank K (A (s-e i.val)))) :
    letI : ∀ i, FiniteDimensional K (A (e i)) := fun _ => inferInstance
    let b := Module.finBasis K (∀ i, A (e i))
    let P := H*(1-∑ i, Polynomial.X^(e i))
    ∃ p : MvPolynomial (Fin (Module.finrank K (∀ i, A (e i)))) K, p ≠ 0 ∧
      (∃ z, MvPolynomial.eval z p ≠ 0) ∧ ∀ z, MvPolynomial.eval z p ≠ 0 →
        let I := Ideal.span (Set.range fun i => (b.equivFun.symm z i).val)
        ∀ t, Module.finrank K (A t ⧸ h1053HomogeneousIdealPart A I t) =
          if ∀ s : Fin (t+1), 0 < P.coeff s then (P.coeff t).toNat else 0 := by
  let _ : ∀ i, FiniteDimensional K (A (e i)) := fun i => inferInstance
  let b := Module.finBasis K (∀ i, A (e i))
  have hr := h1053LateGraded_commonOpen A hA N e witness
  dsimp only at hr ⊢
  obtain ⟨p, hp, hn, hall⟩ := hr
  refine ⟨p, hp, hn, ?_⟩
  intro z hz
  exact h1053HilbertSeries_from_gradedRanks A hA gen N above e (b.equivFun.symm z) H hH (hall z hz)

end Graded

#print axioms h1053LateGraded_commonOpen
#print axioms h1053HilbertSeries_on_commonRankOpen

end PublicationFormalization.H1053
