module

public import PublicationFormalization.H1053.FreeWindowQuotient
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace PublicationFormalization.H1053

open scoped BigOperators Matrix

variable {K A σ : Type*} [Field K] [CommRing A] [Algebra K A]

/-- In a standard graded quotient, a nonzero homogeneous element can
be multiplied to the socle by a product of variables. The annihilator
assumption is the socle condition itself, not a pairing assumption. -/
public theorem h1053ReachSocle (π : MvPolynomial σ K →ₐ[K] A) (N : Nat)
    (hdis : ∀ d < N, Disjoint (h1053ImageLayer π d) (h1053ImageLayer π N))
    (hann : ∀ x : A, (∀ j, x * π (MvPolynomial.X j) = 0) → x ∈ h1053ImageLayer π N) :
    ∀ k d, d+k = N → ∀ x ∈ h1053ImageLayer π d, x ≠ 0 →
    ∃ y ∈ h1053ImageLayer π k, x*y ∈ h1053ImageLayer π N ∧ x*y ≠ 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro d h x hx h0
    have hd : d = N := by omega
    have h1 : (1 : A) ∈ h1053ImageLayer π 0 :=
      Submodule.mem_map.mpr ⟨1, MvPolynomial.isHomogeneous_one σ K, π.map_one⟩
    exact ⟨1,h1,by simpa [hd] using hx,by simpa using h0⟩
  | succ k ih =>
    intro d h x hx h0
    obtain ⟨j, hj⟩ : ∃ j, x*π (MvPolynomial.X j) ≠ 0 := by
      by_contra! hall
      exact h0 ((Submodule.disjoint_def.mp (hdis d (by omega))) _ hx (hann x hall))
    have hX : π (MvPolynomial.X j) ∈ h1053ImageLayer π 1 :=
      Submodule.mem_map.mpr ⟨_, MvPolynomial.isHomogeneous_X K j, rfl⟩
    obtain ⟨y, hy, htop, hnonzero⟩ := ih (d+1) (by omega) _ (h1053ImageLayer_mul_mem π hx hX) hj
    refine ⟨π (MvPolynomial.X j) * y, ?_, ?_, ?_⟩
    · simpa only [Nat.one_add] using h1053ImageLayer_mul_mem π hX hy
    · rwa [← mul_assoc]
    · rwa [← mul_assoc]

/-- A linear functional nonzero on one socle generator is nonzero on
every nonzero element of the one-dimensional socle. -/
public theorem h1053Trace_detects_top (π : MvPolynomial σ K →ₐ[K] A) (N : Nat)
    (trace : A →ₗ[K] K) (hdim : Module.finrank K (h1053ImageLayer π N) = 1)
    (htrace : ∃ t ∈ h1053ImageLayer π N, trace t ≠ 0) :
    ∀ x ∈ h1053ImageLayer π N, x ≠ 0 → trace x ≠ 0 := by
  obtain ⟨t, ht, ht0⟩ := htrace
  let t' : h1053ImageLayer π N := ⟨t, ht⟩
  have ht' : t' ≠ 0 := fun h => ht0 (by simpa using congrArg (fun z : h1053ImageLayer π N => trace z) h)
  intro x hx hx0
  let x' : h1053ImageLayer π N := ⟨x,hx⟩
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' t' ht').mp hdim x'
  have hcx : c • t = x := congrArg Subtype.val hc
  have hc0 : c ≠ 0 := fun h => hx0 (by simpa [h] using hcx.symm)
  rw [← hcx, map_smul, smul_eq_mul]
  exact mul_ne_zero hc0 ht0

/-- The required separation in every complementary degree follows
from a one-dimensional top socle with nonzero trace. -/
public theorem h1053Socle_separates (π : MvPolynomial σ K →ₐ[K] A) (N : Nat)
    (trace : A →ₗ[K] K)
    (hdis : ∀ d < N, Disjoint (h1053ImageLayer π d) (h1053ImageLayer π N))
    (hann : ∀ x : A, (∀ j, x * π (MvPolynomial.X j) = 0) → x ∈ h1053ImageLayer π N)
    (hdim : Module.finrank K (h1053ImageLayer π N) = 1)
    (htrace : ∃ t ∈ h1053ImageLayer π N, trace t ≠ 0) :
    ∀ d e, d+e = N → ∀ x ∈ h1053ImageLayer π d, x ≠ 0 →
    ∃ y ∈ h1053ImageLayer π e, trace (x*y) ≠ 0 := by
  intro d e h x hx h0
  obtain ⟨y, hy, htop, hy0⟩ := h1053ReachSocle π N hdis hann e d h x hx h0
  exact ⟨y,hy,h1053Trace_detects_top π N trace hdim htrace _ htop hy0⟩

@[expose] public noncomputable def h1053GradedTracePair (π : MvPolynomial σ K →ₐ[K] A)
    (trace : A →ₗ[K] K) (d e : Nat) :
    h1053ImageLayer π d →ₗ[K] Module.Dual K (h1053ImageLayer π e) :=
  ((LinearMap.mul K A).domRestrict₁₂ (h1053ImageLayer π d) (h1053ImageLayer π e)).compr₂ trace

/-- In finite dimension, the same separating trace identifies each
layer with the full dual of its complement, not just a subspace of it. -/
public theorem h1053GradedTracePair_bijective [FiniteDimensional K A]
    (π : MvPolynomial σ K →ₐ[K] A) (N : Nat) (trace : A →ₗ[K] K)
    (hdis : ∀ d < N, Disjoint (h1053ImageLayer π d) (h1053ImageLayer π N))
    (hann : ∀ x : A, (∀ j, x * π (MvPolynomial.X j) = 0) → x ∈ h1053ImageLayer π N)
    (hdim : Module.finrank K (h1053ImageLayer π N) = 1)
    (htrace : ∃ t ∈ h1053ImageLayer π N, trace t ≠ 0) (d e : Nat) (h : d+e = N) :
    Function.Bijective (h1053GradedTracePair π trace d e) := by
  have inj (a b : Nat) (he : a+b = N) : Function.Injective (h1053GradedTracePair π trace a b) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    change h1053GradedTracePair π trace a b x = 0 at hx
    rw [Submodule.mem_bot]
    by_contra hx0
    have hxv : (x : A) ≠ 0 := fun hz => hx0 (Subtype.ext hz)
    obtain ⟨y,hy,ht⟩ := h1053Socle_separates π N trace hdis hann hdim htrace a b he _ x.property hxv
    exact ht (congrArg (fun f : Module.Dual K (h1053ImageLayer π b) => f ⟨y,hy⟩) hx)
  have hde := LinearMap.finrank_le_finrank_of_injective (inj d e h)
  have hed := LinearMap.finrank_le_finrank_of_injective (inj e d (by omega))
  rw [Subspace.dual_finrank_eq] at hde hed
  exact ⟨inj d e h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Subspace.dual_finrank_eq]; exact le_antisymm hde hed)).mp (inj d e h)⟩

/-- One-layer rank from the top socle and survival of nonzero products
in the required pairs of low degrees. -/
public theorem h1053Rank_of_top_socle_of_low_products [Infinite K]
    {I R : Type*} [Fintype I] [Fintype R] {S G : I → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (G i)] {n : Nat}
    (π : MvPolynomial σ K →ₐ[K] A) (trace : A →ₗ[K] K)
    (e : Fin n ≃ (Σ i, G i)) (N u : Nat) (a : I → Nat)
    (dual : Module.Basis R K (h1053ImageLayer π u))
    (src : (i : I) → Module.Basis (S i) K (h1053ImageLayer π (a i)))
    (forms : (i : I) → Module.Basis (G i) K (h1053ImageLayer π (N-(u+a i))))
    (hN : ∀ i, u+a i ≤ N)
    (hprod : ∀ i x y, x ∈ h1053ImageLayer π u → y ∈ h1053ImageLayer π (a i) →
      x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (hdis : ∀ d < N, Disjoint (h1053ImageLayer π d) (h1053ImageLayer π N))
    (hann : ∀ x : A, (∀ j, x * π (MvPolynomial.X j) = 0) → x ∈ h1053ImageLayer π N)
    (hdim : Module.finrank K (h1053ImageLayer π N) = 1)
    (htrace : ∃ t ∈ h1053ImageLayer π N, trace t ≠ 0) :
    let M := h1053TraceTensor trace e (fun r => (dual r : A))
      (fun i t => (src i t : A)) (fun i t => (forms i t : A))
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 →
        (h1053ParameterMatrix M z).rank = min (Fintype.card R) (Fintype.card (Σ i, S i)) := by
  apply h1053Rank_in_quotient_of_low_products π trace e N u a dual src forms hprod
  intro i
  have hi := hN i
  exact h1053Socle_separates π N trace hdis hann hdim htrace (u+a i) (N-(u+a i)) (by omega)

/-- The free-window one-layer statement is the special case where no
nonzero polynomial relations are present through the degree bound. -/
public theorem h1053FreeWindowRank_of_top_socle [Infinite K]
    {I R : Type*} [Fintype I] [Fintype R] {S G : I → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (G i)] {n : Nat}
    (π : MvPolynomial σ K →ₐ[K] A) (trace : A →ₗ[K] K)
    (e : Fin n ≃ (Σ i, G i)) (N B u : Nat) (a : I → Nat)
    (dual : Module.Basis R K (h1053ImageLayer π u))
    (src : (i : I) → Module.Basis (S i) K (h1053ImageLayer π (a i)))
    (forms : (i : I) → Module.Basis (G i) K (h1053ImageLayer π (N-(u+a i))))
    (hN : 2*B < N) (hbound : ∀ i, u+a i ≤ B)
    (hfree : ∀ d ≤ B, ∀ p ∈ MvPolynomial.homogeneousSubmodule σ K d, π p = 0 → p = 0)
    (hdis : ∀ d < N, Disjoint (h1053ImageLayer π d) (h1053ImageLayer π N))
    (hann : ∀ x : A, (∀ j, x * π (MvPolynomial.X j) = 0) → x ∈ h1053ImageLayer π N)
    (hdim : Module.finrank K (h1053ImageLayer π N) = 1)
    (htrace : ∃ t ∈ h1053ImageLayer π N, trace t ≠ 0) :
    let M := h1053TraceTensor trace e (fun r => (dual r : A))
      (fun i t => (src i t : A)) (fun i t => (forms i t : A))
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 →
        (h1053ParameterMatrix M z).rank = min (Fintype.card R) (Fintype.card (Σ i, S i)) :=
  h1053Rank_of_top_socle_of_low_products π trace e N u a dual src forms
    (fun i => (hbound i).trans (by omega))
    (fun i _ _ hx hy hx0 hy0 =>
      h1053ImageLayer_mul_ne_zero_of_free π hx hy hx0 hy0 (hfree _ (hbound i)))
    hdis hann hdim htrace

/-- The rank in the trace coordinates measures the actual span of the
products in the target component. This uses the full complementary
duality, not a comparison of the numbers of rows and columns. -/
public theorem h1053TraceTensor_rank_eq_productSpan
    [FiniteDimensional K A] {I R : Type*} [Fintype I] [Fintype R]
    {S G : I → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (G i)] {n : Nat}
    (π : MvPolynomial σ K →ₐ[K] A) (N u L : Nat) (huL : L + u = N)
    (trace : A →ₗ[K] K)
    (hdis : ∀ d < N, Disjoint (h1053ImageLayer π d) (h1053ImageLayer π N))
    (hann : ∀ x : A, (∀ j, x * π (MvPolynomial.X j) = 0) → x ∈ h1053ImageLayer π N)
    (hdim : Module.finrank K (h1053ImageLayer π N) = 1)
    (htrace : ∃ t ∈ h1053ImageLayer π N, trace t ≠ 0)
    (e : Fin n ≃ (Σ i, G i)) (dual : Module.Basis R K (h1053ImageLayer π u))
    (src : (i : I) → S i → A) (forms : (i : I) → G i → A) (z : Fin n → K)
    (hp : ∀ i t, src i t * (∑ k, z (e.symm ⟨i,k⟩) • forms i k) ∈ h1053ImageLayer π L) :
    (h1053ParameterMatrix (h1053TraceTensor trace e (fun r => (dual r : A)) src forms) z).rank =
      Module.finrank K (Submodule.span K (Set.range (fun it : (Σ i, S i) =>
        (⟨src it.1 it.2 * (∑ k, z (e.symm ⟨it.1,k⟩) • forms it.1 k), hp it.1 it.2⟩ :
          h1053ImageLayer π L)))) := by
  classical
  let D := h1053GradedTracePair π trace L u
  let E : h1053ImageLayer π L ≃ₗ[K] (R → K) :=
    (LinearEquiv.ofBijective D
      (h1053GradedTracePair_bijective π N trace hdis hann hdim htrace L u huL)).trans
      dual.dualBasis.equivFun
  let product : (Σ i, S i) → h1053ImageLayer π L := fun it =>
    ⟨src it.1 it.2 * (∑ k, z (e.symm ⟨it.1,k⟩) • forms it.1 k), hp it.1 it.2⟩
  let M := h1053ParameterMatrix (h1053TraceTensor trace e (fun r => (dual r : A)) src forms) z
  have cols : M.col = E ∘ product := by
    funext it r
    obtain ⟨i,t⟩ := it
    change M r ⟨i,t⟩ = E (product ⟨i,t⟩) r
    rw [show M r ⟨i,t⟩ = trace
        ((dual r : A) * src i t * (∑ k, z (e.symm ⟨i,k⟩) • forms i k)) from
      h1053TraceTensor_parameterAt trace e _ src forms z r i t]
    change _ = dual.dualBasis.equivFun (D (product ⟨i,t⟩)) r
    rw [Module.Basis.dualBasis_equivFun]
    change _ = trace ((src i t * (∑ k, z (e.symm ⟨i,k⟩) • forms i k)) * (dual r : A))
    congr 1
    ac_rfl
  change M.rank = Module.finrank K (Submodule.span K (Set.range product))
  rw [Matrix.rank_eq_finrank_span_cols, cols, Set.range_comp]
  change Module.finrank K (Submodule.span K (E.toLinearMap '' Set.range product)) = _
  rw [← Submodule.map_span]
  exact (Submodule.equivMapOfInjective E.toLinearMap E.injective
    (Submodule.span K (Set.range product))).finrank_eq.symm

#print axioms h1053Socle_separates
#print axioms h1053GradedTracePair_bijective
#print axioms h1053FreeWindowRank_of_top_socle
#print axioms h1053Rank_of_top_socle_of_low_products
#print axioms h1053TraceTensor_rank_eq_productSpan

end PublicationFormalization.H1053
