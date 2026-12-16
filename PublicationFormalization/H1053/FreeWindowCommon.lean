module

public import PublicationFormalization.H1053.FreeWindowAdjunction
public import PublicationFormalization.H1053.GenericRanks
public import PublicationFormalization.H1053.LateProduct
import Mathlib.Algebra.MvPolynomial.Rename

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

noncomputable section

variable {K : Type*} [Field K] {m : Nat}
local notation "Poly" => MvPolynomial (Fin m) K
local notation "layer" => h1053ImageLayer

public def h1053HomogeneousLift {J : Ideal Poly} {d : Nat}
    (v : layer (Ideal.Quotient.mkₐ K J) d) :
    MvPolynomial.homogeneousSubmodule (Fin m) K d :=
  ((F06IdealLayer J d).mkQ_surjective ((h1053IdealLayerEquiv J d).symm v)).choose

private theorem homogeneousLift_spec {J : Ideal Poly} {d : Nat}
    (v : layer (Ideal.Quotient.mkₐ K J) d) :
    Ideal.Quotient.mk J (h1053HomogeneousLift v).val = v.val := by
  rw [← h1053IdealLayerEquiv_mk]
  unfold h1053HomogeneousLift
  rw [((F06IdealLayer J d).mkQ_surjective ((h1053IdealLayerEquiv J d).symm v)).choose_spec,
    LinearEquiv.apply_symm_apply]

variable {I : Type*} {G : I → Type*} [∀ i, Fintype (G i)]

/-- A single coefficient vector specifies all the late forms in the
actual quotient. Homogeneous lifts are used only to write their ideal
in the polynomial ring. -/
@[expose] public def h1053LateFamilyFromCoordinates (J : Ideal Poly) (d : I → Nat)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (d i)))
    (z : (Σ i, G i) → K) (i : I) : Poly :=
  (∑ k, z ⟨i,k⟩ • h1053HomogeneousLift (bas i k) :
    MvPolynomial.homogeneousSubmodule (Fin m) K (d i)).val

public theorem h1053LateFamilyFromCoordinates_homogeneous
    (J : Ideal Poly) (d : I → Nat)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (d i)))
    (z : (Σ i, G i) → K) (i : I) :
    (h1053LateFamilyFromCoordinates J d bas z i).IsHomogeneous (d i) :=
  (∑ k, z ⟨i,k⟩ • h1053HomogeneousLift (bas i k) :
    MvPolynomial.homogeneousSubmodule (Fin m) K (d i)).property

public theorem h1053LateFamilyFromCoordinates_mk (J : Ideal Poly) (d : I → Nat)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (d i)))
    (z : (Σ i, G i) → K) (i : I) :
    Ideal.Quotient.mk J (h1053LateFamilyFromCoordinates J d bas z i) =
      ∑ k, z ⟨i,k⟩ • (bas i k : Poly ⧸ J) := by
  change (Ideal.Quotient.mkₐ K J) (h1053LateFamilyFromCoordinates J d bas z i) = _
  simp only [h1053LateFamilyFromCoordinates, Submodule.coe_sum, Submodule.coe_smul,
    map_sum, map_smul, Ideal.Quotient.mkₐ_eq_mk, homogeneousLift_spec]

/-- The shared coordinates cover the entire product of late layers,
not a restricted family of homogeneous lifts. -/
public theorem h1053LateFamilyFromCoordinates_surj (J : Ideal Poly) (d : I → Nat)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (d i)))
    (g : (i : I) → layer (Ideal.Quotient.mkₐ K J) (d i)) :
    ∃ z : (Σ i, G i) → K, ∀ i,
      Ideal.Quotient.mk J (h1053LateFamilyFromCoordinates J d bas z i) = (g i).val := by
  refine ⟨fun it => (bas it.1).repr (g it.1) it.2, fun i => ?_⟩
  rw [h1053LateFamilyFromCoordinates_mk]
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using
    congrArg Subtype.val ((bas i).sum_repr (g i))

/-- Density of a nonzero principal condition on affine coordinates:
a polynomial vanishing at all its points must be the zero polynomial. -/
public theorem h1053PrincipalCondition_dense {σ : Type*} [Infinite K]
    (P Q : MvPolynomial σ K) (hP : P ≠ 0)
    (hQ : ∀ z, MvPolynomial.eval z P ≠ 0 → MvPolynomial.eval z Q = 0) : Q = 0 := by
  have hmul : P * Q = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_zero]
    by_cases hz : MvPolynomial.eval z P = 0
    · rw [hz, zero_mul]
    · rw [hQ z hz, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hP

attribute [local instance] MvPolynomial.gradedAlgebra
variable [Fintype I]

/-- A window may contain relations, provided they do not kill any
nonzero product needed by the rank argument. -/
public def h1053LowProductsSurvive (J : Ideal Poly) (B : Nat) : Prop :=
  ∀ r s, r+s ≤ B → ∀ x y,
    x ∈ layer (Ideal.Quotient.mkₐ K J) r → y ∈ layer (Ideal.Quotient.mkₐ K J) s →
    x ≠ 0 → y ≠ 0 → x*y ≠ 0

public theorem h1053LowProductsSurvive_intro {J : Ideal Poly} {B : Nat}
    (h : ∀ r s, r+s ≤ B → ∀ x y,
      x ∈ layer (Ideal.Quotient.mkₐ K J) r → y ∈ layer (Ideal.Quotient.mkₐ K J) s →
      x ≠ 0 → y ≠ 0 → x*y ≠ 0) : h1053LowProductsSurvive J B := h

/-- For a fixed Gorenstein window, all coefficients through the
top degree have the maximal-rank formula on a single nonempty principal
open in the shared coefficients of the late forms. -/
public theorem h1053CommonHilbertCoefficients_of_low_products [Infinite K]
    (J : Ideal Poly) (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N B : Nat) (hN : 2*B < N)
    (b : I → Nat) (hb : ∀ i, b i ≤ B)
    (trace : (Poly ⧸ J) →ₗ[K] K)
    (hdis : ∀ t < N, Disjoint (layer (Ideal.Quotient.mkₐ K J) t)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : Poly ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) →
      x ∈ layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N) = 1)
    (htrace : ∃ x ∈ layer (Ideal.Quotient.mkₐ K J) N, trace x ≠ 0)
    (hprod : h1053LowProductsSurvive J B)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i))) :
    let d := fun i => N-b i
    let h := fun L => Module.finrank K (F06IdealLayerQuotient J L)
    ∃ P : MvPolynomial (Σ i, G i) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ L ≤ N,
        Module.finrank K
          (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range
            (h1053LateFamilyFromCoordinates J d bas z))) L) =
          h L - ∑ i : {i // d i ≤ L}, h (L-d i.val) := by
  classical
  let d := fun i => N-b i
  let h := fun L => Module.finrank K (F06IdealLayerQuotient J L)
  let good (L : ℕ) (z : (Σ i, G i) → K) :=
    Module.finrank K (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range
      (h1053LateFamilyFromCoordinates J d bas z))) L) =
      h L - ∑ i : {i // d i ≤ L}, h (L-d i.val)
  have oneLayer (L : Fin (N+1)) :
      ∃ P : MvPolynomial (Σ i, G i) K, (∃ z, MvPolynomial.eval z P ≠ 0) ∧
        ∀ z, MvPolynomial.eval z P ≠ 0 → good L z := by
    let A := {i // d i ≤ (L : Nat)}
    let u := N - (L : Nat)
    let a (i : A) := (L : Nat)-d i.val
    let S (i : A) := Fin (h (a i))
    let R := Fin (Module.finrank K (layer (Ideal.Quotient.mkₐ K J) u))
    let (t : Nat) : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin m) K t) :=
      (Submodule.fg_iff_finiteDimensional _).mp (MvPolynomial.homogeneousSubmodule_fg (Fin m) K t)
    let s (i : A) : Module.Basis (S i) K (F06IdealLayerQuotient J (a i)) := Module.finBasis K _
    let dual : Module.Basis R K (layer (Ideal.Quotient.mkₐ K J) u) := Module.finBasis K _
    let sl (i : A) := (s i).map (h1053IdealLayerEquiv J (a i))
    let e : Fin (Fintype.card (Σ i : A, G i.val)) ≃ (Σ i : A, G i.val) :=
      (Fintype.equivFin _).symm
    have hL : (L : Nat) ≤ N := Nat.le_of_lt_succ L.isLt
    have ha (i : A) : u+a i ≤ B := by
      have hdi := i.property
      have hbi := hb i.val
      dsimp only [d] at hdi
      dsimp only [u,a,d]
      omega
    have heq (i : A) : N-(u+a i) = d i.val := by
      have hdi := i.property
      dsimp only [u,a]
      omega
    let forms (i : A) : Module.Basis (G i.val) K
        (layer (Ideal.Quotient.mkₐ K J) (N-(u+a i))) :=
      (bas i.val).map (LinearEquiv.ofEq _ _ (congrArg (layer (Ideal.Quotient.mkₐ K J)) (heq i).symm))
    have hforms (i : A) (k : G i.val) : (forms i k : Poly ⧸ J) = bas i.val k := by
      simp only [forms, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]
    obtain ⟨p, _, ⟨w,hw⟩, hr⟩ := h1053Rank_of_top_socle_of_low_products
      (Ideal.Quotient.mkₐ K J) trace e N u a dual sl forms
      (fun i => (ha i).trans (by omega)) (fun i => hprod u (a i) (ha i))
      hdis hann hdim htrace
    let incl : Fin (Fintype.card (Σ i : A, G i.val)) → (Σ i, G i) :=
      fun k => ⟨(e k).1.val, (e k).2⟩
    have hincl : Function.Injective incl := by
      intro x y hxy
      apply e.injective
      rcases ex : e x with ⟨j,k⟩
      rcases ey : e y with ⟨j',k'⟩
      change (⟨(e x).1.val, (e x).2⟩ : (Σ i, G i)) = ⟨(e y).1.val, (e y).2⟩ at hxy
      rw [ex,ey] at hxy
      have hj : j = j' := Subtype.ext (congrArg Sigma.fst hxy)
      subst j'
      exact congrArg (Sigma.mk j) (eq_of_heq (Sigma.mk.inj_iff.mp hxy).2)
    refine ⟨MvPolynomial.rename incl p, ?_, ?_⟩
    · refine ⟨Function.extend incl w (fun _ => 0), ?_⟩
      simpa only [MvPolynomial.eval_rename, Function.extend_comp hincl] using hw
    · intro z hz
      have hz' : MvPolynomial.eval (z ∘ incl) p ≠ 0 := by
        simpa only [MvPolynomial.eval_rename] using hz
      have rank := hr (z ∘ incl) hz'
      let g := h1053LateFamilyFromCoordinates J d bas z
      have hzforms (i : A) :
          (∑ k, (z ∘ incl) (e.symm ⟨i,k⟩) • (forms i k : Poly ⧸ J)) =
            Ideal.Quotient.mk J (g i.val) := by
        change _ = Ideal.Quotient.mk J (h1053LateFamilyFromCoordinates J d bas z i.val)
        rw [h1053LateFamilyFromCoordinates_mk]
        apply Finset.sum_congr rfl
        intro k _
        have hk : incl (e.symm ⟨i,k⟩) = ⟨i.val,k⟩ := by
          change (⟨(e (e.symm ⟨i,k⟩)).1.val, (e (e.symm ⟨i,k⟩)).2⟩ : (Σ i, G i)) = _
          rw [e.apply_symm_apply]
        simp only [Function.comp_apply, hk, hforms]
      have hcoeff := h1053HilbertCoeff_add_traceRank J hJ g d
        (h1053LateFamilyFromCoordinates_homogeneous J d bas z) N u L (by dsimp only [u]; omega)
        trace hdis hann hdim htrace e dual s (fun i k => (forms i k : Poly ⧸ J)) (z ∘ incl) hzforms
      simp only [sl, Module.Basis.map_apply] at rank
      dsimp only at hcoeff rank
      rw [rank, Fintype.card_sigma] at hcoeff
      simp only [R, S, Fintype.card_fin] at hcoeff
      have he := (h1053IdealLayerEquiv J (L : Nat)).finrank_eq
      have heqdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) u) = h L := by
        have hdual := h1053GradedTracePair_bijective (Ideal.Quotient.mkₐ K J) N trace hdis
          hann hdim htrace L u (by dsimp only [u]; omega)
        have hx := (LinearEquiv.ofBijective _ hdual).finrank_eq
        rw [Subspace.dual_finrank_eq] at hx
        exact hx.symm.trans he.symm
      change _ + min (Module.finrank K (layer (Ideal.Quotient.mkₐ K J) u)) (∑ i : A, h (a i)) =
        h L at hcoeff
      rw [heqdim] at hcoeff
      change Module.finrank K (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range g)) L) =
        h L - ∑ i : A, h (a i)
      rcases le_total (h L) (∑ i : A, h (a i)) with hle | hle
      · rw [min_eq_left hle] at hcoeff
        omega
      · rw [min_eq_right hle] at hcoeff
        omega
  choose p hw hp using oneLayer
  obtain ⟨z,hz⟩ := existsCommonNonvanishing Finset.univ p (fun L _ => hw L)
  let P := ∏ L ∈ (Finset.univ : Finset (Fin (N+1))), p L
  have hnz : MvPolynomial.eval z P ≠ 0 := (evalProductNeZeroIff Finset.univ p z).mpr hz
  refine ⟨P, ?_, ⟨z,hnz⟩, ?_⟩
  · intro hzP
    exact hnz (by rw [hzP,map_zero])
  · intro y hy L hL
    exact hp ⟨L, Nat.lt_succ_of_le hL⟩ y
      ((evalProductNeZeroIff Finset.univ p y).mp hy _ (Finset.mem_univ _))

set_option maxHeartbeats 700000 in
/-- The fixed Gorenstein window theorem for a nonempty list:
one common principal open realizes the positively truncated product
in every degree of the actual quotient. -/
public theorem h1053TruncatedHilbertSeries_of_low_products [Infinite K] [Nonempty I]
    (J : Ideal Poly) (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N B : Nat) (hN : 2*B < N)
    (b : I → Nat) (hb : ∀ i, b i ≤ B)
    (trace : (Poly ⧸ J) →ₗ[K] K)
    (hdis : ∀ t < N, Disjoint (layer (Ideal.Quotient.mkₐ K J) t)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : Poly ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) →
      x ∈ layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N) = 1)
    (htrace : ∃ x ∈ layer (Ideal.Quotient.mkₐ K J) N, trace x ≠ 0)
    (hprod : h1053LowProductsSurvive J B)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (H : Polynomial ℤ) (hH : ∀ t, H.coeff t = Module.finrank K (F06IdealLayerQuotient J t)) :
    let d := fun i => N-b i
    let Q := H * ∏ i : I, (1 - Polynomial.X ^ d i)
    ∃ P : MvPolynomial (Σ i, G i) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) T) =
          if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  classical
  let d := fun i => N-b i
  let h := fun L => Module.finrank K (F06IdealLayerQuotient J L)
  let Q := H * ∏ i : I, (1 - Polynomial.X ^ d i)
  let load T := ∑ i : {i // d i ≤ T}, h (T-d i.val)
  have hraw (t : Nat) (ht : t ≤ N) : Q.coeff t = (h t : ℤ) - (load t : ℤ) := by
    change (H * ∏ i : I, (1 - Polynomial.X ^ (N-b i))).coeff t = _
    rw [lateProductCoefficient Finset.univ b H hN (fun i _ => hb i) ht, hH]
    congr 1
    have hw (j : Nat) : H.coeff j = (h j : ℤ) := hH j
    simp only [hw]
    dsimp only [load]
    rw [Nat.cast_sum, ← Finset.sum_subtype (Finset.univ.filter (fun i : I => d i ≤ t))
      (fun i => by simp) (fun i => (h (t-d i) : ℤ))]
    rw [Finset.sum_filter]
  have htop : h N = 1 := (h1053IdealLayerEquiv J N).finrank_eq.trans hdim
  obtain ⟨i⟩ := ‹Nonempty I›
  let active : {i // d i ≤ N} := ⟨i, Nat.sub_le _ _⟩
  have hpos : 0 < h (N-d i) := by
    by_contra! hz
    have hx := f06PolynomialQuotientZeroAbove J (Nat.sub_le N (d i)) (Nat.eq_zero_of_le_zero hz)
    exact (by decide : (1 : Nat) ≠ 0) (htop.symm.trans hx)
  have hload : 1 ≤ load N := by
    change 1 ≤ ∑ j : {j // d j ≤ N}, h (N-d j.val)
    have hle : h (N-d active.val) ≤ ∑ j : {j // d j ≤ N}, h (N-d j.val) :=
      Finset.single_le_sum (f := fun j : {j // d j ≤ N} => h (N-d j.val))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ active)
    exact hpos.trans_le hle
  have hstop : Q.coeff N ≤ 0 := by
    rw [hraw N le_rfl, htop]
    omega
  obtain ⟨P,hP,hex,hall⟩ := h1053CommonHilbertCoefficients_of_low_products J hJ N B hN b hb
    trace hdis hann hdim htrace hprod bas
  refine ⟨P,hP,hex,?_⟩
  intro z hz T
  let Jz := J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))
  have hall' (t : Nat) (ht : t ≤ N) :
      Module.finrank K (F06IdealLayerQuotient Jz t) = h t - load t := hall z hz t ht
  change Module.finrank K (F06IdealLayerQuotient Jz T) =
    if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0
  split
  · rename_i hgood
    have hT : T ≤ N := by
      by_contra! hl
      exact (not_lt_of_ge hstop) (hgood ⟨N, by omega⟩)
    rw [hall' T hT, hraw T hT]
    omega
  · rename_i hbad
    have hzAt (t : Nat) (ht : t ≤ N) (hq : Q.coeff t ≤ 0) :
        Module.finrank K (F06IdealLayerQuotient Jz t) = 0 := by
      rw [hall' t ht]
      rw [hraw t ht] at hq
      omega
    by_cases hT : N ≤ T
    · exact f06PolynomialQuotientZeroAbove Jz hT (hzAt N le_rfl hstop)
    · push Not at hbad
      obtain ⟨j,hj⟩ := hbad
      have hjT : (j : Nat) ≤ T := Nat.le_of_lt_succ j.isLt
      exact f06PolynomialQuotientZeroAbove Jz hjT (hzAt j (by omega) hj)

/-- The original free-window interface for the coefficients through the socle. -/
public theorem h1053FreeWindow_commonHilbertCoefficients [Infinite K]
    (J : Ideal Poly) (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N B : Nat) (hN : 2*B < N)
    (b : I → Nat) (hb : ∀ i, b i ≤ B)
    (trace : (Poly ⧸ J) →ₗ[K] K)
    (hdis : ∀ t < N, Disjoint (layer (Ideal.Quotient.mkₐ K J) t)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : Poly ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) →
      x ∈ layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N) = 1)
    (htrace : ∃ x ∈ layer (Ideal.Quotient.mkₐ K J) N, trace x ≠ 0)
    (hfree : ∀ d ≤ B, ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin m) K d, p ∈ J → p = 0)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i))) :
    let d := fun i => N-b i
    let h := fun L => Module.finrank K (F06IdealLayerQuotient J L)
    ∃ P : MvPolynomial (Σ i, G i) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ L ≤ N,
        Module.finrank K
          (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range
            (h1053LateFamilyFromCoordinates J d bas z))) L) =
          h L - ∑ i : {i // d i ≤ L}, h (L-d i.val) := by
  have hp : h1053LowProductsSurvive J B := by
    intro r s hrs x y hx hy hx0 hy0
    apply h1053ImageLayer_mul_ne_zero_of_free (Ideal.Quotient.mkₐ K J) hx hy hx0 hy0
    intro p hmem hp0
    exact hfree (r+s) hrs p hmem (Ideal.Quotient.eq_zero_iff_mem.mp hp0)
  exact h1053CommonHilbertCoefficients_of_low_products J hJ N B hN b hb
    trace hdis hann hdim htrace hp bas

/-- The original free-window formula in all degrees. -/
public theorem h1053FreeWindow_truncatedHilbertSeries [Infinite K] [Nonempty I]
    (J : Ideal Poly) (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N B : Nat) (hN : 2*B < N)
    (b : I → Nat) (hb : ∀ i, b i ≤ B)
    (trace : (Poly ⧸ J) →ₗ[K] K)
    (hdis : ∀ t < N, Disjoint (layer (Ideal.Quotient.mkₐ K J) t)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : Poly ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) →
      x ∈ layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N) = 1)
    (htrace : ∃ x ∈ layer (Ideal.Quotient.mkₐ K J) N, trace x ≠ 0)
    (hfree : ∀ d ≤ B, ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin m) K d, p ∈ J → p = 0)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (H : Polynomial ℤ) (hH : ∀ t, H.coeff t = Module.finrank K (F06IdealLayerQuotient J t)) :
    let d := fun i => N-b i
    let Q := H * ∏ i : I, (1 - Polynomial.X ^ d i)
    ∃ P : MvPolynomial (Σ i, G i) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) T) =
          if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  have hp : h1053LowProductsSurvive J B := by
    intro r s hrs x y hx hy hx0 hy0
    apply h1053ImageLayer_mul_ne_zero_of_free (Ideal.Quotient.mkₐ K J) hx hy hx0 hy0
    intro p hmem hp0
    exact hfree (r+s) hrs p hmem (Ideal.Quotient.eq_zero_iff_mem.mp hp0)
  exact h1053TruncatedHilbertSeries_of_low_products J hJ N B hN b hb
    trace hdis hann hdim htrace hp bas H hH

/-- Boundary case: first relations may occur in degree B but no
product of two nonzero forms of positive degrees belongs to that
relation space. The conclusion is the whole positively truncated row. -/
public theorem h1053FirstRelation_truncatedHilbertSeries [Infinite K] [Nonempty I]
    (J : Ideal Poly) (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N B : Nat) (hN : 2*B < N)
    (b : I → Nat) (hb : ∀ i, b i ≤ B)
    (trace : (Poly ⧸ J) →ₗ[K] K)
    (hdis : ∀ t < N, Disjoint (layer (Ideal.Quotient.mkₐ K J) t)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : Poly ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) →
      x ∈ layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N) = 1)
    (htrace : ∃ x ∈ layer (Ideal.Quotient.mkₐ K J) N, trace x ≠ 0)
    (hfree : ∀ d < B, ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin m) K d, p ∈ J → p = 0)
    (havoid : ∀ a b, 0 < a → 0 < b → a+b = B →
      ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin m) K a,
      ∀ q ∈ MvPolynomial.homogeneousSubmodule (Fin m) K b,
      p*q ∈ J → p = 0 ∨ q = 0)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (H : Polynomial ℤ) (hH : ∀ t, H.coeff t = Module.finrank K (F06IdealLayerQuotient J t)) :
    let d := fun i => N-b i
    let Q := H * ∏ i : I, (1 - Polynomial.X ^ d i)
    ∃ P : MvPolynomial (Σ i, G i) K, P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) T) =
          if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  have hp : h1053LowProductsSurvive J B := by
    intro r s hrs x y hx hy hx0 hy0
    apply h1053ImageLayer_mul_ne_zero_of_first_relation_avoidance
      (Ideal.Quotient.mkₐ K J) hrs hx hy hx0 hy0
    · intro t ht p hmem hp0
      exact hfree t ht p hmem (Ideal.Quotient.eq_zero_iff_mem.mp hp0)
    · intro a b ha hb hab p hmp q hmq hzero
      exact havoid a b ha hb hab p hmp q hmq (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  exact h1053TruncatedHilbertSeries_of_low_products J hJ N B hN b hb
    trace hdis hann hdim htrace hp bas H hH

#print axioms h1053FreeWindow_commonHilbertCoefficients
#print axioms h1053FreeWindow_truncatedHilbertSeries
#print axioms h1053FirstRelation_truncatedHilbertSeries
#print axioms h1053PrincipalCondition_dense

end

/-- Avoidance checked after extension of the coefficient field implies
the corresponding first-relation condition over the original field. -/
public theorem h1053FirstRelationAvoidance_descends
    {K L : Type*} [Field K] [Field L] (f : K →+* L) {m : Nat}
    (J : Ideal (MvPolynomial (Fin m) K)) (B : Nat)
    (hex : ∀ a b, 0 < a → 0 < b → a+b = B →
      ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin m) L a,
      ∀ q ∈ MvPolynomial.homogeneousSubmodule (Fin m) L b,
      p*q ∈ J.map (MvPolynomial.map f) → p = 0 ∨ q = 0) :
    ∀ a b, 0 < a → 0 < b → a+b = B →
      ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin m) K a,
      ∀ q ∈ MvPolynomial.homogeneousSubmodule (Fin m) K b,
      p*q ∈ J → p = 0 ∨ q = 0 := by
  intro a b ha hb hab p hp q hq hmem
  have hpL : (MvPolynomial.map f p).IsHomogeneous a := MvPolynomial.IsHomogeneous.map hp f
  have hqL : (MvPolynomial.map f q).IsHomogeneous b := MvPolynomial.IsHomogeneous.map hq f
  have hmL : MvPolynomial.map f p * MvPolynomial.map f q ∈ J.map (MvPolynomial.map f) := by
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ hmem
  have hinj := MvPolynomial.map_injective (σ := Fin m) f f.injective
  rcases hex a b ha hb hab _ hpL _ hqL hmL with h | h
  · exact Or.inl (hinj (h.trans (map_zero (MvPolynomial.map f)).symm))
  · exact Or.inr (hinj (h.trans (map_zero (MvPolynomial.map f)).symm))

#print axioms h1053FirstRelationAvoidance_descends

/-- In four variables the dimension of homogeneous forms is
`(degree + 3).choose 3`. For two positive degrees with fixed sum, the
sum of these dimensions is largest at an endpoint. -/
public theorem h1053FourVariableProduct_endpoint (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (a+3).choose 3 + (b+3).choose 3 ≤ 4 + (a+b+2).choose 3 := by
  have ordered (s : Nat) : ∀ t, 0 < s → s ≤ t →
      (s+3).choose 3 + (t+3).choose 3 ≤ 4 + (s+t+2).choose 3 := by
    induction s with
    | zero => intro t h _; omega
    | succ s ih =>
      intro t _ hst
      by_cases hs : s = 0
      · subst s
        rw [show 0+1+t+2 = t+3 by omega]
        have h4 : (4 : Nat).choose 3 = 4 := by decide
        change (4 : Nat).choose 3 + (t+3).choose 3 ≤ 4 + (t+3).choose 3
        rw [h4]
      · have hmove := ih (t+1) (Nat.pos_of_ne_zero hs) (by omega)
        have hw := Nat.choose_le_choose 2 (show s+3 ≤ t+3 by omega)
        rw [show s+(t+1)+2 = s+1+t+2 by omega] at hmove
        have hs' : (s+1+3).choose 3 = (s+3).choose 2 + (s+3).choose 3 := by
          simpa only [show (s+3).succ = s+1+3 by omega] using Nat.choose_succ_succ (s+3) 2
        have ht' : (t+1+3).choose 3 = (t+3).choose 2 + (t+3).choose 3 := by
          simpa only [show (t+3).succ = t+1+3 by omega] using Nat.choose_succ_succ (t+3) 2
        omega
  by_cases hab : a ≤ b
  · exact ordered a b ha hab
  · simpa only [Nat.add_comm b a, Nat.add_comm ((b+3).choose 3) ((a+3).choose 3)] using
      ordered b a hb (Nat.le_of_not_ge hab)

/-- The strict dimension budget needed for the four-plane avoidance
incidence, with an extra margin for the smallest allowed degree.
This only verifies the numerical comparison, not the incidence geometry. -/
public theorem h1053FourVariableProduct_dimensionMargin (a b : Nat)
    (ha : 0 < a) (hb : 0 < b) (hδ : 3 ≤ a+b) :
    (a+3).choose 3 + (b+3).choose 3 + 6 ≤ (a+b+3).choose 3 := by
  have h := h1053FourVariableProduct_endpoint a b ha hb
  have hd := Nat.choose_succ_succ (a+b+2) 2
  have h2 := Nat.choose_le_choose 2 (show 5 ≤ a+b+2 by omega)
  have h10 : (5 : Nat).choose 2 = 10 := by decide
  rw [h10] at h2
  change (a+b+3).choose 3 = (a+b+2).choose 2 + (a+b+2).choose 3 at hd
  omega

#print axioms h1053FourVariableProduct_dimensionMargin

end PublicationFormalization.H1053
