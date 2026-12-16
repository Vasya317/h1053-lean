module

public import PublicationFormalization.H1053.FixedRegularSocle
public import PublicationFormalization.H1053.LowProductsManuscriptScopeR2
public import PublicationFormalization.H1053.PrimeEarlyWindowManuscript
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace PublicationFormalization.H1053

open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

set_option maxHeartbeats 800000 in
/-- Full fixed-base first-relation avoidance theorem: the socle and the
trace come from the given regular sequence, the product condition is
over the algebraic closure, and the final finite list may be empty. -/
public theorem h1053FixedAvoidProducts_manuscript (cs : List Nat)
    (_n : 3 ≤ cs.length) (G : Fin cs.length → MvPolynomial (Fin cs.length) K)
    (hg : ∀ i, (G i).IsHomogeneous (cs[i.val]+1))
    (_hdeg : ∀ i : Fin cs.length, 2 ≤ cs[i.val]+1)
    (hr : RingTheory.Sequence.IsRegular (MvPolynomial (Fin cs.length) K) (List.ofFn G))
    (δ : Nat) (hmin : ∀ i : Fin cs.length, δ ≤ cs[i.val]+1) (hN : 2*δ < cs.sum)
    (b : I → Nat) (hb : ∀ i, b i ≤ δ)
    (havoid : ∀ a c, 0 < a → 0 < c → a+c = δ →
      ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin cs.length) (AlgebraicClosure K) a,
      ∀ q ∈ MvPolynomial.homogeneousSubmodule (Fin cs.length) (AlgebraicClosure K) c,
      p*q ∈ (Ideal.span (Set.range G)).map (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) →
      p=0 ∨ q=0) :
    let J := Ideal.span (Set.range G)
    letI : FiniteDimensional K (MvPolynomial (Fin cs.length) K ⧸ J) :=
      (h1053FixedRegular_artinian_trace cs G hg hr).1
    let N := cs.sum
    let d (i : I) := N-b i
    let A := h1053ImageLayer (Ideal.Quotient.mkₐ K J)
    let bas (i : I) := Module.finBasis K (A (d i))
    let Q := h1053WindowBaseSeries J N * ∏ i : I, (1-Polynomial.X^(d i))
    ∃ P : MvPolynomial (Σ i, Fin (Module.finrank K (A (d i)))) K,
      P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) T) =
          if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  classical
  let R := MvPolynomial (Fin cs.length) K
  let J := Ideal.span (Set.range G)
  let N := cs.sum
  let π := Ideal.Quotient.mkₐ K J
  let A := h1053ImageLayer π
  have hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin cs.length) K) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨cs[i.val]+1,hg i⟩
  have info := h1053FixedRegular_artinian_trace cs G hg hr
  let _ : FiniteDimensional K (R ⧸ J) := info.1
  obtain ⟨trace, t, ht, ht₁⟩ := info.2
  have hdim : Module.finrank K (A N) = 1 := (h1053FixedRegular_top_and_above cs G hg hr).1
  have hann (x : R ⧸ J) (hx : ∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j)=0) : x ∈ A N := by
    have h := (h1053VariableSocle_mem J x).mpr hx
    rwa [h1053FixedRegular_socle cs G hg hr] at h
  have hdis (d : Nat) (h : d < N) : Disjoint (A d) (A N) :=
    h1053ImageLayers_disjoint J hJ (ne_of_lt h)
  have hfree (d : Nat) (hd : d < δ) (p : R)
      (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin cs.length) K d) (hz : π p=0) : p=0 :=
    h1053IdealNoEarlyRelations δ G (fun i => cs[i.val]+1) hg hmin hd hp
      (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hav := h1053FirstRelationAvoidance_descends (algebraMap K (AlgebraicClosure K)) J δ havoid
  have hprod : h1053LowProductsSurvive J δ := h1053LowProductsSurvive_intro (by
    intro r s hrs x y hx hy hx₀ hy₀
    apply h1053ImageLayer_mul_ne_zero_of_first_relation_avoidance π hrs hx hy hx₀ hy₀ hfree
    intro a c ha hc hac p hp q hq hz
    exact hav a c ha hc hac p hp q hq (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  exact h1053LowProductsFullFiniteListR2 J hJ N δ hN b hb trace hdis hann hdim
    ⟨t,ht,ht₁.trans_ne one_ne_zero⟩ hprod (fun i => Module.finBasis K (A (N-b i)))
    (h1053WindowBaseSeries J N) (h1053WindowBaseSeries_coeff J hJ N hann)

#print axioms h1053FixedAvoidProducts_manuscript

end PublicationFormalization.H1053
