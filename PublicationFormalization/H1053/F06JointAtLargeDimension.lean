module

public import PublicationFormalization.H1053.F06JointLateTransfer
public import PublicationFormalization.H1053.F05LargeDimensionLateRank
import all PublicationFormalization.H1053.F06IdealLayer -- unfold the exact public ideal presentation

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K ι : Type*} [Field K]

private theorem powerIdeal_full (cs : List Nat) :
    (f06CapIdeal (exponentOfList cs.length cs) : Ideal (MvPolynomial (Fin cs.length) K)) =
      Ideal.span (Set.range (f06PurePower (fun i : Fin cs.length => cs[i.val]+1))) := by
  have hcap (i : Fin cs.length) : exponentOfList cs.length cs i = cs[i.val] := by
    simp [exponentOfList]
  rw [f06CapIdeal_eq]
  congr 1
  ext p
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,by simp only [f06PurePower,hcap i]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,by simp only [f06PurePower,hcap i]⟩

/-- A certified fixed monomial-base formula in product form. -/
@[expose] public def F06MonomialHilbertProductFormula (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (cs : List Nat) (b : ι → Nat) : Prop :=
  let c := exponentOfList cs.length cs
  let d (i : ι) := cs.sum-b i
  let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum-b i))
  ∃ p : MvPolynomial (F06CoefficientIndex c d) K,
    (∃ x, MvPolynomial.eval x p ≠ 0) ∧ ∀ x, MvPolynomial.eval x p ≠ 0 →
      ∀ T, Module.finrank K
        (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations c T (f06FamilyFromCoefficients c d x)) =
        if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0

/-- The same Hilbert formula in the ordinary joint coefficient space. -/
@[expose] public def F06JointHilbertProductFormula (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (cs : List Nat) (b : ι → Nat) : Prop :=
    let d := f06JointDegrees cs b
    let cap := f06WideCap cs.length (cs.sum+1)
    let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum-b i))
    ∃ p : MvPolynomial (F06CoefficientIndex cap d) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧ ∀ y, MvPolynomial.eval y p ≠ 0 →
        let J := Ideal.span (Set.range (f06FamilyFromCoefficients cap d y))
        ∀ T, Module.finrank K (F06IdealLayerQuotient J T) =
          if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0

/-- Use any actual fixed-base certificate as the specialization for the
joint theorem. The source formula may come from a finite replay or an
arbitrary-dimension proof; no extra rank premise is introduced. -/
public theorem f06MonomialHilbertProduct_to_joint [Fintype ι]
    (cs : List Nat) (b : ι → Nat) (B : Nat) (hN : 2*B < cs.sum) (hb : ∀ i, b i ≤ B)
    (hFixed : F06MonomialHilbertProductFormula K cs b) : F06JointHilbertProductFormula K cs b := by
  classical
  let N := cs.sum
  let c := exponentOfList cs.length cs
  let d0 (i : Fin cs.length) := cs[i.val]+1
  let d1 (i : ι) := N-b i
  have hbound : ∀ a ∈ cs, a+1 ≤ cs.sum+1 := fun _ => f06BaseDegree_le_socleSucc cs
  obtain ⟨p,⟨x,hx⟩,hMon⟩ := hFixed
  let w := f06FamilyFromCoefficients c d1 x
  have hw := f06FamilyFromCoefficients_homogeneous c d1 x
  apply f06JointLateTransfer_all cs b B hN hb hbound w hw
  · intro T
    have h := hMon x hx T
    change Module.finrank K (F06IdealLayerQuotient (f06CapIdeal c ⊔ Ideal.span (Set.range w)) T) = _ at h
    rw [powerIdeal_full cs] at h
    exact h
  · have hzero : Module.finrank K
        (MvPolynomial.homogeneousSubmodule (Fin cs.length) K (N+1) ⧸ f06IdealDegreeRelations c (N+1) w) = 0 := by
      rw [(f06IdealDegreeEquiv c (N+1) w d1 hw).finrank_eq,Submodule.finrank_quotient,
        Module.finrank_fintype_fun_eq_card,f06BaselineLayer_card,
        f06BaselineCount_zero_above cs _ (Nat.lt_succ_self _),Nat.zero_sub]
    change Module.finrank K (F06IdealLayerQuotient (f06CapIdeal c ⊔ Ideal.span (Set.range w)) (N+1)) = 0 at hzero
    rw [powerIdeal_full cs] at hzero
    exact hzero

/-- The arbitrary-bound theorem above T1 in the joint coefficient space. -/
public theorem f06JointHilbert_largeDimension [Infinite K] [CharZero K] [Fintype ι]
    (cs : List Nat) (b : ι → Nat) (B : Nat) (hc : ∀ c ∈ cs, 1 ≤ c)
    (hB : 3 ≤ B) (hb : ∀ i, b i ≤ B) (hn : B^2+3*B < 2*cs.length+1) :
    F06JointHilbertProductFormula K cs b := by
  have hSum : (∑ i : Fin cs.length, cs[i.val]) = cs.sum := by
    rw [← List.sum_ofFn,List.ofFn_getElem]
  have hLen : cs.length ≤ cs.sum := by
    calc
      cs.length = ∑ _ : Fin cs.length, (1 : Nat) := by simp
      _ ≤ ∑ i : Fin cs.length, cs[i.val] := Finset.sum_le_sum
        (fun i _ => hc _ (List.getElem_mem i.isLt))
      _ = cs.sum := hSum
  have hSq : 3*B ≤ B^2 := by simpa only [pow_two] using Nat.mul_le_mul_right B hB
  exact f06MonomialHilbertProduct_to_joint cs b B (by omega) hb
    (f06GenericHilbertSeries_largeDimension (K := K) cs b B hc hB hb hn)

end PublicationFormalization.H1053
