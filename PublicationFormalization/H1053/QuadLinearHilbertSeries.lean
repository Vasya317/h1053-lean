module

public import PublicationFormalization.H1053.QuadLinearPropagation
public import PublicationFormalization.H1053.F05CoverLateRank
public import PublicationFormalization.H1053.F05MixedCoverIncidence
public import PublicationFormalization.H1053.F06JointFiniteVerifiedRanges
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped BigOperators IntermediateField.algebraAdjoinAdjoin

universe k t

/-- Maximal rank in the actual quadratic quotient for every fixed list
in a middle layer. Multipliers in inactive blocks are omitted and the
direct padding used for surjectivity is removed before taking the rank. -/
public theorem quadLinear_middleRank {K : Type k} {I : Type t}
    [Field K] [CharZero K] [Infinite K] [Fintype I] {n B u : Nat}
    (hN : 2*B<n) (hu : B<2*u) (huB : u<B) (b : I → Nat) (hb : ∀ i, b i≤B) :
    F06LateRankWitness K (List.replicate n 1) b (n-u) := by
  classical
  let cs := List.replicate n 1
  have hn : cs.sum=n := by simp [cs]
  change F06LateRankWitness K cs b (n-u)
  rw [← hn]
  apply f06LateRankWitness_add_inactive cs b u (by omega)
  let J := {i : I // u≤b i}
  let a (i : J) := b i.val-u
  have hdeg : (fun i : J => u+a i)=(fun i => b i.val) :=
    funext (fun i => Nat.add_sub_of_le i.property)
  rw [← hdeg]
  apply f05LateRankWitness_of_completedCover cs u a (by omega) (fun i => by
    have h := hb i.val
    dsimp only [a]
    omega)
  intro h
  dsimp only
  intro hload
  let cap := exponentOfList cs.length cs
  let ap := f05AppendDirectMultipliers a h
  change F05LayerCoverPoint K cap u ap
  have hcap (i : Fin cs.length) : cap i≤1 := by
    have hm : cap i∈List.ofFn (fun j=>cap j) := List.mem_ofFn.mpr ⟨i,rfl⟩
    change cap i∈List.ofFn (fun j=>exponentOfList cs.length cs j) at hm
    rw [listOfExponent rfl] at hm
    exact (List.mem_replicate.mp hm).2.le
  have hx : B-u+u=B := Nat.sub_add_cancel huB.le
  have hbase : quadLinearN (B-u) u≤f06Weight cap := by
    rw [quadLinearN,show u+(B-u)=B by omega,show f06Weight cap=n from
      (f06Weight_capsList cs).trans hn]
    omega
  have hdeg' (i : J ⊕ Fin h) : ap i≤B-u := by
    rcases i with i | i
    · exact Nat.sub_le_sub_right (hb i.val) _
    · exact Nat.zero_le _
  let H := Fintype.card (F06LayerIndex cap u)
  let M (i : J ⊕ Fin h) := Fintype.card (F06LayerIndex cap (ap i))
  have hs : H≤∑ i,M i := by
    rw [show (∑ i,M i)=Fintype.card (F05SocleConditionIndex cap ap) by rw [Fintype.card_sigma],
      f05AppendDirectColumnCard]
    exact hload
  have hH : 0<H := by
    change 0<Fintype.card (F06LayerIndex (exponentOfList cs.length cs) u)
    rw [f06BaselineLayer_card]
    exact f06BaselineCount_positive _ _ (by omega)
  apply f05LayerCoverPoint_of_affineRankCost
  intro L _ _ w _ hg
  let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w)) L := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hg, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have ht : (Algebra.trdeg K L).toNat=f05CoefficientTrdeg K w := by
    have he := trdeg_add_eq K (Algebra.adjoin K (Set.range w)) (A:=L)
    rw [trdeg_eq_zero (R:=Algebra.adjoin K (Set.range w)) (A:=L),add_zero] at he
    exact congrArg Cardinal.toNat he.symm
  rw [ht,f05MixedSocleConstraints_rank]
  let R (i : J ⊕ Fin h) := (f06LayerProductMatrix cap (ap i) (ap i+u) (f06LayerRepresentative cap u w)).rank
  let D := f05CoefficientTrdeg K w
  have hi (i : J ⊕ Fin h) : M i*D≤R i*H := by
    have hg₀ : w∈F05NormalizedRankSublevel L cap (ap i) u (R i) (M i) := Nat.le_refl _
    have hg₁ := f05RankSublevel_mono_source (L:=L) cap (ap i) (B-u) u (R i) (M i) (hdeg' i) hg₀
    exact quadLinear_rankSublevel_all (K:=K) (by omega) (by omega) cap hcap hbase _ _ w hg₁
  have htotal : D≤∑ i,R i := by
    apply Nat.le_of_mul_le_mul_left _ hH
    calc
      H*D ≤ (∑ i,M i)*D := Nat.mul_le_mul_right D hs
      _ = ∑ i,M i*D := Finset.sum_mul ..
      _ ≤ ∑ i,R i*H := Finset.sum_le_sum fun i _ => hi i
      _ = H*(∑ i,R i) := by rw [← Finset.sum_mul,Nat.mul_comm]
  refine htotal.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [show R i=(f06LayerProductMatrix cap (ap i) (ap i+u) (f06LayerRepresentative cap u w)).rank from rfl,
    Nat.add_comm (ap i) u]

/-- QUAD-FULL: for any finite list of late forms and any declared bound
`B` with `2B<n`, the exact positive-truncated Hilbert series holds on a
nonempty open, both over the squarefree base and for jointly general
regular quadratic forms. No fixed `B≤9` or threshold T1 is assumed. -/
public theorem h1053QuadraticFull {K : Type k} {I : Type t}
    [Field K] [CharZero K] [Infinite K] [Fintype I] (n B : Nat) (hN : 2*B<n)
    (b : I → Nat) (hb : ∀ i,b i≤B) :
    F06MixedHilbertSumFormula K (List.replicate n 1) b ∧
      F06JointRegularHilbertFormula K (List.replicate n 1) b := by
  classical
  let cs := List.replicate n 1
  have hsum : cs.sum=n := by simp [cs]
  have hprod : F06MonomialHilbertProductFormula K cs b := by
    by_cases hI : (Finset.univ : Finset I).Nonempty
    · let B₀ := (Finset.univ : Finset I).sup' hI b
      have hbound : ∀ i,b i≤B₀ := fun i => Finset.le_sup' b (Finset.mem_univ i)
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' hI b
      change B₀=b i at hi
      have hB₀ : B₀≤B := hi ▸ hb i
      apply f06GenericHilbertSeries_of_middleWitnesses cs b B₀ (by omega) hbound ⟨i,hi.symm⟩
      intro u hu huB _
      rw [hsum]
      exact quadLinear_middleRank (by omega) hu huB b hbound
    · apply f06GenericHilbertSeries_boundedByTwo cs b 0 (by omega) ?_ (by decide)
      intro i
      exact (hI ⟨i,Finset.mem_univ i⟩).elim
  obtain ⟨p,hp,hform⟩ := hprod
  have hsumFormula : F06MixedHilbertSumFormula K cs b := ⟨p,hp,fun x hx T =>
    (hform x hx T).trans (f06Baseline_positiveTruncation_product_eq_sum cs b (by omega) hb T)⟩
  exact ⟨hsumFormula,f06MonomialHilbertSum_to_jointRegular cs b B (by omega) hb hsumFormula⟩

#print axioms quadLinear_middleRank
#print axioms h1053QuadraticFull

end PublicationFormalization.H1053
