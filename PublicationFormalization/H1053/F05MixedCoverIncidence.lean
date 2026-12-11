module

public import PublicationFormalization.H1053.F05BilinearCoverIncidence
public import PublicationFormalization.H1053.F05CoverTransport
import Lean.Elab.Tactic.Omega

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

universe k t

private noncomputable def mixedTensor {K : Type k} [Field K] {n : Nat}
    (cap : F06Exponent n) {I : Type t} [DecidableEq I] (a : I → Nat) (u : Nat) :
    F05SocleConditionIndex cap a → F05SocleCoefficientIndex cap u a → F06LayerIndex cap u → K := by
  classical
  exact fun r j w => f05MixedSocleConstraints cap a u (Pi.single w 1) r j

private theorem mixedTensor_at {K L : Type*} [Field K] [Field L] [Algebra K L] {n : Nat}
    (cap : F06Exponent n) {I : Type*} [Fintype I] [DecidableEq I] (a : I → Nat) (u : Nat)
    (w : F06LayerIndex cap u → L) :
    f05EnvelopeMatrix (fun r c j => mixedTensor (K := K) cap a u r j c) w =
      f05MixedSocleConstraints cap a u w := by
  classical
  funext r j
  rcases r with ⟨i,r⟩
  rcases j with ⟨h,j⟩
  by_cases e : i=h
  · subst h
    simp only [f05EnvelopeMatrix,mixedTensor,f05MixedSocleConstraints,
      Matrix.blockDiagonal'_apply_eq,f05SocleBlock]
    by_cases h : r.val≤j.val
    · simp only [dite_eq_left h]
      let q : F06LayerIndex cap u := ⟨j.val-r.val,f05SocleDifference_mem cap (a i) u r j h⟩
      rw [Finset.sum_eq_single q]
      · rw [Pi.single_eq_same,map_one,one_mul]
      · intro b _ hb
        change algebraMap K L ((Pi.single b (1 : K) : F06LayerIndex cap u → K) q)*w b = 0
        rw [Pi.single_eq_of_ne (Ne.symm hb),map_zero,zero_mul]
      · simp
    · simp [h]
  · simp [f05EnvelopeMatrix,mixedTensor,f05MixedSocleConstraints,
      Matrix.blockDiagonal'_apply_ne _ _ _ e]

/-- The incidence principle applies to the actual mixed socle equations.
The bound is on the combined block rank at a single dual vector, not on
independent or separately specialized annihilators. -/
public theorem f05LayerCoverPoint_of_affineRankCost {K : Type k}
    [Field K] [CharZero K] [Infinite K] {n : Nat}
    (cap : F06Exponent n) {I : Type t} [Fintype I] [DecidableEq I] (a : I → Nat) (u : Nat)
    (bound : ∀ (L : Type (max k t)) [Field L] [Algebra K L] (w : F06LayerIndex cap u → L),
      w≠0 → IntermediateField.adjoin K (Set.range w)=⊤ →
      (Algebra.trdeg K L).toNat ≤ (f05MixedSocleConstraints cap a u w).rank) :
    F05LayerCoverPoint K cap u a := by
  classical
  let T := mixedTensor (K := K) cap a u
  let _ : LinearOrder (F06LayerIndex cap u) :=
    LinearOrder.lift' (Fintype.equivFin _ : F06LayerIndex cap u → _) (Fintype.equivFin _).injective
  obtain ⟨z,hz⟩ := f05Bilinear_fullColumnRank_of_cost T (fun L _ _ w hn hg => by
    rw [mixedTensor_at cap a u]
    exact bound L w hn hg)
  let A := f05EnvelopeMatrix T z
  have hk : Function.Injective A.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hd := A.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hd
    change A.rank = _ at hz
    omega
  refine ⟨z,fun w hw he => hw (hk ?_)⟩
  have hs : A.mulVec w = (f05MixedSocleConstraints cap a u w).mulVec z := by
    rw [←mixedTensor_at (K := K) cap a u w]
    funext c
    simp only [A,T,Matrix.mulVec,dotProduct,f05EnvelopeMatrix,Algebra.algebraMap_self,RingHom.id_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  change A.mulVec w = A.mulVec 0
  rw [hs,Matrix.mulVec_zero,he]

#print axioms f05LayerCoverPoint_of_affineRankCost

end PublicationFormalization.H1053
