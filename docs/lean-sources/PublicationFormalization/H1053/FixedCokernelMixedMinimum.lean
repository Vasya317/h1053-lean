module

public import PublicationFormalization.H1053.ResidualCapacityExactMinimum
public import PublicationFormalization.H1053.FixedCokernelKernelProducts
import Lean.Elab.Tactic.Omega

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K] {n : Nat}

/-- Matrix rank is exactly the rank of the actual homogeneous multiplication
map under the verified quotient-layer coordinate equivalences. -/
public theorem h1053FixedCokernel_capMul_rank (cap : F06Exponent n) (u d : Nat)
    (w : F06LayerIndex cap d → K) :
    Module.finrank K (h1053GradedMultiply (f06CapLayer K cap) (f06CapLayer_mul K cap) u d
      (f06CapLayerEquiv K cap d w)).range =
      (f06LayerProductMatrix cap u (u+d) (f06LayerRepresentative cap d w)).rank := by
  let e := f06CapLayerEquiv K cap u
  let f := f06CapLayerEquiv K cap (u+d)
  let P := f06LayerRepresentative cap d w
  let M := (f06LayerProductMatrix cap u (u+d) P).mulVecLin
  let L := h1053GradedMultiply (f06CapLayer K cap) (f06CapLayer_mul K cap) u d
    (f06CapLayerEquiv K cap d w)
  have hp : P.IsHomogeneous (u+d-u) := by
    rw [Nat.add_sub_cancel_left]
    exact f06LayerRepresentative_homogeneous cap d w
  have he : L.comp e.toLinearMap = f.toLinearMap.comp M := by
    apply LinearMap.ext
    intro v
    change L (e v) = f ((f06LayerProductMatrix cap u (u+d) P).mulVec v)
    rw [← f06CapGradedMul_coordinates cap u (u+d) (Nat.le_add_right u d) P hp v]
    apply Subtype.ext
    rw [h1053GradedMultiply_val, f02GradedMul_val, f06CapLayerEquiv_apply]
  have hr := congrArg LinearMap.range he
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), LinearMap.range_comp] at hr
  change Module.finrank K L.range = Module.finrank K M.range
  rw [hr, LinearEquiv.finrank_map_eq]

/-- The explicit integer coefficient is an attained minimum for nonzero
elements of the actual quadratic/cubic quotient, not just for representatives. -/
public theorem h1053FixedCokernel_mixedMinimum (p s d u : Nat) (hd : d ≤ 2*p+s) :
    let C := f05MixedCap p s
    let R := 2*p+s-d
    let P := min p (R/2)
    let L := (((1 : Polynomial ℤ) + Polynomial.X + Polynomial.X^2)^P *
      (1 + Polynomial.X)^(R-2*P)).coeff u
    let rank (v : f06CapLayer K C d) := Module.finrank K
      (h1053GradedMultiply (f06CapLayer K C) (f06CapLayer_mul K C) u d v).range
    (∀ v ≠ 0, L ≤ (rank v : ℤ)) ∧ ∃ v ≠ 0, (rank v : ℤ) = L := by
  let e := f06CapLayerEquiv K (f05MixedCap p s) d
  have H := h1053ResidualCapacity_exactMinimum (K := K) p s d u hd
  dsimp only at H ⊢
  constructor
  · intro v hv
    obtain ⟨w, rfl⟩ := e.surjective v
    have hw : w ≠ 0 := by intro hz; apply hv; rw [hz, map_zero]
    rw [h1053FixedCokernel_capMul_rank]
    exact H.1 w hw
  · obtain ⟨w, hw, hr⟩ := H.2
    refine ⟨e w, ?_, ?_⟩
    · intro hz
      apply hw
      apply e.injective
      rwa [map_zero]
    · rwa [h1053FixedCokernel_capMul_rank]

/-- The vanishing criterion with the coefficient from the manuscript
substituted directly for the minimum rank. -/
public theorem h1053FixedCokernel_mixedKernelProducts_zero [Infinite K]
    {ι : Type*} [Fintype ι] (p s d u : Nat) (o : MonomialOrder (Fin (p+s))) (hs : d+u = 2*p+s)
    (a : ι → Nat) (ha : ∀ i, a i ≤ d) (f : ∀ i, f06CapLayer K (f05MixedCap p s) (d-a i))
    (maximum : ∀ g, Module.finrank K (h1053FixedCokernel_gradedFamily
      (f06CapLayer K (f05MixedCap p s)) (f06CapLayer_mul K (f05MixedCap p s)) a ha g).range ≤
      Module.finrank K (h1053FixedCokernel_gradedFamily (f06CapLayer K (f05MixedCap p s))
        (f06CapLayer_mul K (f05MixedCap p s)) a ha f).range)
    (i j : ι) (hdegree : u+a i+a j ≤ 2*p+s) :
    let cap := f05MixedCap p s
    let A := f06CapLayer K cap
    let m := f06CapLayer_mul K cap
    letI : FiniteDimensional K (A d) := h1053FixedCokernel_capLayer_finite cap d
    let F := h1053FixedCokernel_gradedFamily A m a ha
    let U := (F f).range
    let Q := (F f).ker
    let pair := h1053GradedSocleDualEquiv A m (f06CapLayer_one K cap)
      (h1053FixedCokernel_capTop cap) (h1053FixedCokernel_capNoLower cap)
      (hs.trans (f05MixedCap_weight p s).symm)
    let W := U.dualAnnihilator.comap pair.toLinearMap
    let V := Submodule.pi Set.univ (fun i => h1053FixedCokernel_gradedCapAnn cap (a i) u W)
    let t := Module.finrank K Q
    let v := Module.finrank K V
    let budget := ∑ i, (Module.finrank K (A (a i)) * Module.finrank K U) / Module.finrank K (A u)
    let R := 2*p+s-(a i+a j)
    let P := min p (R/2)
    let L := ((((1 : Polynomial ℤ) + Polynomial.X + Polynomial.X^2)^P *
      (1 + Polynomial.X)^(R-2*P)).coeff u).toNat
    t*(v-t) < L ∨ t*(budget-t) < L →
      ∀ q q' : Q, (q.val i).val * (q'.val j).val = (0 : F06CapQuotient K cap) := by
  let R := 2*p+s-(a i+a j)
  let P := min p (R/2)
  let L := (((1 : Polynomial ℤ) + Polynomial.X + Polynomial.X^2)^P *
    (1 + Polynomial.X)^(R-2*P)).coeff u
  have hd : a i+a j ≤ 2*p+s := by omega
  have hl := h1053FixedCokernel_mixedMinimum (K := K) p s (a i+a j) u hd
  dsimp only at hl
  have hl' (w : f06CapLayer K (f05MixedCap p s) (a i+a j)) (hw : w ≠ 0) :
      L.toNat ≤ Module.finrank K (h1053GradedMultiply (f06CapLayer K (f05MixedCap p s))
        (f06CapLayer_mul K (f05MixedCap p s)) u (a i+a j) w).range := by
    have h := hl.1 w hw
    change L ≤ _ at h
    omega
  exact h1053FixedCokernel_kernelProducts_zero (f05MixedCap p s) o d u
    (hs.trans (f05MixedCap_weight p s).symm) a ha f maximum i j L.toNat hl'

#print axioms h1053FixedCokernel_mixedMinimum
#print axioms h1053FixedCokernel_mixedKernelProducts_zero

end PublicationFormalization.H1053
