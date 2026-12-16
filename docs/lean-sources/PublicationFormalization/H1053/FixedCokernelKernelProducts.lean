module

public import PublicationFormalization.H1053.FixedCokernelMonomialTheorem
public import PublicationFormalization.H1053.FixedCokernelProductProjection
import all PublicationFormalization.H1053.FixedCokernelShadowBudget
import Mathlib.Algebra.Module.Pi

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K ι : Type*} [Field K] [Fintype ι] {n : Nat}

/-- If the minimal rank of a nonzero product multiplier exceeds either
upper budget, the product of the selected kernel components is zero.
The two kernel vectors are independent choices, not just squares. -/
public theorem h1053FixedCokernel_kernelProducts_zero [Infinite K]
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (d u : Nat) (hs : d+u = f06Weight cap)
    (a : ι → Nat) (ha : ∀ i, a i ≤ d) (f : ∀ i, f06CapLayer K cap (d-a i))
    (maximum : ∀ g, Module.finrank K (h1053FixedCokernel_gradedFamily
      (f06CapLayer K cap) (f06CapLayer_mul K cap) a ha g).range ≤
      Module.finrank K (h1053FixedCokernel_gradedFamily (f06CapLayer K cap) (f06CapLayer_mul K cap) a ha f).range)
    (i j : ι) (L : Nat)
    (lower : ∀ w : f06CapLayer K cap (a i+a j), w ≠ 0 →
      L ≤ Module.finrank K (h1053GradedMultiply (f06CapLayer K cap) (f06CapLayer_mul K cap) u (a i+a j) w).range) :
    let A := f06CapLayer K cap
    let m := f06CapLayer_mul K cap
    letI : FiniteDimensional K (A d) := h1053FixedCokernel_capLayer_finite cap d
    let F := h1053FixedCokernel_gradedFamily A m a ha
    let U := (F f).range
    let Q := (F f).ker
    let p := h1053GradedSocleDualEquiv A m (f06CapLayer_one K cap)
      (h1053FixedCokernel_capTop cap) (h1053FixedCokernel_capNoLower cap) hs
    let W := U.dualAnnihilator.comap p.toLinearMap
    let V := Submodule.pi Set.univ (fun i => h1053FixedCokernel_gradedCapAnn cap (a i) u W)
    let t := Module.finrank K Q
    let v := Module.finrank K V
    let budget := ∑ i, (Module.finrank K (A (a i)) * Module.finrank K U) / Module.finrank K (A u)
    t*(v-t) < L ∨ t*(budget-t) < L →
      ∀ q q' : Q, (q.val i).val * (q'.val j).val = (0 : F06CapQuotient K cap) := by
  classical
  let A := f06CapLayer K cap
  let m := f06CapLayer_mul K cap
  let _ : FiniteDimensional K (A d) := h1053FixedCokernel_capLayer_finite cap d
  let F := h1053FixedCokernel_gradedFamily A m a ha
  let U := (F f).range
  let Q := (F f).ker
  let p := h1053GradedSocleDualEquiv A m (f06CapLayer_one K cap)
    (h1053FixedCokernel_capTop cap) (h1053FixedCokernel_capNoLower cap) hs
  let W := U.dualAnnihilator.comap p.toLinearMap
  let V := Submodule.pi Set.univ (fun i => h1053FixedCokernel_gradedCapAnn cap (a i) u W)
  let product (q : ∀ i, A (a i)) (z : A u) : ∀ i, A (a i+u) :=
    fun i => h1053GradedMultiply A m (a i) u z (q i)
  let J := Submodule.span K (Set.range fun x : (∀ i, A (a i)) × W => product x.1 x.2.val)
  let S := Submodule.span K (Set.range fun x : Q × A u => J.mkQ (product x.1.val x.2))
  have H := h1053FixedCokernel_monomialTheorem cap o d u hs a ha f maximum
  dsimp only at H
  change Q ≤ V ∧ (Module.finrank K S ≤ _) ∧ _ at H
  dsimp only
  intro strict q q'
  have hL : Module.finrank K S < L := by
    rcases strict with h | h
    · exact lt_of_le_of_lt H.2.1 h
    · exact lt_of_le_of_lt (H.2.1.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right H.2.2 _))) h
  let C := (q'.val j).val
  let B : A u →ₗ[K] (∀ i, A (a i+u)) := LinearMap.pi fun i =>
    f02GradedMul A m u (a i+u) (Nat.le_add_left _ _) ⟨(q.val i).val, by
      have h := (q.val i).property
      simpa only [Nat.add_sub_cancel_right] using h⟩
  let G : (∀ i, A (a i+u)) →ₗ[K] F06CapQuotient K cap :=
    (LinearMap.mulLeft K C).comp ((A (a i+u)).subtype.comp (LinearMap.proj i))
  have hB (z : A u) : B z = product q.val z := by
    funext l
    apply Subtype.ext
    change (f02GradedMul A m u (a l+u) _ _ z).val = (h1053GradedMultiply A m (a l) u z (q.val l)).val
    rw [f02GradedMul_val, h1053GradedMultiply_val, mul_comm]
  have hkill : J ≤ G.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, w⟩, rfl⟩
    have hq' := (Submodule.mem_pi.mp (H.1 q'.property)) j trivial
    rw [h1053FixedCokernel_gradedCapAnn, Submodule.mem_iInf] at hq'
    have hz := congrArg Subtype.val (LinearMap.mem_ker.mp (hq' w))
    rw [h1053GradedMultiply_val] at hz
    apply LinearMap.mem_ker.mpr
    change C * (h1053GradedMultiply A m (a i) u w.val (g i)).val = 0
    rw [h1053GradedMultiply_val, ← mul_assoc, mul_comm C, show w.val.val * C = 0 from hz, zero_mul]
  have hlands : (J.mkQ.comp B).range ≤ S := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.comp_apply, hB]
    exact Submodule.subset_span ⟨(q, z), rfl⟩
  let _ : ∀ i, FiniteDimensional K (A (a i+u)) := fun i => h1053FixedCokernel_capLayer_finite cap (a i+u)
  have hfinite : FiniteDimensional K (∀ i, A (a i+u)) := inferInstance
  have hb := h1053FixedCokernel_projectedProduct_rank J S B G hkill hlands
  let w : A (a i+a j) := h1053GradedMultiply A m (a i) (a j) (q'.val j) (q.val i)
  let M := h1053GradedMultiply A m u (a i+a j) w
  have hm : (A (u+(a i+a j))).subtype.comp M = G.comp B := by
    ext1 z
    change (h1053GradedMultiply A m u (a i+a j) w z).val = C * (B z i).val
    rw [hB, h1053GradedMultiply_val]
    change (h1053GradedMultiply A m (a i) (a j) (q'.val j) (q.val i)).val * z.val =
      C * (h1053GradedMultiply A m (a i) u z (q.val i)).val
    rw [h1053GradedMultiply_val, h1053GradedMultiply_val]
    dsimp only [C]
    ac_rfl
  have eq : Module.finrank K M.range = Module.finrank K (G.comp B).range := by
    rw [← hm, LinearMap.range_comp, Submodule.finrank_map_subtype_eq]
  have hw : w = 0 := by
    by_contra hn
    exact (Nat.not_lt_of_ge ((lower w hn).trans (eq.trans_le hb))) hL
  have hz := congrArg Subtype.val hw
  change (h1053GradedMultiply A m (a i) (a j) (q'.val j) (q.val i)).val = 0 at hz
  rwa [h1053GradedMultiply_val, mul_comm] at hz

#print axioms h1053FixedCokernel_kernelProducts_zero

end PublicationFormalization.H1053
