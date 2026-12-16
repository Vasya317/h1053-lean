module

public import PublicationFormalization.H1053.FixedCokernelGradedBudget
public import PublicationFormalization.H1053.FixedCokernelShadowBudget
import all PublicationFormalization.H1053.FixedCokernelShadowBudget
import Mathlib.LinearAlgebra.Pi
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K ι : Type*} [Field K] [Fintype ι] {n : Nat}

public theorem h1053FixedCokernel_capLayer_finite (cap : F06Exponent n) (j : Nat) :
    FiniteDimensional K (f06CapLayer K cap j) :=
  FiniteDimensional.of_injective (f06CapLayerEquiv K cap j).symm.toLinearMap
    (f06CapLayerEquiv K cap j).symm.injective

private theorem capLayer_finrank (cap : F06Exponent n) (j : Nat) :
    Module.finrank K (f06CapLayer K cap j) = Fintype.card (F06LayerIndex cap j) :=
  (f06CapLayerEquiv K cap j).finrank_eq.symm.trans (Module.finrank_fintype_fun_eq_card K)

public noncomputable def h1053FixedCokernel_capTop (cap : F06Exponent n) :
    f06CapLayer K cap (f06Weight cap) ≃ₗ[K] K := by
  let t : F06LayerIndex cap (f06Weight cap) := ⟨cap, (f06MemSupport cap cap _).mpr ⟨le_rfl, rfl⟩⟩
  let _ : Unique (F06LayerIndex cap (f06Weight cap)) :=
    { default := t
      uniq := fun e => Subtype.ext (by
        obtain ⟨hle, he⟩ := (f06MemSupport cap e.val _).mp e.property
        by_contra hn
        have h := (Finsupp.degree_strictMono (R := Nat)) (lt_of_le_of_ne hle hn)
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at h
        change f06Weight e.val < f06Weight cap at h
        exact (lt_irrefl _) (he ▸ h)) }
  exact (f06CapLayerEquiv K cap _).symm.trans (LinearEquiv.funUnique _ K K)

/-- A nonzero class below the top has a retained coefficient whose exponent
still fits after multiplication by a monomial of degree one. -/
public theorem h1053FixedCokernel_capNoLower (cap : F06Exponent n) :
    H1053NoLowerSocle (f06CapLayer K cap) (f06Weight cap) := by
  classical
  intro j hj x hx
  let e := f06CapLayerEquiv K cap j
  let v := e.symm x
  have hv : v ≠ 0 := by
    intro hz
    apply hx
    have he := e.apply_symm_apply x
    rw [show e.symm x = 0 from hz, map_zero] at he
    exact congrArg Subtype.val he.symm
  have hsome : ∃ t, v t ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hv (funext hn)
  obtain ⟨t, ht⟩ := hsome
  obtain ⟨hc, hd⟩ := (f06MemSupport cap t.val j).mp t.property
  have htsh : 1 ≤ (cap-t.val).degree := by
    rw [Finsupp.degree_eq_sum, ← f06Weight, f06WeightSub _ _ hc, hd]
    omega
  obtain ⟨b, hb, hbd⟩ := Finsupp.exists_le_degree_eq (cap-t.val) 1 htsh
  let Q : MvPolynomial (Fin n) K := MvPolynomial.monomial b 1
  have hQ : Q.IsHomogeneous 1 := by
    apply MvPolynomial.isHomogeneous_monomial
    exact hbd
  let y : f06CapLayer K cap 1 := ⟨Ideal.Quotient.mk (f06CapIdeal cap) Q,
    (f06CapLayer_mem cap 1 _).mpr ⟨Q, hQ, rfl⟩⟩
  refine ⟨y, ?_⟩
  have hxe : x = e v := (e.apply_symm_apply x).symm
  rw [hxe, f06CapLayerEquiv_apply]
  change Ideal.Quotient.mk (f06CapIdeal cap) (f06LayerRepresentative cap j v) *
    Ideal.Quotient.mk (f06CapIdeal cap) Q ≠ 0
  rw [← map_mul]
  intro hz
  have hMem := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hs : t.val + b ≤ cap := (add_le_add_right hb t.val).trans_eq (add_tsub_cancel_of_le hc)
  have hzero := (f06MemCapIdealIff cap _).mp hMem _ hs
  change (f06LayerRepresentative cap j v * MvPolynomial.monomial b 1).coeff (t.val+b) = 0 at hzero
  rw [MvPolynomial.coeff_mul_monomial', ite_eq_left (le_add_left le_rfl), add_tsub_cancel_right,
    f06LayerRepresentative_coeff, mul_one] at hzero
  exact ht hzero

/-- The complete fixed-cokernel estimate on a monomial complete
intersection. The two bounds concern the very same `V`, and the numerator
uses the rank of the original graded map rather than a free parameter. -/
public theorem h1053FixedCokernel_monomialTheorem [Infinite K]
    (cap : F06Exponent n) (o : MonomialOrder (Fin n)) (d u : Nat) (hs : d+u = f06Weight cap)
    (a : ι → Nat) (ha : ∀ i, a i ≤ d) (f : ∀ i, f06CapLayer K cap (d-a i))
    (maximum : ∀ g, Module.finrank K (h1053FixedCokernel_gradedFamily
      (f06CapLayer K cap) (f06CapLayer_mul K cap) a ha g).range ≤
      Module.finrank K (h1053FixedCokernel_gradedFamily (f06CapLayer K cap) (f06CapLayer_mul K cap) a ha f).range) :
    let A := f06CapLayer K cap
    let m := f06CapLayer_mul K cap
    letI : FiniteDimensional K (A d) := h1053FixedCokernel_capLayer_finite cap d
    let F := h1053FixedCokernel_gradedFamily A m a ha
    let U := (F f).range
    let p := h1053GradedSocleDualEquiv A m (f06CapLayer_one K cap)
      (h1053FixedCokernel_capTop cap) (h1053FixedCokernel_capNoLower cap) hs
    let W := U.dualAnnihilator.comap p.toLinearMap
    let V := Submodule.pi Set.univ (fun i => h1053FixedCokernel_gradedCapAnn cap (a i) u W)
    let J := Submodule.span K (Set.range fun x : (∀ i, A (a i)) × W =>
      (fun i => h1053GradedMultiply A m (a i) u x.2.val (x.1 i)))
    let S := Submodule.span K (Set.range fun x : (F f).ker × A u =>
      J.mkQ (fun i => h1053GradedMultiply A m (a i) u x.2 (x.1.val i)))
    (F f).ker ≤ V ∧ (Module.finrank K S ≤
      Module.finrank K (F f).ker * (Module.finrank K V - Module.finrank K (F f).ker)) ∧
      Module.finrank K V ≤ ∑ i, (Module.finrank K (A (a i)) * Module.finrank K U) /
        Module.finrank K (A u) := by
  classical
  let A := f06CapLayer K cap
  let m := f06CapLayer_mul K cap
  let one := f06CapLayer_one K cap
  let top : A (f06Weight cap) ≃ₗ[K] K := h1053FixedCokernel_capTop cap
  let step : H1053NoLowerSocle A (f06Weight cap) := h1053FixedCokernel_capNoLower cap
  let finite : ∀ i, FiniteDimensional K (A i) := h1053FixedCokernel_capLayer_finite cap
  let _ : FiniteDimensional K (A d) := finite d
  let F := h1053FixedCokernel_gradedFamily A m a ha
  let U := (F f).range
  let p := h1053GradedSocleDualEquiv A m one top step hs
  let W := U.dualAnnihilator.comap p.toLinearMap
  let V := Submodule.pi Set.univ (fun i => h1053FixedCokernel_gradedCapAnn cap (a i) u W)
  have hV : h1053FixedCokernel_invariantSource F U = V := by
    ext q
    rw [h1053FixedCokernel_mem_invariantSource]
    have h := h1053FixedCokernel_gradedInvariant_iff A m one finite top step hs a ha U q
    dsimp only at h
    rw [h]
    change (∀ i, ∀ w ∈ W, _ = 0) ↔ q ∈ V
    simp only [V, Submodule.mem_pi, Set.mem_univ, true_implies,
      h1053FixedCokernel_gradedCapAnn, Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · intro h i w
      exact h i w.val w.property
    · intro h i w hw
      exact h i ⟨w, hw⟩
  have h := h1053FixedCokernel_gradedProductBudget A m one finite top step hs a ha f maximum
  dsimp only at h ⊢
  rw [hV] at h
  refine ⟨h.1, h.2, ?_⟩
  have hsum := h1053FixedCokernel_gradedCapAnn_sumFloor cap o u a
    (fun i => by have hi := ha i; omega) W
  have hw : Module.finrank K W = Module.finrank K U.dualAnnihilator := finrank_comap_equiv p _
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have hc : Module.finrank K (A d) = Fintype.card (F06LayerIndex cap u) :=
    (capLayer_finrank cap d).trans (Fintype.card_congr (f06SocleComplement cap d u hs))
  rw [← hw, hc] at he
  have hr : Fintype.card (F06LayerIndex cap u) - Module.finrank K W = Module.finrank K U := by omega
  rw [hr] at hsum
  change Module.finrank K V ≤ ∑ i, (Module.finrank K (A (a i)) * Module.finrank K U) /
    Module.finrank K (A u)
  simpa only [A, capLayer_finrank] using hsum

#print axioms h1053FixedCokernel_monomialTheorem

end PublicationFormalization.H1053
