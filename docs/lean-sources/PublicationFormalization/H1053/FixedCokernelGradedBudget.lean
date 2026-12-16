module

public import PublicationFormalization.H1053.FixedCokernelSocleBridge
public import PublicationFormalization.H1053.FixedCokernelCanonicalBudget
public import PublicationFormalization.H1053.FixedCokernelDualQuotient
import all PublicationFormalization.H1053.FixedCokernelSocleBridge
import all PublicationFormalization.H1053.FixedCokernelRestrictedPencil
import Mathlib.LinearAlgebra.Pi
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype ι]

/-- The complementary graded blocks represent the entire dual of the
parameter space, with the functional obtained by summing socle pairings. -/
public noncomputable def h1053FixedCokernel_parameterDual
    (A : Nat → Submodule K R) (hA : F02GradedMultiplication A) (one : (1 : R) ∈ A 0)
    (finite : ∀ j, FiniteDimensional K (A j)) {N d u : Nat}
    (top : A N ≃ₗ[K] K) (step : H1053NoLowerSocle A N) (hs : d+u = N)
    (a : ι → Nat) (ha : ∀ i, a i ≤ d) :
    (∀ i, A (a i+u)) ≃ₗ[K] Module.Dual K (∀ i, A (d-a i)) := by
  classical
  let _ : ∀ i, FiniteDimensional K (A (d-a i)) := fun i => finite (d-a i)
  exact (LinearEquiv.piCongrRight fun i => h1053GradedSocleDualEquiv A hA one top step
    (show d-a i+(a i+u)=N by have := ha i; omega)).trans
      (LinearMap.lsum K (fun i => A (d-a i)) K)

private theorem parameterDual_product_apply
    (A : Nat → Submodule K R) (hA : F02GradedMultiplication A) (one : (1 : R) ∈ A 0)
    (finite : ∀ j, FiniteDimensional K (A j)) {N d u : Nat}
    (top : A N ≃ₗ[K] K) (step : H1053NoLowerSocle A N) (hs : d+u = N)
    (a : ι → Nat) (ha : ∀ i, a i ≤ d)
    (q : ∀ i, A (a i)) (w : A u) (g : ∀ i, A (d-a i)) :
    letI : FiniteDimensional K (A d) := finite d
    h1053FixedCokernel_parameterDual A hA one finite top step hs a ha
        (fun i => h1053GradedMultiply A hA (a i) u w (q i)) g =
      h1053GradedSocleDualEquiv A hA one top step hs w
        (h1053FixedCokernel_gradedFamily A hA a ha g q) := by
  classical
  let _ : FiniteDimensional K (A d) := finite d
  let _ : ∀ i, FiniteDimensional K (A (d-a i)) := fun i => finite (d-a i)
  simp only [h1053FixedCokernel_parameterDual, LinearEquiv.trans_apply, LinearMap.lsum_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.piCongrRight_apply]
  change _ = h1053GradedSocleDualEquiv A hA one top step hs w
    (∑ i, f02GradedMul A hA (a i) d (ha i) (g i) (q i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (socleBlock_reassociate A hA one top step hs (ha i) (g i) (q i) w).symm

/-- Allowing the source tuple to be supported at one index shows that the
span of product tuples is the direct sum of the individual product spans. -/
public theorem h1053FixedCokernel_gradedRelationSpace_eq
    (A : Nat → Submodule K R) (hA : F02GradedMultiplication A) {u : Nat}
    (a : ι → Nat) (W : Submodule K (A u)) :
    Submodule.span K (Set.range fun x : (∀ i, A (a i)) × W =>
      (fun i => h1053GradedMultiply A hA (a i) u x.2.val (x.1 i))) =
      Submodule.pi Set.univ (fun i => Submodule.span K (Set.range fun x : A (a i) × W =>
        h1053GradedMultiply A hA (a i) u x.2.val x.1)) := by
  classical
  let F : ι → Type _ := fun i => A (a i+u)
  let prod (q : ∀ i, A (a i)) (w : W) : ∀ i, F i :=
    fun i => h1053GradedMultiply A hA (a i) u w.val (q i)
  let J := Submodule.span K (Set.range fun x : (∀ i, A (a i)) × W => prod x.1 x.2)
  let L (i : ι) := Submodule.span K (Set.range fun x : A (a i) × W =>
    h1053GradedMultiply A hA (a i) u x.2.val x.1)
  change J = Submodule.pi Set.univ L
  refine le_antisymm ?_ ?_
  · apply Submodule.span_le.mpr
    rintro z ⟨⟨q, w⟩, rfl⟩
    exact Submodule.mem_pi.mpr fun i _ => Submodule.subset_span ⟨(q i, w), rfl⟩
  · rw [← Submodule.iSup_map_single]
    apply iSup_le
    intro i
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro z ⟨⟨q, w⟩, rfl⟩
    apply Submodule.subset_span
    let q' : ∀ j, A (a j) := Pi.single i q
    refine ⟨(q', w), ?_⟩
    funext j
    change h1053GradedMultiply A hA (a j) u w.val (q' j) =
      (LinearMap.single K F i (h1053GradedMultiply A hA (a i) u w.val q)) j
    rw [LinearMap.single_apply]
    by_cases h : j = i
    · subst j
      simp only [q', Pi.single_eq_same]
    · simp only [q', Pi.single_eq_of_ne h, map_zero]

/-- With the exact graded product representatives, the span of their
classes in the quotient by the products with `W` has dimension at most
`t*(v-t)`. The abstract evaluation bound and both dual identifications are
applied here; no rank or dual identity for the concrete product is assumed. -/
public theorem h1053FixedCokernel_gradedProductBudget [Infinite K]
    (A : Nat → Submodule K R) (hA : F02GradedMultiplication A) (one : (1 : R) ∈ A 0)
    (finite : ∀ j, FiniteDimensional K (A j)) {N d u : Nat}
    (top : A N ≃ₗ[K] K) (step : H1053NoLowerSocle A N) (hs : d+u = N)
    (a : ι → Nat) (ha : ∀ i, a i ≤ d) (f : ∀ i, A (d-a i))
    (maximum : ∀ g, Module.finrank K (h1053FixedCokernel_gradedFamily A hA a ha g).range ≤
      Module.finrank K (h1053FixedCokernel_gradedFamily A hA a ha f).range) :
    letI : FiniteDimensional K (A d) := finite d
    let F := h1053FixedCokernel_gradedFamily A hA a ha
    let U := (F f).range
    let W := U.dualAnnihilator.comap (h1053GradedSocleDualEquiv A hA one top step hs).toLinearMap
    let V := h1053FixedCokernel_invariantSource F U
    let J := Submodule.span K (Set.range fun x : (∀ i, A (a i)) × W =>
      (fun i => h1053GradedMultiply A hA (a i) u x.2.val (x.1 i)))
    let S := Submodule.span K (Set.range fun x : (F f).ker × A u =>
      J.mkQ (fun i => h1053GradedMultiply A hA (a i) u x.2 (x.1.val i)))
    (F f).ker ≤ V ∧ Module.finrank K S ≤
      Module.finrank K (F f).ker * (Module.finrank K V - Module.finrank K (F f).ker) := by
  classical
  let _ : FiniteDimensional K (A d) := finite d
  let _ : ∀ i, FiniteDimensional K (A (a i)) := fun i => finite (a i)
  let _ : ∀ i, FiniteDimensional K (A (d-a i)) := fun i => finite (d-a i)
  let F := h1053FixedCokernel_gradedFamily A hA a ha
  let U := (F f).range
  let pT := h1053GradedSocleDualEquiv A hA one top step hs
  let W := U.dualAnnihilator.comap pT.toLinearMap
  let V := h1053FixedCokernel_invariantSource F U
  let G := h1053FixedCokernel_fixedDirections F U
  let p := h1053FixedCokernel_parameterDual A hA one finite top step hs a ha
  let prod (q : ∀ i, A (a i)) (w : A u) : ∀ i, A (a i+u) :=
    fun i => h1053GradedMultiply A hA (a i) u w (q i)
  let J := Submodule.span K (Set.range fun x : (∀ i, A (a i)) × W => prod x.1 x.2.val)
  let S := Submodule.span K (Set.range fun x : (F f).ker × A u => J.mkQ (prod x.1.val x.2))
  change (F f).ker ≤ V ∧ Module.finrank K S ≤ _
  refine ⟨h1053FixedCokernel_maximalKer_le_invariantSource F f maximum, ?_⟩
  have tr (q : ∀ i, A (a i)) (φ : Module.Dual K (A d)) (g : ∀ i, A (d-a i)) :
      p (prod q (pT.symm φ)) g = φ (F g q) := by
    simpa only [p, prod, F, pT, LinearEquiv.apply_symm_apply] using
      parameterDual_product_apply A hA one finite top step hs a ha q (pT.symm φ) g
  let r (x : (∀ i, A (a i)) × Module.Dual K (A d)) := prod x.1 (pT.symm x.2)
  have ann := h1053FixedCokernel_directionAnnihilator_eq F U G
    (h1053FixedCokernel_mem_fixedDirections F U) p r (fun x g => tr x.1 x.2 g)
  have hJ : J = G.dualAnnihilator.comap p.toLinearMap := by
    rw [← ann]
    apply congrArg (Submodule.span K)
    change (Set.range fun x : (∀ i, A (a i)) × W => prod x.1 x.2.val) =
      r '' {a | a.2 ∈ U.dualAnnihilator}
    ext b
    constructor
    · rintro ⟨⟨q, w⟩, rfl⟩
      refine ⟨(q, pT w.val), w.property, ?_⟩
      change prod q (pT.symm (pT w.val)) = prod q w.val
      rw [LinearEquiv.symm_apply_apply]
    · rintro ⟨⟨q, φ⟩, hφ, rfl⟩
      have hw : pT.symm φ ∈ W := by change pT (pT.symm φ) ∈ U.dualAnnihilator; simpa using hφ
      exact ⟨(q, ⟨pT.symm φ, hw⟩), rfl⟩
  let D := h1053FixedCokernel_directionEvaluation F f G
  let r' (x : (F f).ker × Module.Dual K (A d)) := prod x.1.val (pT.symm x.2)
  have eq := h1053FixedCokernel_dualRange_productQuotient G D p J hJ r'
    (fun x g => tr x.1.val x.2 g.val)
  have hS : S = Submodule.span K (Set.range fun x => J.mkQ (r' x)) := by
    apply congrArg (Submodule.span K)
    change (Set.range fun x : (F f).ker × A u => J.mkQ (prod x.1.val x.2)) =
      Set.range fun x => J.mkQ (r' x)
    ext b
    constructor
    · rintro ⟨⟨q, w⟩, rfl⟩
      refine ⟨(q, pT w), ?_⟩
      change J.mkQ (prod q.val (pT.symm (pT w))) = _
      rw [LinearEquiv.symm_apply_apply]
    · rintro ⟨⟨q, φ⟩, rfl⟩
      exact ⟨(q, pT.symm φ), rfl⟩
  rw [hS, ← eq]
  exact h1053FixedCokernel_canonical_dualBudget F f maximum

#print axioms h1053FixedCokernel_gradedProductBudget
#print axioms h1053FixedCokernel_gradedRelationSpace_eq

end PublicationFormalization.H1053
