module

public import PublicationFormalization.H1053.F03ConormalCount
public import PublicationFormalization.H1053.F06AnnihilatorRatio
import Mathlib.Data.Finset.Max

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

section OrderedCoordinates

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- A coordinate qualifies precisely when it is the largest nonzero
coordinate of a vector in the linear subspace. -/
public noncomputable def f06LinearPivotSet (U : Submodule K (ι → K)) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∃ a : U, a.val i ≠ 0 ∧ ∀ j, i < j → a.val j = 0)

public theorem f06MemLinearPivotSet (U : Submodule K (ι → K)) (i : ι) :
    i ∈ f06LinearPivotSet U ↔ ∃ a : U, a.val i ≠ 0 ∧ ∀ j, i < j → a.val j = 0 := by
  classical
  simp [f06LinearPivotSet]

/-- Restrict a vector in a subspace to the subspace's leading coordinates. -/
@[expose] public noncomputable def f06LinearPivotRestriction (U : Submodule K (ι → K)) :
    U →ₗ[K] (f06LinearPivotSet U → K) :=
  LinearMap.pi (fun i => (LinearMap.proj i.val).comp U.subtype)

public theorem f06LinearPivotRestriction_injective (U : Submodule K (ι → K)) :
    Function.Injective (f06LinearPivotRestriction U) := by
  classical
  let S := f06LinearPivotSet U
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro a ha
  rw [Submodule.mem_bot]
  by_contra hne
  have hn : a.val ≠ 0 := fun h => hne (Subtype.ext h)
  have hnonempty : (Finset.univ.filter (fun i : ι => a.val i ≠ 0)).Nonempty := by
    by_contra hempty
    apply hn
    funext i
    by_contra hi
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ id hnonempty
  have hvi := (Finset.mem_filter.mp hi).2
  have hmem : i ∈ S := (f06MemLinearPivotSet U i).mpr ⟨a, hvi, fun j hj => by
    by_contra hjne
    exact (not_le_of_gt hj) (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩))⟩
  have hz : f06LinearPivotRestriction U a = 0 := LinearMap.mem_ker.mp ha
  exact hvi (congrFun hz ⟨i, hmem⟩)

/-- The leading coordinate set has exactly the dimension of the original
linear subspace, without any position or genericity assumption. -/
public theorem f06LinearPivotSet_card (U : Submodule K (ι → K)) :
    (f06LinearPivotSet U).card = Module.finrank K U := by
  classical
  let S := f06LinearPivotSet U
  have hw (i : S) : ∃ a : U, a.val i.val ≠ 0 ∧ ∀ j, i.val < j → a.val j = 0 :=
    (f06MemLinearPivotSet U i.val).mp i.property
  choose v hv using hw
  have hind := f03IndependentLeading U.subtype Subtype.val v Subtype.val_injective
    (fun i => (hv i).1) (fun i => (hv i).2)
  have hlo : S.card ≤ Module.finrank K U := by simpa only [Fintype.card_coe] using hind.fintype_card_le_finrank
  have hhi := LinearMap.finrank_le_finrank_of_injective (f06LinearPivotRestriction_injective U)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hhi
  exact le_antisymm hlo hhi

end OrderedCoordinates

/-- Canonical degree-u polynomial representative of a coefficient vector. -/
@[expose] public noncomputable def f06LayerRepresentative (cap : F06Exponent n) (u : Nat) :
    (F06LayerIndex cap u → K) →ₗ[K] MvPolynomial (Fin n) K where
  toFun := fun v => ∑ e : F06LayerIndex cap u, MvPolynomial.monomial e.val (v e)
  map_add' := by
    intro a b
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a b
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum,
      MvPolynomial.smul_monomial]

public theorem f06LayerRepresentative_coeff (cap : F06Exponent n) (u : Nat)
    (v : F06LayerIndex cap u → K) (e : F06LayerIndex cap u) :
    (f06LayerRepresentative cap u v).coeff e.val = v e := by
  classical
  change (∑ j : F06LayerIndex cap u, MvPolynomial.monomial j.val (v j)).coeff e.val = _
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro j _ hne
    simp [MvPolynomial.coeff_monomial, show j.val ≠ e.val from fun h => hne (Subtype.ext h)]
  · simp

public theorem f06LayerRepresentative_homogeneous (cap : F06Exponent n) (u : Nat)
    (v : F06LayerIndex cap u → K) : (f06LayerRepresentative cap u v).IsHomogeneous u := by
  apply MvPolynomial.IsHomogeneous.sum
  intro e _
  apply MvPolynomial.isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  exact ((f06MemSupport cap e.val u).mp e.property).2

@[expose] public noncomputable def f06LinearForm (a : Fin n → K) : MvPolynomial (Fin n) K :=
  ∑ i, MvPolynomial.monomial (Finsupp.single i 1) (a i)

/-- Common annihilator of an arbitrary linear subspace, checked by actual
multiplication in the cap quotient, not an assumed degenerating family. -/
@[expose] public noncomputable def f06LinearAnnihilator (cap : F06Exponent n) (u : Nat)
    (U : Submodule K (Fin n → K)) : Submodule K (F06LayerIndex cap u → K) where
  carrier := {v | ∀ a : U, f06LinearForm a.val * f06LayerRepresentative cap u v ∈ f06CapIdeal cap}
  zero_mem' := fun _ => by simp
  add_mem' := fun hv hw a => by
    rw [map_add, mul_add]
    exact Ideal.add_mem _ (hv a) (hw a)
  smul_mem' := fun c _ hv a => by
    rw [map_smul, Algebra.mul_smul_comm]
    exact Submodule.smul_mem ((f06CapIdeal cap : Ideal (MvPolynomial (Fin n) K)).restrictScalars K) c (hv a)

/-- The maximal-weight retained exponent of an annihilated vector is
saturated at the pivot of the multiplier. Distinct smaller variables
would require a source of strictly greater weight and thus contribute 0. -/
private theorem saturatedAtPivot (cap : F06Exponent n) (u : Nat)
    (v : F06LayerIndex cap u → K) (a : Fin n → K) (i : Fin n)
    (ha : a i ≠ 0) (habove : ∀ j, i < j → a j = 0)
    (hann : f06LinearForm a * f06LayerRepresentative cap u v ∈ f06CapIdeal cap)
    (e : F06LayerIndex cap u) (he : v e ≠ 0)
    (hmax : ∀ f : F06LayerIndex cap u, f06Code e.val < f06Code f.val → v f = 0) :
    e.val i = cap i := by
  classical
  obtain ⟨hle, hdeg⟩ := (f06MemSupport cap e.val u).mp e.property
  by_contra hne
  have hi := lt_of_le_of_ne (hle i) hne
  let t := Finsupp.single i 1 + e.val
  have ht : t ≤ cap := by
    intro j
    have hcoord : t j = (Finsupp.single i 1) j + e.val j := Finsupp.add_apply _ _ _
    rw [hcoord]
    by_cases hji : i = j
    · subst j
      rw [Finsupp.single_eq_same]
      omega
    · simpa [Finsupp.single_eq_of_ne' hji] using hle j
  have htd : f06Weight t = u + 1 := by
    change f06Weight (Finsupp.single i 1 + e.val) = u + 1
    rw [f06Weight_add, f06Weight_single, hdeg, Nat.add_comm]
  have htcode : f06Code t = 4 ^ i.val + f06Code e.val := by
    change f06Code (Finsupp.single i 1 + e.val) = _
    rw [f06Code_add, f06Code_single, one_mul]
  have hcoef : (f06LinearForm a * f06LayerRepresentative cap u v).coeff t = a i * v e := by
    rw [f06LinearForm, Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · change (MvPolynomial.monomial (Finsupp.single i 1) (a i) *
        f06LayerRepresentative cap u v).coeff (Finsupp.single i 1 + e.val) = _
      rw [MvPolynomial.coeff_monomial_mul, f06LayerRepresentative_coeff]
    · intro j _ hji
      rw [MvPolynomial.coeff_monomial_mul']
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · by_cases hdiv : Finsupp.single j 1 ≤ t
        · rw [ite_eq_left hdiv]
          let r := t - Finsupp.single j 1
          have hrdeg : f06Weight r = u := by
            change f06Weight (t - Finsupp.single j 1) = u
            rw [f06WeightSub _ _ hdiv, htd, f06Weight_single]
            omega
          let f : F06LayerIndex cap u :=
            ⟨r, (f06MemSupport cap r u).mpr ⟨tsub_le_self.trans ht, hrdeg⟩⟩
          have hs := congrArg f06Code (tsub_add_cancel_of_le hdiv)
          rw [f06Code_add, f06Code_single, one_mul, htcode] at hs
          have hpow : (4 : Nat) ^ j.val < 4 ^ i.val := pow_lt_pow_right₀ (by decide) hlt
          have hcode : f06Code e.val < f06Code f.val := by
            change f06Code e.val < f06Code (t - Finsupp.single j 1)
            omega
          change a j * (f06LayerRepresentative cap u v).coeff f.val = 0
          rw [f06LayerRepresentative_coeff, hmax f hcode, mul_zero]
        · rw [ite_eq_right hdiv]
      · rw [habove j hgt]
        split <;> simp
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hvanish := (f06MemCapIdealIff cap _).mp hann t ht
  exact (mul_ne_zero ha he) (hcoef.symm.trans hvanish)

/-- The dimension comparison with a coordinate subspace is proved
directly by restricting to saturated leading coefficients. No geometric
closedness or torus-specialization premise is needed. -/
public theorem f06LinearAnnihilator_finrank_le_coordinate (cap : F06Exponent n) (u : Nat)
    (U : Submodule K (Fin n → K)) :
    Module.finrank K (f06LinearAnnihilator cap u U) ≤
      Module.finrank K (f06CoordinateAnnihilator (K := K) cap (f06LinearPivotSet U) u) := by
  classical
  let W := f06LinearAnnihilator cap u U
  let S := f06LinearPivotSet U
  let I := F06SaturatedIndex cap S u
  let restrict : W →ₗ[K] (I → K) := LinearMap.pi (fun e => (LinearMap.proj e.val).comp W.subtype)
  have hinj : Function.Injective restrict := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hne
    have hnonempty : (Finset.univ.filter (fun e : F06LayerIndex cap u => v.val e ≠ 0)).Nonempty := by
      by_contra h
      apply hne
      apply Subtype.ext
      funext e
      by_contra he
      exact h ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    obtain ⟨e, hem, hm⟩ := Finset.exists_max_image _ (fun t => f06Code t.val) hnonempty
    have hen := (Finset.mem_filter.mp hem).2
    have hmax (f : F06LayerIndex cap u) (hf : f06Code e.val < f06Code f.val) : v.val f = 0 := by
      by_contra hn
      exact (not_le_of_gt hf) (hm f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    have hsat : ∀ i ∈ S, e.val i = cap i := by
      intro i hi
      obtain ⟨a, ha, htop⟩ := (f06MemLinearPivotSet U i).mp hi
      exact saturatedAtPivot cap u v.val a.val i ha htop (v.property a) e hen hmax
    have hz : restrict v = 0 := LinearMap.mem_ker.mp hv
    exact hen (congrFun hz ⟨e, hsat⟩)
  have hD := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card] at hD
  rw [f06CoordinateAnnihilator_finrank]
  exact hD

/-- The denominator-cleared bound (2) holds for an arbitrary linear
subspace; its dimension, not a coordinate-position hypothesis, is used. -/
public theorem f06LinearAnnihilatorRatio (cap : F06Exponent n) (u : Nat)
    (U : Submodule K (Fin n → K)) (hcap : ∀ i, 1 ≤ cap i ∧ cap i ≤ 2)
    (hsocle : 2 * u ≤ f06Weight cap) :
    Module.finrank K (f06LinearAnnihilator cap u U) * n.choose u ≤
      f06PowerCount (List.ofFn fun i => cap i) u *
        (n - Module.finrank K U).choose (u - Module.finrank K U) := by
  have h := f06CoordinateAnnihilatorRatio cap (f06LinearPivotSet U) u K hcap hsocle
  rw [f06LinearPivotSet_card] at h
  exact (Nat.mul_le_mul_right _ (f06LinearAnnihilator_finrank_le_coordinate cap u U)).trans h

/-- Nonzero homogeneous vectors of degree u cannot annihilate a linear
subspace of dimension greater than u if every variable survives. -/
public theorem f06LinearAnnihilator_zero_above_dimension (cap : F06Exponent n) (u : Nat)
    (U : Submodule K (Fin n → K)) (hcap : ∀ i, 1 ≤ cap i)
    (hU : u < Module.finrank K U) : Module.finrank K (f06LinearAnnihilator cap u U) = 0 := by
  classical
  let S := f06LinearPivotSet U
  have hsum : S.card ≤ ∑ i ∈ S, cap i := by
    calc
      _ = ∑ _ ∈ S, (1 : Nat) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hcap i
  have hc : S.card = Module.finrank K U := f06LinearPivotSet_card U
  have hd := f06LinearAnnihilator_finrank_le_coordinate cap u U
  rw [f06CoordinateAnnihilatorCount, ite_eq_right (by omega : ¬ (∑ i ∈ S, cap i) ≤ u)] at hd
  exact Nat.eq_zero_of_le_zero hd

/-- Strict numerical incidence margin of §22 for the actual annihilator
of every linear subspace in the B=9, u=8 mixed layer. -/
public theorem f06LinearU8StrictMargin_actual (p q : Nat)
    (U : Submodule K (Fin (List.replicate p 2 ++ List.replicate q 1).length → K))
    (hN : 19 ≤ 2 * p + q) (hU : 1 ≤ Module.finrank K U) (h8 : Module.finrank K U ≤ 8) :
    let cs := List.replicate p 2 ++ List.replicate q 1
    let cap := exponentOfList cs.length cs
    let s := Module.finrank K U
    (p + q) * (s * (p + q - s) + Module.finrank K (f06LinearAnnihilator cap 8 U) - 1) <
      f06PowerCount cs 8 * (p + q - s) := by
  let cs := List.replicate p 2 ++ List.replicate q 1
  let cap := exponentOfList cs.length cs
  let s := Module.finrank K U
  let S := f06LinearPivotSet U
  have hcd : S.card = s := f06LinearPivotSet_card U
  have hC := f06CoordinateU8StrictMargin p q S K hN (hcd.symm ▸ hU) (hcd.symm ▸ h8)
  dsimp only at hC
  rw [hcd] at hC
  have hD := f06LinearAnnihilator_finrank_le_coordinate cap 8 U
  change (p + q) * (s * (p + q - s) + Module.finrank K (f06LinearAnnihilator cap 8 U) - 1) < _
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.add_le_add_left hD _) _)).trans_lt hC

/-- Mixed quadratic/cubic caps in the manuscript's exact coordinate order. -/
public theorem f06MixedCaps_bounds (p q : Nat) :
    let cs := List.replicate p 2 ++ List.replicate q 1
    ∀ i, 1 ≤ exponentOfList cs.length cs i ∧ exponentOfList cs.length cs i ≤ 2 := by
  let cs := List.replicate p 2 ++ List.replicate q 1
  let cap := exponentOfList cs.length cs
  dsimp only
  intro i
  change 1 ≤ cap i ∧ cap i ≤ 2
  have hi : cap i ∈ List.ofFn (fun j : Fin cs.length => cap j) := List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [listOfExponent rfl] at hi
  change cap i ∈ List.replicate p 2 ++ List.replicate q 1 at hi
  rcases List.mem_append.mp hi with h | h
  · have he := List.eq_of_mem_replicate h
    omega
  · have he := List.eq_of_mem_replicate h
    omega

/-- Strict margin for the actual linear annihilator at arbitrary upper
degree, with the degree and mixed caps held fixed. -/
public theorem f06LinearStrictMargin_mixed_actual (p q u : Nat)
    (U : Submodule K (Fin (List.replicate p 2 ++ List.replicate q 1).length → K))
    (h2 : 2 ≤ u) (hN : 2 * u + 3 ≤ 2 * p + q)
    (hU : 1 ≤ Module.finrank K U) (hu : Module.finrank K U ≤ u) :
    let cs := List.replicate p 2 ++ List.replicate q 1
    let cap := exponentOfList cs.length cs
    let s := Module.finrank K U
    (p + q) * (s * (p + q - s) + Module.finrank K (f06LinearAnnihilator cap u U) - 1) <
      f06PowerCount cs u * (p + q - s) := by
  let cs := List.replicate p 2 ++ List.replicate q 1
  let cap := exponentOfList cs.length cs
  have hsum : f06Weight cap = 2 * p + q := by
    rw [f06Weight_capsList]
    simp [cs, Nat.mul_comm]
  have hh := f06LinearAnnihilatorRatio cap u U (f06MixedCaps_bounds p q) (by omega)
  rw [listOfExponent rfl] at hh
  let s := Module.finrank K U
  let A := Module.finrank K (f06LinearAnnihilator cap u U)
  let C (m : Nat) := A * m.choose u ≤ f06PowerCount cs u * (m - s).choose (u - s)
  have hc : C cs.length := hh
  have h' : C (p + q) := (congrArg C (show cs.length = p + q by simp [cs])).mp hc
  exact f06LinearStrictMargin_mixed p q u s A h2 hN hU hu h'

public theorem f06LinearStrictMargin_B9_actual (p q u : Nat)
    (U : Submodule K (Fin (List.replicate p 2 ++ List.replicate q 1).length → K))
    (h2 : 2 ≤ u) (_h8 : u ≤ 8) (hN : 2 * u + 3 ≤ 2 * p + q)
    (hU : 1 ≤ Module.finrank K U) (hu : Module.finrank K U ≤ u) :
    let cs := List.replicate p 2 ++ List.replicate q 1
    let cap := exponentOfList cs.length cs
    let s := Module.finrank K U
    (p + q) * (s * (p + q - s) + Module.finrank K (f06LinearAnnihilator cap u U) - 1) <
      f06PowerCount cs u * (p + q - s) :=
  f06LinearStrictMargin_mixed_actual p q u U h2 hN hU hu

end PublicationFormalization.H1053
