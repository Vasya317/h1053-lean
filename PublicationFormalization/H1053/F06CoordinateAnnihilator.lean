module

public import PublicationFormalization.H1053.F06BaseHilbert

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

/-- Multiplying by one variable cannot cancel different retained monomials:
each unsaturated input exponent contributes to a different output. -/
public theorem f06X_mul_memCapIdeal_iff (cap : F06Exponent n) (i : Fin n)
    (p : MvPolynomial (Fin n) K) :
    MvPolynomial.X i * p ∈ f06CapIdeal cap ↔
      ∀ e ≤ cap, e i < cap i → p.coeff e = 0 := by
  classical
  constructor
  · intro hp e he hi
    have htarget : Finsupp.single i 1 + e ≤ cap := by
      intro j
      rw [Finsupp.add_apply]
      by_cases hj : i = j
      · subst j
        rw [Finsupp.single_eq_same]
        omega
      · simpa [Finsupp.single_eq_of_ne' hj] using he j
    have hz := (f06MemCapIdealIff cap _).mp hp _ htarget
    rwa [MvPolynomial.coeff_X_mul] at hz
  · intro hp
    apply (f06MemCapIdealIff cap _).mpr
    intro t ht
    rw [MvPolynomial.coeff_X_mul']
    by_cases hi : i ∈ t.support
    · rw [ite_eq_left hi]
      apply hp _ (tsub_le_self.trans ht)
      have hti := ht i
      have htne := Finsupp.mem_support_iff.mp hi
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · rw [ite_eq_right hi]

public abbrev F06SaturatedIndex (cap : F06Exponent n) (S : Finset (Fin n)) (u : Nat) :=
  {e : F06LayerIndex cap u // ∀ i ∈ S, e.val i = cap i}

/-- Degree-u coordinate model of the common annihilator of the selected
variables. Coordinates outside the saturated subset are zero. -/
public def f06CoordinateAnnihilator (cap : F06Exponent n) (S : Finset (Fin n)) (u : Nat) :
    Submodule K (F06LayerIndex cap u → K) where
  carrier := {v | ∀ e : F06LayerIndex cap u, (¬ ∀ i ∈ S, e.val i = cap i) → v e = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hv hw e h => by simp [hv e h, hw e h]
  smul_mem' := fun _ _ hv e h => by simp [hv e h]

/-- Saturation is equivalent to annihilation in the actual power quotient,
for every homogeneous representative of this degree. -/
public theorem f06CoordinateAnnihilator_iff (cap : F06Exponent n) (S : Finset (Fin n))
    (u : Nat) (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous u) :
    f06LayerProjection cap u p ∈ f06CoordinateAnnihilator (K := K) cap S u ↔
      ∀ i ∈ S, MvPolynomial.X i * p ∈ f06CapIdeal cap := by
  classical
  change (∀ e : F06LayerIndex cap u, (¬ ∀ i ∈ S, e.val i = cap i) →
    f06LayerProjection cap u p e = 0) ↔ _
  constructor
  · intro h i hi
    apply (f06X_mul_memCapIdeal_iff cap i p).mpr
    intro e he hecap
    by_cases hdeg : e.degree = u
    · have hweight : f06Weight e = u := by
        unfold f06Weight
        rw [← Finsupp.degree_eq_sum, hdeg]
      let j : F06LayerIndex cap u := ⟨e, (f06MemSupport cap e u).mpr ⟨he, hweight⟩⟩
      have hz := h j (fun hall => (ne_of_lt hecap) (hall i hi))
      rwa [f06LayerProjection_apply] at hz
    · exact hp.coeff_eq_zero hdeg
  · intro h e hfail
    obtain ⟨i, hf⟩ := not_forall.mp hfail
    have hi : i ∈ S := by
      by_contra hn
      exact hf (fun ha => (hn ha).elim)
    have hneq : e.val i ≠ cap i := fun he => hf (fun _ => he)
    have hbound := ((f06MemSupport cap e.val u).mp e.property).1
    rw [f06LayerProjection_apply]
    exact (f06X_mul_memCapIdeal_iff cap i p).mp (h i hi) _ hbound
      (lt_of_le_of_ne (hbound i) hneq)

/-- Restriction to saturated monomials and extension by zero are inverse
linear maps. This proves the dimension statement, not just an upper bound. -/
public noncomputable def f06CoordinateAnnihilatorEquiv (cap : F06Exponent n)
    (S : Finset (Fin n)) (u : Nat) :
    f06CoordinateAnnihilator (K := K) cap S u ≃ₗ[K] (F06SaturatedIndex cap S u → K) := by
  classical
  refine
    { toFun := fun v e => v.val e.val
      invFun := fun v => ⟨fun e => if h : ∀ i ∈ S, e.val i = cap i then v ⟨e, h⟩ else 0,
        fun e h => dite_eq_right h⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · intro v
    apply Subtype.ext
    funext e
    change (if h : ∀ i ∈ S, e.val i = cap i then v.val e else 0) = v.val e
    by_cases hs : ∀ i ∈ S, e.val i = cap i
    · rw [dite_eq_left hs]
    · rw [dite_eq_right hs]
      exact (v.property e hs).symm
  · intro v
    funext e
    change (if h : ∀ i ∈ S, e.val.val i = cap i then v ⟨e.val, h⟩ else 0) = v e
    rw [dite_eq_left e.property]

public theorem f06CoordinateAnnihilator_finrank (cap : F06Exponent n) (S : Finset (Fin n))
    (u : Nat) (K : Type*) [Field K] :
    Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) =
      Fintype.card (F06SaturatedIndex cap S u) := by
  classical
  rw [(f06CoordinateAnnihilatorEquiv (K := K) cap S u).finrank_eq,
    Module.finrank_fintype_fun_eq_card]

/-- Caps on unselected variables, listed in an arbitrary finite order.
No geometric assumption is made about the selected set. -/
@[expose] public noncomputable def f06RemainingCaps (cap : F06Exponent n) (S : Finset (Fin n)) : List Nat :=
  List.ofFn (fun i : Fin (Fintype.card {j : Fin n // j ∉ S}) =>
    cap ((Fintype.equivFin {j : Fin n // j ∉ S}).symm i).val)

private noncomputable def remainingIndex (cap : F06Exponent n) (S : Finset (Fin n)) :
    Fin (f06RemainingCaps cap S).length ≃ {j : Fin n // j ∉ S} :=
  (finCongr (List.length_ofFn)).trans (Fintype.equivFin _).symm

private noncomputable def remainingExponent (cap : F06Exponent n) (S : Finset (Fin n))
    (e : F06Exponent n) : F06Exponent (f06RemainingCaps cap S).length :=
  Finsupp.equivFunOnFinite.symm (fun i => e (remainingIndex cap S i).val)

private theorem remainingExponent_apply (cap : F06Exponent n) (S : Finset (Fin n))
    (e : F06Exponent n) (i : Fin (f06RemainingCaps cap S).length) :
    remainingExponent cap S e i = e (remainingIndex cap S i).val := by
  simp [remainingExponent]

private theorem remainingCap_eq (cap : F06Exponent n) (S : Finset (Fin n)) :
    remainingExponent cap S cap = exponentOfList (f06RemainingCaps cap S).length (f06RemainingCaps cap S) := by
  ext i
  rw [remainingExponent_apply]
  let l := f06RemainingCaps cap S
  have hread : exponentOfList l.length l i = (l[i.val]?).getD 0 :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
      (fun j : Fin l.length => (l[j.val]?).getD 0)) i
  change _ = exponentOfList l.length l i
  rw [hread, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  change _ = (List.ofFn _)[i.val]
  rw [List.getElem_ofFn]
  rfl

private theorem weight_split (cap e : F06Exponent n) (S : Finset (Fin n)) :
    f06Weight e = (∑ i ∈ S, e i) + f06Weight (remainingExponent cap S e) := by
  unfold f06Weight
  simp_rw [remainingExponent_apply]
  rw [Equiv.sum_comp (remainingIndex cap S) (fun i : {j // j ∉ S} => e i.val)]
  rw [Finset.sum_subtype S (fun _ => Iff.rfl)]
  exact (Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S) (fun i => e i)).symm

private theorem remainingDegree {cap : F06Exponent n} {S : Finset (Fin n)} {u : Nat}
    (e : F06SaturatedIndex cap S u) :
    u = (∑ i ∈ S, cap i) + f06Weight (remainingExponent cap S e.val.val) := by
  have he := weight_split cap e.val.val S
  rw [((f06MemSupport cap e.val.val u).mp e.val.property).2,
    Finset.sum_congr rfl e.property] at he
  exact he

private noncomputable def saturatedRemainingEquiv (cap : F06Exponent n)
    (S : Finset (Fin n)) (u : Nat) (hu : ∑ i ∈ S, cap i ≤ u) :
    F06SaturatedIndex cap S u ≃
      F06LayerIndex (exponentOfList (f06RemainingCaps cap S).length (f06RemainingCaps cap S))
        (u - ∑ i ∈ S, cap i) := by
  classical
  let E := remainingIndex cap S
  let cap' := exponentOfList (f06RemainingCaps cap S).length (f06RemainingCaps cap S)
  have capAt (i : Fin (f06RemainingCaps cap S).length) : cap' i = cap (E i).val :=
    (congrArg (fun a : F06Exponent (f06RemainingCaps cap S).length => a i)
      (remainingCap_eq cap S).symm).trans (remainingExponent_apply cap S cap i)
  let restore (a : F06Exponent (f06RemainingCaps cap S).length) : F06Exponent n :=
    Finsupp.equivFunOnFinite.symm (fun i => if hi : i ∈ S then cap i else a (E.symm ⟨i, hi⟩))
  have restoreApply (a : F06Exponent (f06RemainingCaps cap S).length) (i : Fin n) :
      restore a i = if hi : i ∈ S then cap i else a (E.symm ⟨i, hi⟩) := by
    simp [restore]
  have restoreOutside (a : F06Exponent (f06RemainingCaps cap S).length) :
      remainingExponent cap S (restore a) = a := by
    ext i
    rw [remainingExponent_apply, restoreApply, dite_eq_right (E i).property]
    exact congrArg a (E.symm_apply_apply i)
  refine
    { toFun := fun e => ⟨remainingExponent cap S e.val.val, ?_⟩
      invFun := fun a => ⟨⟨restore a.val, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (f06MemSupport _ _ _).mpr
    have hb := ((f06MemSupport cap e.val.val u).mp e.val.property).1
    refine ⟨fun i => ?_, by have hh := remainingDegree e; omega⟩
    change remainingExponent cap S e.val.val i ≤ cap' i
    rw [capAt, remainingExponent_apply]
    exact hb ((E i).val)
  · apply (f06MemSupport _ _ _).mpr
    have ha := (f06MemSupport cap' a.val _).mp a.property
    have hs (i : Fin n) (hi : i ∈ S) : restore a.val i = cap i := by
      rw [restoreApply, dite_eq_left hi]
    constructor
    · intro i
      by_cases hi : i ∈ S
      · rw [hs i hi]
      · rw [restoreApply, dite_eq_right hi]
        have hbound := ha.1 (E.symm ⟨i, hi⟩)
        change _ ≤ cap' _ at hbound
        rw [capAt] at hbound
        exact hbound.trans_eq (congrArg (fun j : {j : Fin n // j ∉ S} => cap j.val) (E.apply_symm_apply ⟨i, hi⟩))
    · rw [weight_split, restoreOutside, Finset.sum_congr rfl hs, ha.2]
      exact Nat.add_sub_of_le hu
  · intro i hi
    rw [restoreApply, dite_eq_left hi]
  · intro e
    apply Subtype.ext
    apply Subtype.ext
    ext i
    rw [restoreApply]
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi]
      exact (e.property i hi).symm
    · rw [dite_eq_right hi, remainingExponent_apply]
      exact congrArg (fun j : {j : Fin n // j ∉ S} => e.val.val j.val) (E.apply_symm_apply ⟨i, hi⟩)
  · intro a
    exact Subtype.ext (restoreOutside a.val)

/-- Exact Hilbert coefficient for a coordinate common annihilator.
In a mixed 2/3 algebra, selecting i square and j cubic variables costs
degree i+2j before any unselected variable can contribute. -/
public theorem f06CoordinateAnnihilatorCount (cap : F06Exponent n) (S : Finset (Fin n))
    (u : Nat) (K : Type*) [Field K] :
    Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) =
      if ∑ i ∈ S, cap i ≤ u then f06PowerCount (f06RemainingCaps cap S) (u - ∑ i ∈ S, cap i) else 0 := by
  classical
  rw [f06CoordinateAnnihilator_finrank]
  by_cases hu : ∑ i ∈ S, cap i ≤ u
  · rw [ite_eq_left hu, Fintype.card_congr (saturatedRemainingEquiv cap S u hu), f06BaselineLayer_card]
  · rw [ite_eq_right hu]
    let _ : IsEmpty (F06SaturatedIndex cap S u) := ⟨fun e => by have h := remainingDegree e; omega⟩
    exact Fintype.card_eq_zero

end PublicationFormalization.H1053
