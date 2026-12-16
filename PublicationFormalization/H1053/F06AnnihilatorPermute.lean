module

public import PublicationFormalization.H1053.F06LinearAnnihilatorPivot

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {n : Nat} {K : Type*} [Field K]

public theorem f06Weight_permute (e : Equiv.Perm (Fin n)) (v : F06Exponent n) :
    f06Weight (v.equivMapDomain e) = f06Weight v := by
  unfold f06Weight
  exact (Fintype.sum_equiv e _ _ (fun i => by simp)).symm

public theorem f06PermuteExponent_le_iff (e : Equiv.Perm (Fin n)) (v cap : F06Exponent n) :
    v.equivMapDomain e ≤ cap.equivMapDomain e ↔ v ≤ cap := by
  constructor
  · intro h i
    simpa only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using h (e i)
  · intro h i
    exact h (e.symm i)

/-- Permuting the variable indices identifies the actual retained monomials
in a fixed degree, not merely the dimensions of their spans. -/
@[expose] public def f06PermuteLayer (e : Equiv.Perm (Fin n)) (cap : F06Exponent n) (u : Nat) :
    F06LayerIndex cap u ≃ F06LayerIndex (cap.equivMapDomain e) u := by
  let E := Finsupp.equivCongrLeft (M := Nat) e
  refine Equiv.subtypeEquiv E (fun v => ?_)
  rw [f06MemSupport, f06MemSupport]
  exact ⟨fun h => ⟨(f06PermuteExponent_le_iff e v cap).2 h.1, (f06Weight_permute e v).trans h.2⟩,
    fun h => ⟨(f06PermuteExponent_le_iff e v cap).1 h.1, (f06Weight_permute e v).symm.trans h.2⟩⟩

public theorem f06PermuteLayer_val (e : Equiv.Perm (Fin n)) (cap : F06Exponent n)
    (u : Nat) (v : F06LayerIndex cap u) :
    (f06PermuteLayer e cap u v).val = v.val.equivMapDomain e := rfl

private theorem coeff_rename (e : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) K)
    (v : F06Exponent n) :
    (MvPolynomial.rename e p).coeff (v.equivMapDomain e) = p.coeff v := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, MvPolynomial.coeff_rename_mapDomain _ e.injective]

private theorem memCapIdeal_rename (e : Equiv.Perm (Fin n)) (cap : F06Exponent n)
    (p : MvPolynomial (Fin n) K) (h : p ∈ f06CapIdeal cap) :
    MvPolynomial.rename e p ∈ f06CapIdeal (cap.equivMapDomain e) := by
  apply (f06MemCapIdealIff _ _).mpr
  intro t ht
  obtain ⟨v,rfl⟩ := (Finsupp.equivCongrLeft (M := Nat) e).surjective t
  change v.equivMapDomain e ≤ cap.equivMapDomain e at ht
  rw [show (Finsupp.equivCongrLeft (M := Nat) e) v = v.equivMapDomain e from rfl, coeff_rename]
  exact (f06MemCapIdealIff cap p).mp h v ((f06PermuteExponent_le_iff e v cap).mp ht)

private theorem linearForm_rename (e : Equiv.Perm (Fin n)) (a : Fin n → K) :
    MvPolynomial.rename e (f06LinearForm a) = f06LinearForm (a ∘ e.symm) := by
  unfold f06LinearForm
  rw [map_sum]
  apply Fintype.sum_equiv e
  intro i
  rw [MvPolynomial.rename_monomial, Finsupp.mapDomain_single]
  simp

private theorem representative_rename (e : Equiv.Perm (Fin n)) (cap : F06Exponent n)
    (u : Nat) (v : F06LayerIndex cap u → K) :
    MvPolynomial.rename e (f06LayerRepresentative cap u v) =
      f06LayerRepresentative (cap.equivMapDomain e) u (v ∘ (f06PermuteLayer e cap u).symm) := by
  change MvPolynomial.rename e (∑ i : F06LayerIndex cap u, MvPolynomial.monomial i.val (v i)) =
    ∑ j : F06LayerIndex (cap.equivMapDomain e) u,
      MvPolynomial.monomial j.val (v ((f06PermuteLayer e cap u).symm j))
  rw [map_sum]
  apply Fintype.sum_equiv (f06PermuteLayer e cap u)
  intro i
  rw [MvPolynomial.rename_monomial, f06PermuteLayer_val,
    Finsupp.equivMapDomain_eq_mapDomain, Equiv.symm_apply_apply]

/-- Change of variables on the actual space of linear forms. -/
public def f06PermuteLinear (K : Type*) [Field K] (e : Equiv.Perm (Fin n)) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.funCongrLeft K K e.symm

private theorem permutedAnnihilator_mem (e : Equiv.Perm (Fin n)) (cap : F06Exponent n)
    (u : Nat) (U : Submodule K (Fin n → K)) (v : f06LinearAnnihilator cap u U) :
    v.val ∘ (f06PermuteLayer e cap u).symm ∈
      f06LinearAnnihilator (cap.equivMapDomain e) u (U.map (f06PermuteLinear K e).toLinearMap) := by
  intro a
  obtain ⟨b,hb,hba⟩ := Submodule.mem_map.mp a.property
  change b ∘ e.symm = a.val at hba
  have h := memCapIdeal_rename e cap _ (v.property ⟨b,hb⟩)
  rw [map_mul,linearForm_rename,representative_rename,hba] at h
  exact h

/-- Annihilator dimension is bounded by the ordinary coordinate-pivot
estimate after any chosen permutation. No genericity assumption or
convergence of points is used. -/
public theorem f06LinearAnnihilator_finrank_le_permutedPivot (cap : F06Exponent n) (u : Nat)
    (U : Submodule K (Fin n → K)) (e : Equiv.Perm (Fin n)) :
    let U' := U.map (f06PermuteLinear K e).toLinearMap
    let cap' := cap.equivMapDomain e
    Module.finrank K (f06LinearAnnihilator cap u U) ≤
      Module.finrank K (f06CoordinateAnnihilator (K := K) cap' (f06LinearPivotSet U') u) := by
  let U' := U.map (f06PermuteLinear K e).toLinearMap
  let cap' := cap.equivMapDomain e
  let W := f06LinearAnnihilator cap u U
  let W' := f06LinearAnnihilator cap' u U'
  let L := LinearEquiv.funCongrLeft K K (f06PermuteLayer e cap u).symm
  let r : W →ₗ[K] W' := (L.toLinearMap.comp W.subtype).codRestrict W'
    (fun v => permutedAnnihilator_mem e cap u U v)
  have hr : Function.Injective r := by
    intro a b h
    apply Subtype.ext
    apply L.injective
    exact congrArg Subtype.val h
  exact (LinearMap.finrank_le_finrank_of_injective hr).trans
    (f06LinearAnnihilator_finrank_le_coordinate cap' u U')

private theorem coordAnnihilator_permute (e : Equiv.Perm (Fin n))
    (cap : F06Exponent n) (S : Finset (Fin n)) (u : Nat) :
    Module.finrank K (f06CoordinateAnnihilator (K := K) (cap.equivMapDomain e) (S.map e.toEmbedding) u) =
      Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) := by
  rw [f06CoordinateAnnihilator_finrank, f06CoordinateAnnihilator_finrank]
  apply Fintype.card_congr
  refine (Equiv.subtypeEquiv (f06PermuteLayer e cap u) (fun t => ?_)).symm
  constructor
  · intro h i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    change (f06PermuteLayer e cap u t).val (e j) = (cap.equivMapDomain e) (e j)
    rw [f06PermuteLayer_val]
    simpa only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using h j hj
  · intro h i hi
    have hmem : e i ∈ S.map e.toEmbedding := Finset.mem_map.mpr ⟨i,hi,rfl⟩
    have hz := h (e i) hmem
    rw [f06PermuteLayer_val] at hz
    simpa only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using hz

/-- Every set of coordinates can be moved after its complement in the
ordering used for leading terms. -/
public theorem f06ExistsPermutation_selectedLast (S : Finset (Fin n)) :
    ∃ e : Equiv.Perm (Fin n), ∀ i ∈ S, ∀ j ∉ S, e j < e i := by
  classical
  have hcard : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hsum : n-S.card+S.card = n := Nat.sub_add_cancel hcard
  let eS : S ≃ Fin S.card := Fintype.equivOfCardEq (by simp)
  let eC : {i : Fin n // i ∉ S} ≃ Fin (n-S.card) := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe])
  let e := (Equiv.sumCompl (fun i => i ∈ S)).symm.trans
    ((Equiv.sumCongr eS eC).trans ((Equiv.sumComm _ _).trans
      (finSumFinEquiv.trans (finCongr hsum))))
  refine ⟨e,?_⟩
  intro i hi j hj
  have hv₁ : (e i).val = n-S.card + (eS ⟨i,hi⟩).val := by
    simp [e, Equiv.sumCompl_symm_apply_of_pos hi, finSumFinEquiv_apply_right]
  have hv₂ : (e j).val = (eC ⟨j,hj⟩).val := by
    simp [e, Equiv.sumCompl_symm_apply_of_neg hj, finSumFinEquiv_apply_left]
  change (e j).val < (e i).val
  rw [hv₁,hv₂]
  have hlt := (eC ⟨j,hj⟩).isLt
  omega

/-- Coordinate restriction is the precise substitute for a nonzero
Pluecker coordinate; a surjective restriction with the correct
cardinality gives an admissible chart. -/
@[expose] public def f06CoordinateRestriction (U : Submodule K (Fin n → K))
    (S : Finset (Fin n)) : U →ₗ[K] (S → K) :=
  LinearMap.pi (fun i => (LinearMap.proj i.val).comp U.subtype)

private theorem moveSelectedToPivots (U : Submodule K (Fin n → K)) (S : Finset (Fin n))
    (honto : Function.Surjective (f06CoordinateRestriction U S)) :
    ∃ e : Equiv.Perm (Fin n), S.map e.toEmbedding ⊆
      f06LinearPivotSet (U.map (f06PermuteLinear K e).toLinearMap) := by
  classical
  obtain ⟨e,horder⟩ := f06ExistsPermutation_selectedLast S
  let T := S.map e.toEmbedding
  let U' := U.map (f06PermuteLinear K e).toLinearMap
  have hIn : T ⊆ f06LinearPivotSet U' := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a,ha⟩ := honto (Pi.single (⟨i,hi⟩ : S) 1)
    let a' : U' := ⟨f06PermuteLinear K e a.val, Submodule.mem_map.mpr ⟨a.val,a.property,rfl⟩⟩
    change e i ∈ f06LinearPivotSet U'
    apply (f06MemLinearPivotSet U' (e i)).mpr
    refine ⟨a',?_,?_⟩
    · have he := congrFun ha ⟨i,hi⟩
      change a.val i = _ at he
      simp only [Pi.single_eq_same] at he
      change a.val (e.symm (e i)) ≠ 0
      rw [Equiv.symm_apply_apply,he]
      exact one_ne_zero
    · intro j hj
      let k := e.symm j
      have hk : e k = j := e.apply_symm_apply j
      have hks : k ∈ S := by
        by_contra hko
        exact (not_lt_of_gt hj) (by simpa only [hk] using horder i hi k hko)
      have hki : k ≠ i := by
        intro h
        exact (ne_of_lt hj) ((congrArg e h).symm.trans hk)
      have he := congrFun ha ⟨k,hks⟩
      change a.val k = _ at he
      have hz : (⟨k,hks⟩ : S) ≠ ⟨i,hi⟩ := fun q => hki (congrArg Subtype.val q)
      change a.val k = 0
      simpa only [Pi.single_eq_of_ne hz] using he
  exact ⟨e,hIn⟩

/-- The coordinate bound applies to every admissible coordinate set,
not only the fixed leading-coordinate set from one variable ordering. -/
public theorem f06LinearAnnihilator_finrank_le_selectedCoordinates (cap : F06Exponent n)
    (u : Nat) (U : Submodule K (Fin n → K)) (S : Finset (Fin n))
    (hsize : S.card = Module.finrank K U)
    (honto : Function.Surjective (f06CoordinateRestriction U S)) :
    Module.finrank K (f06LinearAnnihilator cap u U) ≤
      Module.finrank K (f06CoordinateAnnihilator (K := K) cap S u) := by
  obtain ⟨e,hIn⟩ := moveSelectedToPivots U S honto
  let T := S.map e.toEmbedding
  let U' := U.map (f06PermuteLinear K e).toLinearMap
  have hT : T = f06LinearPivotSet U' := by
    apply Finset.eq_of_subset_of_card_le hIn
    rw [f06LinearPivotSet_card, (f06PermuteLinear K e).finrank_map_eq U]
    rw [show T.card = S.card by exact Finset.card_map _, hsize]
  have hr := f06LinearAnnihilator_finrank_le_permutedPivot cap u U e
  change Module.finrank K (f06LinearAnnihilator cap u U) ≤
    Module.finrank K (f06CoordinateAnnihilator (K := K) (cap.equivMapDomain e)
      (f06LinearPivotSet U') u) at hr
  rw [← hT, show T = S.map e.toEmbedding from rfl, coordAnnihilator_permute] at hr
  exact hr

/-- Any independent set of projected coordinates of cost above the
homogeneous degree forces the actual annihilator to vanish. It need not
already have full dimension. -/
public theorem f06LinearAnnihilator_zero_of_selectedCoordinateCost (cap : F06Exponent n)
    (u : Nat) (U : Submodule K (Fin n → K)) (S : Finset (Fin n))
    (honto : Function.Surjective (f06CoordinateRestriction U S))
    (hcost : u < ∑ i ∈ S, cap i) :
    Module.finrank K (f06LinearAnnihilator cap u U) = 0 := by
  obtain ⟨e,hsubset⟩ := moveSelectedToPivots U S honto
  let cap' := cap.equivMapDomain e
  let T := f06LinearPivotSet (U.map (f06PermuteLinear K e).toLinearMap)
  have hsum : (∑ i ∈ S.map e.toEmbedding, cap' i) = ∑ i ∈ S, cap i := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    change cap (e.symm (e i)) = cap i
    rw [Equiv.symm_apply_apply]
  have hcost' : u < ∑ i ∈ T, cap' i := by
    rw [← hsum] at hcost
    exact hcost.trans_le (Finset.sum_le_sum_of_subset hsubset)
  have hr := f06LinearAnnihilator_finrank_le_permutedPivot cap u U e
  change Module.finrank K (f06LinearAnnihilator cap u U) ≤
    Module.finrank K (f06CoordinateAnnihilator (K := K) cap' T u) at hr
  rw [f06CoordinateAnnihilatorCount, ite_eq_right (not_le_of_gt hcost')] at hr
  exact Nat.eq_zero_of_le_zero hr

/-- A coordinate that is nonzero on one vector of the subspace is a
surjective projection onto its singleton slot. -/
public theorem f06CoordinateRestriction_singleton_surjective (U : Submodule K (Fin n → K))
    (i : Fin n) (a : U) (ha : a.val i ≠ 0) :
    Function.Surjective (f06CoordinateRestriction U ({i} : Finset (Fin n))) := by
  intro y
  let j : ({i} : Finset (Fin n)) := ⟨i,Finset.mem_singleton_self _⟩
  refine ⟨(y j / a.val i) • a,?_⟩
  funext k
  have hk : k = j := Subtype.ext (Finset.mem_singleton.mp k.property)
  rw [hk]
  change y j / a.val i * a.val i = y j
  exact div_mul_cancel₀ _ ha

/-- No vector in a linear space with nonzero common annihilator can
use a variable whose cap alone exceeds the homogeneous degree. -/
public theorem f06Coordinate_eq_zero_of_highCap (cap : F06Exponent n)
    (u : Nat) (U : Submodule K (Fin n → K))
    (hann : 0 < Module.finrank K (f06LinearAnnihilator cap u U))
    (i : Fin n) (hi : u < cap i) (a : U) :
    a.val i = 0 := by
  by_contra hne
  have hz := f06LinearAnnihilator_zero_of_selectedCoordinateCost cap u U {i}
    (f06CoordinateRestriction_singleton_surjective U i a hne)
    (by simpa only [Finset.sum_singleton] using hi)
  omega

/-- Two independent cubic coordinates in degree three already have
total saturation cost four and hence cannot occur in a nonzero stratum. -/
public theorem f06CubicPair_restriction_not_surjective (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hann : 0 < Module.finrank K (f06LinearAnnihilator cap 3 U))
    (i j : Fin n) (hne : i ≠ j) (hi : 2 ≤ cap i) (hj : 2 ≤ cap j) :
    ¬ Function.Surjective (f06CoordinateRestriction U ({i,j} : Finset (Fin n))) := by
  intro hs
  have hz := f06LinearAnnihilator_zero_of_selectedCoordinateCost cap 3 U {i,j} hs (by
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    omega)
  omega

/-- If every coordinate has positive cap, unselected pivots each cost
at least one further degree. This proves the stronger support
restrictions at dimensions two and three. -/
public theorem f06LinearAnnihilator_zero_of_selectedCoordinateBudget (cap : F06Exponent n)
    (u : Nat) (U : Submodule K (Fin n → K)) (S : Finset (Fin n))
    (hcap : ∀ i, 1 ≤ cap i)
    (honto : Function.Surjective (f06CoordinateRestriction U S))
    (hcost : u < (Module.finrank K U - S.card) + ∑ i ∈ S, cap i) :
    Module.finrank K (f06LinearAnnihilator cap u U) = 0 := by
  classical
  obtain ⟨e,hsubset⟩ := moveSelectedToPivots U S honto
  let cap' := cap.equivMapDomain e
  let U' := U.map (f06PermuteLinear K e).toLinearMap
  let T := f06LinearPivotSet U'
  let I := S.map e.toEmbedding
  have hsub : I ⊆ T := hsubset
  have hsumI : (∑ i ∈ I, cap' i) = ∑ i ∈ S, cap i := by
    change (∑ i ∈ S.map e.toEmbedding, cap' i) = _
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    change cap (e.symm (e i)) = cap i
    rw [Equiv.symm_apply_apply]
  have hdiff : (T \ I).card = Module.finrank K U - S.card := by
    rw [Finset.card_sdiff_of_subset hsub]
    change (f06LinearPivotSet U').card - (S.map e.toEmbedding).card = _
    rw [Finset.card_map, f06LinearPivotSet_card, (f06PermuteLinear K e).finrank_map_eq U]
  have hd : (T \ I).card ≤ ∑ i ∈ T \ I, cap' i := calc
    _ = ∑ _i ∈ T \ I, (1 : Nat) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => hcap (e.symm i)
  have hs : (∑ i ∈ T \ I, cap' i) + (∑ i ∈ I, cap' i) = ∑ i ∈ T, cap' i :=
    Finset.sum_sdiff hsub
  have hb : u < ∑ i ∈ T, cap' i := by omega
  have hr := f06LinearAnnihilator_finrank_le_permutedPivot cap u U e
  change Module.finrank K (f06LinearAnnihilator cap u U) ≤
    Module.finrank K (f06CoordinateAnnihilator (K := K) cap' T u) at hr
  rw [f06CoordinateAnnihilatorCount, ite_eq_right (not_le_of_gt hb)] at hr
  exact Nat.eq_zero_of_le_zero hr

/-- For an actual nonzero annihilator, a nonzero coordinate of its
linear partner uses at most the degree remaining after the other pivots. -/
public theorem f06Coordinate_eq_zero_of_pivotBudget (cap : F06Exponent n)
    (u : Nat) (U : Submodule K (Fin n → K)) (hcap : ∀ i, 1 ≤ cap i)
    (hann : 0 < Module.finrank K (f06LinearAnnihilator cap u U))
    (i : Fin n) (hi : u < Module.finrank K U - 1 + cap i) (a : U) :
    a.val i = 0 := by
  by_contra hne
  have hz := f06LinearAnnihilator_zero_of_selectedCoordinateBudget cap u U {i} hcap
    (f06CoordinateRestriction_singleton_surjective U i a hne)
    (by simpa only [Finset.card_singleton,Finset.sum_singleton] using hi)
  omega

/-- In degree three the projection on all cubic-or-higher coordinates
has dimension at most one whenever the common annihilator is nonzero. -/
public theorem f06CubicCoordinateProjection_finrank_le_one (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hann : 0 < Module.finrank K (f06LinearAnnihilator cap 3 U)) :
    let C := Finset.univ.filter (fun i => 2 ≤ cap i)
    Module.finrank K (f06CoordinateRestriction U C).range ≤ 1 := by
  classical
  let C := Finset.univ.filter (fun i => 2 ≤ cap i)
  let R := f06CoordinateRestriction U C
  let V := R.range
  let T := f06LinearPivotSet V
  change Module.finrank K V ≤ 1
  have hT : T.card = Module.finrank K V := f06LinearPivotSet_card V
  have hsurj : Function.Surjective (f06LinearPivotRestriction V) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (f06LinearPivotRestriction_injective V)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hT.symm
  by_contra! h
  have ht : 1 < T.card := hT ▸ h
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp ht
  have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
  let S : Finset (Fin n) := {i.val,j.val}
  have hmem (k : S) : k.val = i.val ∨ k.val = j.val := by
    have hk : k.val ∈ ({i.val,j.val} : Finset (Fin n)) := k.property
    rcases Finset.mem_insert.mp hk with he|he
    · exact Or.inl he
    · exact Or.inr (Finset.mem_singleton.mp he)
  let incC (k : S) : C := ⟨k.val, by
    rcases hmem k with he|he
    · rw [he]
      exact i.property
    · rw [he]
      exact j.property⟩
  let inc (k : S) : T := ⟨incC k, by
    rcases hmem k with he|he
    · rw [show incC k = i from Subtype.ext he]
      exact hi
    · rw [show incC k = j from Subtype.ext he]
      exact hj⟩
  have hi' : Function.Injective inc := by
    intro a b he
    exact Subtype.ext (congrArg (fun t : T => t.val.val) he)
  have hs : Function.Surjective (f06CoordinateRestriction U S) := by
    intro y
    let z : T → K := Function.extend inc y (fun _ => 0)
    obtain ⟨v,hv⟩ := hsurj z
    obtain ⟨a,ha⟩ := LinearMap.mem_range.mp v.property
    refine ⟨a,?_⟩
    funext k
    change a.val k.val = y k
    have ha' := congrFun ha (inc k).val
    change a.val k.val = v.val (inc k).val at ha'
    have hv' := congrFun hv (inc k)
    change v.val (inc k).val = z (inc k) at hv'
    exact ha'.trans (hv'.trans (hi'.extend_apply y _ k))
  exact f06CubicPair_restriction_not_surjective cap U hann i.val j.val hne
    (Finset.mem_filter.mp i.property).2 (Finset.mem_filter.mp j.property).2 hs

end PublicationFormalization.H1053
