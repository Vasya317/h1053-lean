module

public import PublicationFormalization.H1053.F06SocleConstraintMatrix
public import PublicationFormalization.H1053.F06CommonCoefficients
public import PublicationFormalization.H1053.F06BoundaryRanks

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {n : Nat} {K ι : Type*} [Field K]

private theorem weightZero (a : F06Exponent n) (ha : f06Weight a = 0) : a = 0 := by
  apply Finsupp.ext
  intro j
  have h : a j ≤ f06Weight a := Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ j)
  simp only [ha, Nat.le_zero] at h
  simpa using h

private theorem weightOne (a : F06Exponent n) (ha : f06Weight a = 1) :
    ∃ j, a = Finsupp.single j 1 := by
  apply (Finsupp.sum_eq_one_iff a).mp
  rw [Finsupp.sum_of_support_subset a (Finset.subset_univ _) _ (fun _ _ => rfl)]
  exact ha

private theorem singleOne_le (cap : F06Exponent n) (hc : ∀ i, 1 ≤ cap i) (j : Fin n) :
    Finsupp.single j 1 ≤ cap := by
  intro i
  by_cases hi : i = j
  · subst i
    simpa using hc j
  · rw [Finsupp.single_eq_of_ne hi]
    exact Nat.zero_le _

/-- If no active form has a multiplier of degree two or more, all
columns are exactly the linear and direct columns of the socle model. -/
public noncomputable def f06LinearDirectColumnEquiv (cap : F06Exponent n) (T : Nat)
    (degree : ι → Nat) (hc : ∀ i, 1 ≤ cap i) (hnear : ∀ i, T ≤ degree i + 1)
    {m p : Nat} (eL : Fin m ≃ {i // degree i + 1 = T}) (eD : Fin p ≃ {i // degree i = T}) :
    ((Fin m × Fin n) ⊕ Fin p) ≃ F06ActiveColumn cap degree T := by
  classical
  let L (ij : Fin m × Fin n) : F06ActiveColumn cap degree T := by
    have h := (eL ij.1).property
    refine ⟨⟨(eL ij.1).val, by omega⟩, ⟨Finsupp.single ij.2 1, ?_⟩⟩
    apply (f06MemSupport cap _ _).mpr
    refine ⟨singleOne_le cap hc ij.2, ?_⟩
    change f06Weight (Finsupp.single ij.2 1) = T - degree (eL ij.1).val
    rw [f06Weight_single]
    omega
  let D (i : Fin p) : F06ActiveColumn cap degree T := by
    have h := (eD i).property
    refine ⟨⟨(eD i).val, by omega⟩, ⟨0, ?_⟩⟩
    exact (f06MemSupport cap _ _).mpr ⟨zero_le, by simp [h, f06Weight]⟩
  let F := Sum.elim L D
  have hext (a b : F06ActiveColumn cap degree T)
      (h1 : a.1.val = b.1.val) (h2 : a.2.val = b.2.val) : a = b := by
    have hsub : a.1 = b.1 := Subtype.ext h1
    cases a with
    | mk ai ae =>
      cases b with
      | mk bi be =>
        dsimp only at hsub h2
        subst bi
        exact congrArg (Sigma.mk ai) (Subtype.ext h2)
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro a b h
    have h1 := congrArg (fun v : F06ActiveColumn cap degree T => v.1.val) h
    have h2 := congrArg (fun v : F06ActiveColumn cap degree T => v.2.val) h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hgen : a.1 = b.1 := eL.injective (Subtype.ext h1)
        have hexp : Finsupp.single a.2 1 = Finsupp.single b.2 1 := h2
        have hvar : a.2 = b.2 := by
          by_contra hn
          have hz := congrArg (fun x : F06Exponent n => x a.2) hexp
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hn] at hz
          omega
        exact congrArg Sum.inl (Prod.ext hgen hvar)
      | inr b =>
        change (eL a.1).val = (eD b).val at h1
        have hL := (eL a.1).property
        have hD := (eD b).property
        rw [h1] at hL
        omega
    | inr a =>
      cases b with
      | inl b =>
        change (eD a).val = (eL b.1).val at h1
        have hD := (eD a).property
        have hL := (eL b.1).property
        rw [h1] at hD
        omega
      | inr b => exact congrArg Sum.inr (eD.injective (Subtype.ext h1))
  · intro j
    have hle := j.1.property
    have hnext := hnear j.1.val
    have hw := ((f06MemSupport cap j.2.val (T - degree j.1.val)).mp j.2.property).2
    by_cases h : degree j.1.val = T
    · let i := eD.symm ⟨j.1.val, h⟩
      refine ⟨Sum.inr i, hext _ _ ?_ ?_⟩
      · exact congrArg (fun a : {i // degree i = T} => a.val) (eD.apply_symm_apply ⟨j.1.val, h⟩)
      · have hz := weightZero j.2.val (by omega)
        exact hz.symm
    · have hsucc : degree j.1.val + 1 = T := by omega
      let i := eL.symm ⟨j.1.val, hsucc⟩
      obtain ⟨k, hk⟩ := weightOne j.2.val (by omega)
      refine ⟨Sum.inl (i, k), hext _ _ ?_ hk.symm⟩
      exact congrArg (fun a : {i // degree i + 1 = T} => a.val) (eL.apply_symm_apply ⟨j.1.val, hsucc⟩)

public theorem f06LinearDirectColumn_inl (cap : F06Exponent n) (T : Nat)
    (degree : ι → Nat) (hc : ∀ i, 1 ≤ cap i) (hnear : ∀ i, T ≤ degree i + 1)
    {m p : Nat} (eL : Fin m ≃ {i // degree i + 1 = T}) (eD : Fin p ≃ {i // degree i = T})
    (i : Fin m) (j : Fin n) :
    let col := f06LinearDirectColumnEquiv cap T degree hc hnear eL eD (Sum.inl (i, j))
    col.1.val = (eL i).val ∧ col.2.val = Finsupp.single j 1 := by
  unfold f06LinearDirectColumnEquiv
  exact ⟨rfl, rfl⟩

public theorem f06LinearDirectColumn_inr (cap : F06Exponent n) (T : Nat)
    (degree : ι → Nat) (hc : ∀ i, 1 ≤ cap i) (hnear : ∀ i, T ≤ degree i + 1)
    {m p : Nat} (eL : Fin m ≃ {i // degree i + 1 = T}) (eD : Fin p ≃ {i // degree i = T})
    (i : Fin p) :
    let col := f06LinearDirectColumnEquiv cap T degree hc hnear eL eD (Sum.inr i)
    col.1.val = (eD i).val ∧ col.2.val = 0 := by
  unfold f06LinearDirectColumnEquiv
  exact ⟨rfl, rfl⟩

private theorem formSingle (i : Fin n) :
    f06LinearForm (Pi.single i (1 : K)) = MvPolynomial.monomial (Finsupp.single i 1) 1 := by
  classical
  rw [f06LinearForm, Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

/-- Lift a rank witness in the dual row ordering and the separately
numbered linear/direct blocks to the actual shared coefficient family.
Inactive generators are represented by homogeneous zero. -/
public theorem f06LiftLinearDirectWitness [Fintype ι] (cap : F06Exponent n) (u T d : Nat)
    (hb : u + T = f06Weight cap) (hd : d + 1 = T) (degree : ι → Nat)
    (hc : ∀ i, 1 ≤ cap i) (hnear : ∀ i, T ≤ degree i + 1)
    {m p : Nat} (eL : Fin m ≃ {i // degree i + 1 = T}) (eD : Fin p ≃ {i // degree i = T})
    (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap T → K)
    (hr : (f06TopLinearRelationMatrix cap u T d m p hb g a).rank =
      min (m * n + p) (Fintype.card (F06LayerIndex cap u))) :
    ∃ G : ι → MvPolynomial (Fin n) K, (∀ i, (G i).IsHomogeneous (degree i)) ∧
      Module.finrank K (f06LayerRelations cap T G degree) =
        min (Fintype.card (F06LayerIndex cap T)) (Fintype.card (F06ActiveColumn cap degree T)) := by
  classical
  let G (i : ι) : MvPolynomial (Fin n) K :=
    if hl : degree i + 1 = T then f06LayerRepresentative cap d (g (eL.symm ⟨i, hl⟩))
    else if hd' : degree i = T then f06LayerRepresentative cap T (a (eD.symm ⟨i, hd'⟩)) else 0
  have hG (i : ι) : (G i).IsHomogeneous (degree i) := by
    by_cases hl : degree i + 1 = T
    · have he : degree i = d := by omega
      simp only [G, dite_eq_left hl, he]
      exact f06LayerRepresentative_homogeneous cap d _
    · by_cases ha : degree i = T
      · simp only [G, dite_eq_right hl, ha]
        exact f06LayerRepresentative_homogeneous cap T _
      · simp only [G, dite_eq_right hl, dite_eq_right ha]
        exact (MvPolynomial.homogeneousSubmodule (Fin n) K (degree i)).zero_mem
  let e := f06LinearDirectColumnEquiv cap T degree hc hnear eL eD
  let E := f06SocleComplement cap u T hb
  let M := (f06SharedCoefficientMatrix cap degree T).map (MvPolynomial.eval (f06PointOfFamily cap degree G))
  let B := f06TopLinearRelationMatrix cap u T d m p hb g a
  have hM : M.submatrix E e = B := by
    ext t j
    change MvPolynomial.eval (f06PointOfFamily cap degree G)
      (f06SharedCoefficientMatrix cap degree T (E t) (e j)) = B t j
    rw [f06SharedCoefficientMatrix_eval_witness, f06LayerProjection_apply]
    cases j with
    | inl i =>
      obtain ⟨hgen, hmul⟩ := f06LinearDirectColumn_inl cap T degree hc hnear eL eD i.1 i.2
      change (MvPolynomial.monomial (e (Sum.inl i)).2.val 1 * G (e (Sum.inl i)).1.val).coeff (E t).val =
        (f06LinearForm (Pi.single i.2 1) * f06LayerRepresentative cap d (g i.1)).coeff (E t).val
      rw [hmul, hgen, formSingle]
      simp only [G, dite_eq_left (eL i.1).property, eL.symm_apply_apply]
    | inr i =>
      obtain ⟨hgen, hmul⟩ := f06LinearDirectColumn_inr cap T degree hc hnear eL eD i
      change (MvPolynomial.monomial (e (Sum.inr i)).2.val 1 * G (e (Sum.inr i)).1.val).coeff (E t).val =
        (f06LayerRepresentative cap T (a i)).coeff (E t).val
      rw [hmul, hgen]
      have hdir := (eD i).property
      have hn : ¬ degree (eD i).val + 1 = T := by omega
      simp only [G, dite_eq_right hn, dite_eq_left hdir, eD.symm_apply_apply,
        MvPolynomial.monomial_zero', map_one, one_mul]
  refine ⟨G, hG, ?_⟩
  rw [← f06EvaluatedMatrixRank_eq_relations cap degree T G hG]
  change M.rank = _
  rw [← Matrix.rank_submatrix M E e, hM, hr, ← Fintype.card_congr E, ← Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, min_comm]

/-- Upper-layer witness for any cutoff `u+1`. This gives only the
layer `N-u`, not the full series at an arbitrary mixed cutoff. -/
public theorem f06ExistsLateUpperLinearMaximalRank_mixed [Infinite K] [Fintype ι]
    (squares cubes u : Nat) (b : ι → Nat) (h2 : 2 ≤ u)
    (hN : 2 * u + 3 ≤ 2 * cubes + squares) (hb : ∀ i, b i ≤ u + 1) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let T := f06Weight cap - u
    ∃ g : ι → MvPolynomial (Fin cs.length) K,
      (∀ i, (g i).IsHomogeneous (cs.sum - b i)) ∧
      Module.finrank K (f06LayerRelations cap T g fun i => cs.sum - b i) =
        min (f06PowerCount cs T) (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T) := by
  classical
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let cap := exponentOfList cs.length cs
  let N := f06Weight cap
  let T := N - u
  let d := N - (u + 1)
  let degree (i : ι) := cs.sum - b i
  have hw : N = cs.sum := f06Weight_capsList cs
  have hcs : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
  have hT : u + T = N := by dsimp [T]; omega
  have hd : d + 1 = T := by dsimp [d, T]; omega
  have hc (i : Fin cs.length) : 1 ≤ cap i := (f06MixedCaps_bounds cubes squares i).1
  have hnear (i : ι) : T ≤ degree i + 1 := by
    have hi := hb i
    dsimp [T, degree]
    omega
  let m := Fintype.card {i // degree i + 1 = T}
  let p := Fintype.card {i // degree i = T}
  let eL : Fin m ≃ {i // degree i + 1 = T} := (Fintype.equivFin _).symm
  let eD : Fin p ≃ {i // degree i = T} := (Fintype.equivFin _).symm
  obtain ⟨g, a, hr⟩ := f06TopLinearMaximalRank_mixed (K := K) squares cubes u m p h2 hN hT
  change (f06TopLinearRelationMatrix cap u T d m p hT g a).rank = _ at hr
  rw [← f06BaselineLayer_card cs u] at hr
  obtain ⟨G, hG, hR⟩ := f06LiftLinearDirectWitness cap u T d hT hd degree hc hnear eL eD g a hr
  refine ⟨G, hG, ?_⟩
  change Module.finrank K (f06LayerRelations cap T G degree) = _
  rw [hR, f06BaselineLayer_card, f06ActiveColumn_count]

public theorem f06ExistsLateUpperLinearMaximalRank_B9 [Infinite K] [Fintype ι]
    (squares cubes u : Nat) (b : ι → Nat) (h2 : 2 ≤ u) (_h8 : u ≤ 8)
    (hN : 2 * u + 3 ≤ 2 * cubes + squares) (hb : ∀ i, b i ≤ u + 1) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let T := f06Weight cap - u
    ∃ g : ι → MvPolynomial (Fin cs.length) K,
      (∀ i, (g i).IsHomogeneous (cs.sum - b i)) ∧
      Module.finrank K (f06LayerRelations cap T g fun i => cs.sum - b i) =
        min (f06PowerCount cs T) (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T) :=
  f06ExistsLateUpperLinearMaximalRank_mixed squares cubes u b h2 hN hb

/-- A nonempty polynomial principal open on the actual shared coefficient
space, for the upper mixed layer alone and with no degree cap. -/
public theorem f06LateUpperLinearMixedMaximalRankOpen [Infinite K] [Fintype ι]
    (squares cubes u : Nat) (b : ι → Nat) (h2 : 2 ≤ u)
    (hN : 2 * u + 3 ≤ 2 * cubes + squares) (hb : ∀ i, b i ≤ u + 1) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    let T := cs.sum - u
    ∃ Q : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x Q ≠ 0) ∧
      ∀ x, MvPolynomial.eval x Q ≠ 0 →
        Module.finrank K (f06LayerRelations cap T (f06FamilyFromCoefficients cap degree x) degree) =
          min (f06PowerCount cs T) (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T) := by
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let T := cs.sum - u
  obtain ⟨Q, hQ, hforce⟩ := f06CommonMaximalRankOpen (K := K) cs b {T} (by
    intro t ht
    rw [Finset.mem_singleton.mp ht]
    let cap := exponentOfList cs.length cs
    let W (j : Nat) := ∃ g : ι → MvPolynomial (Fin cs.length) K,
      (∀ i, (g i).IsHomogeneous (cs.sum - b i)) ∧
      Module.finrank K (f06LayerRelations cap j g (fun i => cs.sum - b i)) =
        min (f06PowerCount cs j) (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b j)
    have hW : W (f06Weight cap - u) :=
      f06ExistsLateUpperLinearMaximalRank_mixed (K := K) squares cubes u b h2 hN hb
    exact (congrArg W (congrArg (· - u) (f06Weight_capsList cs))).mp hW)
  exact ⟨Q, hQ, fun x hx => hforce x hx T (Finset.mem_singleton_self T)⟩

public theorem f06ExistsLateUpperU8MaximalRank [Infinite K] [Fintype ι]
    (squares cubes : Nat) (b : ι → Nat) (hN : 19 ≤ 2 * cubes + squares)
    (hb : ∀ i, b i ≤ 9) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let T := f06Weight cap - 8
    ∃ g : ι → MvPolynomial (Fin cs.length) K,
      (∀ i, (g i).IsHomogeneous (cs.sum - b i)) ∧
      Module.finrank K (f06LayerRelations cap T g fun i => cs.sum - b i) =
        min (f06PowerCount cs T) (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T) :=
  f06ExistsLateUpperLinearMaximalRank_B9 squares cubes 8 b (by decide) (by decide) hN hb

/-- A nonempty open set of one shared coefficient space handles every
layer T ≤ N-8 for B=9, including the first positive multiplier layer.
No rank statement about T>N-8 is inferred. -/
public theorem f06CommonEarlyAndUpperU8MaximalRankOpen [Infinite K] [Fintype ι]
    (squares cubes : Nat) (b : ι → Nat) (hN : 19 ≤ 2 * cubes + squares) (hb : ∀ i, b i ≤ 9) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    ∃ Q : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x Q ≠ 0) ∧
      ∀ x, MvPolynomial.eval x Q ≠ 0 → ∀ T ≤ cs.sum - 8,
        Module.finrank K (f06LayerRelations cap T (f06FamilyFromCoefficients cap degree x) degree) =
          min (f06PowerCount cs T) (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T) := by
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let L := Finset.range (cs.sum - 8 + 1)
  have hcs : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
  obtain ⟨Q, hQ, hforce⟩ := f06CommonMaximalRankOpen (K := K) cs b L (by
    intro T hT
    have hle : T ≤ cs.sum - 8 := Nat.le_of_lt_succ (Finset.mem_range.mp hT)
    by_cases h : T = cs.sum - 8
    · subst T
      let W (T : Nat) := ∃ g : ι → MvPolynomial (Fin cs.length) K,
        (∀ i, (g i).IsHomogeneous (cs.sum - b i)) ∧
        Module.finrank K (f06LayerRelations (exponentOfList cs.length cs) T g (fun i => cs.sum - b i)) =
          min (f06PowerCount cs T) (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T)
      have hw : f06Weight (exponentOfList cs.length cs) - 8 = cs.sum - 8 := congrArg (· - 8) (f06Weight_capsList cs)
      have hu : W (f06Weight (exponentOfList cs.length cs) - 8) :=
        f06ExistsLateUpperU8MaximalRank (K := K) squares cubes b hN hb
      exact (congrArg W hw).mp hu
    · have hearly : T ≤ cs.sum - 9 := by omega
      exact f06ExistsLateBoundaryMaximalRank cs T 9 b hearly hb)
  refine ⟨Q, hQ, fun x hx T hT => ?_⟩
  exact hforce x hx T (Finset.mem_range.mpr (Nat.lt_succ_of_le hT))

/-- If the planned generator load fills the target at any verified early
layer, all greater degrees are past the first zero. In that case the
entire Hilbert formula follows, with no hypothesis on ranks in deeper
layers. Without this cutoff the deeper layers are still required. -/
public theorem f06GenericHilbertSeries_of_earlyCutoff [Infinite K] [Fintype ι]
    (squares cubes : Nat) (b : ι → Nat) (hN : 19 ≤ 2 * cubes + squares) (hb : ∀ i, b i ≤ 9) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    (∃ j ≤ cs.sum - 8, f06PowerCount cs j ≤ lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b j) →
    ∃ P : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x P ≠ 0) ∧
      ∀ x, MvPolynomial.eval x P ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let cap := exponentOfList cs.length cs
  let degree (i : ι) := cs.sum - b i
  dsimp only
  intro hcut
  obtain ⟨j, hj, hjload⟩ := hcut
  have hcs : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
  have hN' : 2 * 9 < cs.sum := by omega
  obtain ⟨P, ⟨x, hx⟩, hforce⟩ := f06CommonEarlyAndUpperU8MaximalRankOpen (K := K) squares cubes b hN hb
  apply f06GenericHilbertSeriesFromLayerWitnesses (K := K) cs b hN' hb
  intro T _ hbefore
  by_cases hT : T ≤ cs.sum - 8
  · exact ⟨f06FamilyFromCoefficients cap degree x,
      f06FamilyFromCoefficients_homogeneous cap degree x, hforce x hx T hT⟩
  · have hlt : j < T := lt_of_le_of_lt hj (Nat.lt_of_not_ge hT)
    exact ((Nat.not_le_of_lt (hbefore j hlt)) hjload).elim

end PublicationFormalization.H1053
