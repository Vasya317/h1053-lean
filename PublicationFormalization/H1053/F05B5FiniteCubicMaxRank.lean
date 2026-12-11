module

public import PublicationFormalization.H1053.F05B5FiniteCubicCover
public import PublicationFormalization.H1053.F05B5SquarefreeElevenHilbertSeries
public import PublicationFormalization.H1053.F05B5SevenHilbertSeries

open scoped BigOperators

namespace PublicationFormalization.H1053

@[expose] public def F05B5CoverChoices (K : Type*) [Field K] (squares cubes : Nat) : Prop :=
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let cap := exponentOfList cs.length cs
  ∀ m l p : Nat,
    let a := f05QuadraticMixedDegrees m l p
    f05B5Hilbert squares cubes 3 ≤ m * f05B5Hilbert squares cubes 2 + l * cs.length + p →
    ∃ z : F05SocleCoefficientIndex cap 3 a → K,
      ∀ w : F06LayerIndex cap 3 → K, w ≠ 0 →
        (f05MixedSocleConstraints cap a 3 w).mulVec z ≠ 0

/-- Exact width condition for direct, linear, and quadratic source blocks in
any fixed dual degree, without assuming cubic dual degree. -/
@[expose] public def F05QuadraticCoverChoices (K : Type*) [Field K] (cs : List Nat) (u : Nat) : Prop :=
  let cap := exponentOfList cs.length cs
  ∀ m l p : Nat,
    let a := f05QuadraticMixedDegrees m l p
    f06PowerCount cs u ≤ m * f06PowerCount cs 2 + l * f06PowerCount cs 1 + p →
    ∃ z : F05SocleCoefficientIndex cap u a → K,
      ∀ w : F06LayerIndex cap u → K, w ≠ 0 →
        (f05MixedSocleConstraints cap a u w).mulVec z ≠ 0

private theorem activeWitness_of_cover {K : Type*} [Field K]
    (cs : List Nat) (u m l p : Nat) (hN : u + 2 ≤ cs.sum)
    (choose : F05QuadraticCoverChoices K cs u) :
    F06LateRankWitness K cs (fun i => u + f05QuadraticMixedDegrees m l p i) (cs.sum - u) := by
  classical
  let n := cs.length
  let N := cs.sum
  let T := N - u
  let cap := exponentOfList n cs
  let a := f05QuadraticMixedDegrees m l p
  let d (i : Fin m ⊕ (Fin l ⊕ Fin p)) := N - (u + a i)
  have hT : u + T = f06Weight cap := by
    rw [f06Weight_capsList]; change u + (cs.sum - u) = cs.sum; omega
  have ha (i : Fin m ⊕ (Fin l ⊕ Fin p)) : a i ≤ 2 := by
    rcases i with i | (i | i)
    · exact le_rfl
    · change 1 ≤ 2; decide
    · change 0 ≤ 2; decide
  have hd (i : Fin m ⊕ (Fin l ⊕ Fin p)) : u + a i + d i = f06Weight cap := by
    rw [f06Weight_capsList]; change u + a i + (cs.sum - (u + a i)) = cs.sum
    have h := ha i
    omega
  have countColumns (q : Nat) : Fintype.card (F05SocleConditionIndex cap (f05QuadraticMixedDegrees m l q)) =
      m * f06PowerCount cs 2 + l * f06PowerCount cs 1 + q := by
    rw [Fintype.card_sigma, Fintype.sum_sum_type, Fintype.sum_sum_type]
    change (∑ _ : Fin m, Fintype.card (F06LayerIndex cap 2)) +
      ((∑ _ : Fin l, Fintype.card (F06LayerIndex cap 1)) + (∑ _ : Fin q, Fintype.card (F06LayerIndex cap 0))) = _
    have h0 : Fintype.card (F06LayerIndex cap 0) = 1 := by
      rw [f06BaselineLayer_card]
      have he := f06PowerCount_symmetric cs 0 (Nat.zero_le _)
      simpa only [Nat.sub_zero, f06BaselineCount_socle] using he.symm
    rw [h0, f06BaselineLayer_card, f06BaselineLayer_card]
    simp [Finset.sum_const, add_assoc]
  have hcover (h : Nat) (hw : Fintype.card (F06LayerIndex cap u) ≤
      Fintype.card (F05SocleConditionIndex cap a) + h) :
      ∃ v : F05SocleCoefficientIndex cap u (f05AppendDirectMultipliers a h) → K,
        Function.Surjective (f05MixedRelationMatrix cap (f05AppendDirectMultipliers a h)
          (f05AppendDirectDegrees d T h) u T hT (f05AppendDirectWeight cap a d u T h hT hd) v).mulVec := by
    let b := f05QuadraticMixedDegrees m l (p + h)
    let E : (Fin m ⊕ (Fin l ⊕ Fin p)) ⊕ Fin h ≃ Fin m ⊕ (Fin l ⊕ Fin (p + h)) :=
      (Equiv.sumAssoc _ _ _).trans
        (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumAssoc _ _ _).trans
          (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)))
    have hb : ∀ i, b (E i) = f05AppendDirectMultipliers a h i := by
      rintro ((i | (i | i)) | i) <;> rfl
    change Fintype.card (F06LayerIndex cap u) ≤
      Fintype.card (F05SocleConditionIndex cap (f05QuadraticMixedDegrees m l p)) + h at hw
    rw [f06BaselineLayer_card, countColumns p] at hw
    have hnew : f06PowerCount cs u ≤ m * f06PowerCount cs 2 + l * f06PowerCount cs 1 + (p + h) := by omega
    obtain ⟨v, hv⟩ := choose m l (p + h) hnew
    obtain ⟨z, hz⟩ := f05MixedAvoid_reindex cap (f05AppendDirectMultipliers a h) b u E hb v hv
    exact ⟨z, (f05MixedRelationMatrix_surjective_iff _ _ _ _ _ hT _ z).mpr hz⟩
  obtain ⟨z, hz⟩ := f05MixedMaximalRank_of_directCover cap a d u T hT hd hcover
  let g := f05MixedFamily cap a d u hd z
  refine ⟨g, f05MixedFamily_homogeneous cap a d u hd z, ?_⟩
  change Module.finrank K (f06LayerRelations cap T g d) = _
  rw [← f05MixedRelationMatrix_rank_eq_relations cap a d u T hT hd z, hz]
  have hrow : Fintype.card (F06LayerIndex cap u) = f06PowerCount cs T := by
    rw [f06BaselineLayer_card]
    exact (f06PowerCount_symmetric cs u (by omega)).symm
  have hload : Fintype.card (F05SocleConditionIndex cap a) =
      lateRankLoad Finset.univ (f06PowerCount cs) N (fun i => u + a i) T := by
    rw [Fintype.card_sigma, lateRankLoad]
    apply Finset.sum_congr rfl
    intro i _
    have h := ha i
    have hdi : d i ≤ T := by dsimp [d,T]; omega
    have hdelta : T - d i = a i := by dsimp [d,T]; omega
    change Fintype.card (F06LayerIndex cap (a i)) = if d i ≤ T then f06PowerCount cs (T - d i) else 0
    rw [ite_eq_left hdi, hdelta, f06BaselineLayer_card]
  rw [hrow, hload]

/-- Covering choices imply maximal ranks at every width, including repeated
and inactive occurrences, for source degrees at most two. -/
public theorem f05QuadraticLateRankWitness_of_cover {K ι : Type*} [Field K] [Fintype ι]
    (cs : List Nat) (u : Nat) (hN : u + 2 ≤ cs.sum) (choose : F05QuadraticCoverChoices K cs u)
    (b : ι → Nat) (hb : ∀ i, b i ≤ u + 2) : F06LateRankWitness K cs b (cs.sum - u) := by
  classical
  apply f06LateRankWitness_add_inactive cs b u (by omega)
  let A := {i // u ≤ b i}
  let v (i : A) := b i.val
  let v' (i : A) := v i - u + 3
  let D (t : Nat) := Nat.card {i : A // v' i = t}
  let m := D 5
  let l := D 4
  let p := D 3
  let E (t : Nat) : Fin (D t) ≃ {i : A // v' i = t} := (Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card])).symm
  let F : Fin m ⊕ (Fin l ⊕ Fin p) ≃ A :=
    (Equiv.sumCongr (E 5) (Equiv.sumCongr (E 4) (E 3))).trans
      (f05ThreeDegreeFiberSplit v' (fun i => by dsimp [v']; omega) (fun i => by
        have hi := hb i.val
        dsimp [v', v]
        omega))
  let a (i : Fin m ⊕ (Fin l ⊕ Fin p)) := u + f05QuadraticMixedDegrees m l p i
  have hF' (i : Fin m ⊕ (Fin l ⊕ Fin p)) : v' (F i) = 3 + f05QuadraticMixedDegrees m l p i := by
    rcases i with i | (i | i)
    · exact (E 5 i).property
    · exact (E 4 i).property
    · exact (E 3 i).property
  have hF (i : Fin m ⊕ (Fin l ⊕ Fin p)) : v (F i) = a i := by
    have h1 := (F i).property
    have h2 := hF' i
    dsimp only [v', v] at h2
    change b (F i).val = u + f05QuadraticMixedDegrees m l p i
    omega
  have hv (i : A) : a (F.symm i) = v i := by simpa using (hF (F.symm i)).symm
  exact f06LateRankWitness_reindex cs (cs.sum - u) v a F.symm hv
    (activeWitness_of_cover cs u m l p hN choose)

public theorem f05B5CubicLateRankWitness_of_cover {K ι : Type*} [Field K] [Fintype ι]
    (squares cubes : Nat) (hN : 11 ≤ 2 * cubes + squares) (choose : F05B5CoverChoices K squares cubes)
    (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) := by
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  have hNs : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
  have hdim (t : Nat) (ht : t ≤ 4) : f05B5Hilbert squares cubes t = f06PowerCount cs t := by
    rw [f05B5Hilbert_eq _ _ _ ht]
    exact f05PowerCount_perm List.perm_append_comm _
  have hc : ∀ x ∈ cs, x ≤ 2 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h <;> simp [(List.mem_replicate.mp h).2]
  have h1 : f06PowerCount cs 1 = cs.length := by
    rw [(f05PowerCount_through_cubic cs hc).2.1]
    simp [cs, f05PositiveCaps, List.countP_replicate]
  apply f05QuadraticLateRankWitness_of_cover cs 3 (by omega) _ b hb
  dsimp only [F05QuadraticCoverChoices]
  intro m l p hw
  rw [← hdim 3 (by decide), ← hdim 2 (by decide), h1] at hw
  exact choose m l p hw

/-- Degree `N-3` for every finite list on the profiles passing the
uniform paired-fiber bound. -/
public theorem f05B5Cubic_finiteLateRankWitness {K ι : Type*} [Field K] [Infinite K] [Fintype ι]
    (squares cubes : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) (hc : f05B5DeficientMarginsOK (squares + cubes) cubes = true)
    (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) :=
  f05B5CubicLateRankWitness_of_cover squares cubes hN
    (fun m l p => f05B5Cubic_finiteCover_of_margins squares cubes m l p h6 h19 hN hc) b hb

/-- The finite profiles closed by either the uniform bounds or one of
three independently checked rank constructions. -/
@[expose] public def f05B5FiniteCubicSupported (n c : Nat) : Prop :=
  c ∉ f05B5ExpectedDeficientExceptions n ∨ (n = 6 ∧ c = 5) ∨
    (n = 7 ∧ c = 4) ∨ (n = 11 ∧ c = 0)

public instance (n c : Nat) : Decidable (f05B5FiniteCubicSupported n c) := by
  unfold f05B5FiniteCubicSupported
  infer_instance

public theorem f05B5Cubic_finiteSupportedWitness {K ι : Type*} [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) (hs : f05B5FiniteCubicSupported (squares + cubes) cubes)
    (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) := by
  rcases hs with h | (⟨hn, hc⟩ | (⟨hn, hc⟩ | ⟨hn, hc⟩))
  · exact f05B5Cubic_finiteLateRankWitness squares cubes h6 h19 hN
      (f05B5DeficientMarginsOK_of_not_exception _ _ h6 h19 (by omega) (by omega) h) b hb
  · have hsq : squares = 1 := by omega
    subst squares
    subst cubes
    exact f05B5Boundary_lateRankWitness b hb
  · have hsq : squares = 3 := by omega
    subst squares
    subst cubes
    exact f05B5Seven_lateRankWitness b hb
  · have hsq : squares = 11 := by omega
    subst squares
    subst cubes
    exact f05B5SquarefreeEleven_lateRankWitness b hb

/-- All degrees simultaneously, with the exact sum from §736. The
single nonlinear-layer witness can come from any verified construction. -/
public theorem f05B5GenericHilbertSeries_of_cubicWitness {K ι : Type*} [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (hN : 11 ≤ 2 * cubes + squares) (b : ι → Nat) (hb : ∀ i, b i ≤ 5)
    (witness : let cs := List.replicate cubes 2 ++ List.replicate squares 1
      F06LateRankWitness K cs b (cs.sum - 3)) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * (1 - ∑ i : ι, Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  let cap := exponentOfList cs.length cs
  let degree (i : ι) := cs.sum - b i
  have hsum : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
  have hprod : ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
    by_cases hmax : ∃ i, b i = 5
    · apply f06MixedHilbertSeries_of_nonlinearWitnesses (K := K) squares cubes b 5 (by omega) hb hmax (by decide)
      intro u hu hu' _
      have he : u = 3 := by omega
      subst u
      exact witness
    · have h4 (i : ι) : b i ≤ 4 := by
        have hh := hb i
        have hne : b i ≠ 5 := fun he => hmax ⟨i, he⟩
        omega
      exact f06MixedHilbertSeries_boundedByFour (K := K) squares cubes b 4 (by omega) h4 (by decide)
  obtain ⟨p, hnz, hforce⟩ := hprod
  refine ⟨p, hnz, fun x hx T => ?_⟩
  exact (hforce x hx T).trans (f06Baseline_positiveTruncation_product_eq_sum cs b (by omega) hb T)

/-- The exact sum formula on every uniformly supported finite profile. -/
public theorem f05B5Finite_genericHilbertSeries {K ι : Type*} [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (h6 : 6 ≤ squares + cubes) (h19 : squares + cubes ≤ 19)
    (hN : 11 ≤ 2 * cubes + squares) (hs : f05B5FiniteCubicSupported (squares + cubes) cubes)
    (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * (1 - ∑ i : ι, Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 :=
  f05B5GenericHilbertSeries_of_cubicWitness squares cubes hN b hb
    (f05B5Cubic_finiteSupportedWitness squares cubes h6 h19 hN hs b hb)

end PublicationFormalization.H1053
