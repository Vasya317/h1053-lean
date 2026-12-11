module

public import PublicationFormalization.H1053.F06LefschetzRanks

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K ι : Type*} [Field K] [Fintype ι]

/-- The rank witness expected by the conditional complete Hilbert-series
theorem, with exactly the same generator indices and degrees. -/
@[expose] public def F06LateRankWitness (K : Type*) [Field K] (caps : List Nat)
    (b : ι → Nat) (T : Nat) : Prop :=
  ∃ g : ι → MvPolynomial (Fin caps.length) K,
    (∀ i, (g i).IsHomogeneous (caps.sum - b i)) ∧
    Module.finrank K (f06LayerRelations (exponentOfList caps.length caps) T g
      (fun i => caps.sum - b i)) =
      min (f06PowerCount caps T) (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T)

/-- Reordering the generator occurrences preserves the witness. Equal
degrees still denote distinct coefficient slots; only a degree-preserving
bijection is used, never identification by degree. -/
public theorem f06LateRankWitness_reindex {κ : Type*} [Fintype κ] (caps : List Nat) (T : Nat)
    (b : ι → Nat) (b' : κ → Nat) (E : ι ≃ κ) (hE : ∀ i, b' (E i) = b i)
    (h : F06LateRankWitness K caps b' T) : F06LateRankWitness K caps b T := by
  classical
  obtain ⟨g, hg, hr⟩ := h
  let cap := exponentOfList caps.length caps
  let G := g ∘ E
  have heq : f06LayerRelations cap T G (fun i => caps.sum - b i) =
      f06LayerRelations cap T g (fun i => caps.sum - b' i) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i, a, ha, rfl⟩
      apply Submodule.subset_span
      refine ⟨E i, a, ?_, rfl⟩
      simpa only [hE i] using ha
    · rintro _ ⟨j, a, ha, rfl⟩
      apply Submodule.subset_span
      obtain ⟨i, rfl⟩ := E.surjective j
      refine ⟨i, a, ?_, rfl⟩
      simpa only [hE i] using ha
  have hload : lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T =
      lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b' T := by
    unfold lateRankLoad
    apply Fintype.sum_equiv E
    intro i
    simp only [hE]
  refine ⟨G, fun i => ?_, ?_⟩
  · change (g (E i)).IsHomogeneous (caps.sum - b i)
    rw [← hE i]
    exact hg (E i)
  · rw [heq, hload]
    exact hr

/-- The reindexing can be derived from exact equality of occurrence
counts in every degree, rather than supplied by the caller. -/
public theorem f06LateRankWitness_of_multiplicities {κ : Type*} [Fintype κ] (caps : List Nat) (T : Nat)
    (b : ι → Nat) (b' : κ → Nat)
    (hcount : ∀ s, Nat.card {i // b i = s} = Nat.card {j // b' j = s})
    (h : F06LateRankWitness K caps b' T) : F06LateRankWitness K caps b T := by
  classical
  let F (s : Nat) : {i // b i = s} ≃ {j // b' j = s} := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hcount s)
  let E := (Equiv.sigmaFiberEquiv b).symm.trans
    ((Equiv.sigmaCongrRight F).trans (Equiv.sigmaFiberEquiv b'))
  refine f06LateRankWitness_reindex caps T b b' E (fun i => ?_) h
  change b' (F (b i) ⟨i, rfl⟩).val = b i
  exact (F (b i) ⟨i, rfl⟩).property

/-- For an attained maximum `B`, only dual degrees strictly between `B/2`
and `B` can require a separate layer argument. This uses the actual maximum,
so the same reduction works below 9 without a socle-19 hypothesis. -/
public theorem f06WitnessOutsideMiddle [CharZero K] (caps : List Nat) (b : ι → Nat)
    (B : Nat) (hN : B ≤ caps.sum) (hb : ∀ i, b i ≤ B) (hmax : ∃ i, b i = B)
    (T : Nat) (hT : T ≤ caps.sum) (hside : 2 * (caps.sum - T) ≤ B ∨ B ≤ caps.sum - T) :
    F06LateRankWitness K caps b T := by
  rcases hside with hlow | hhigh
  · obtain ⟨i, hi⟩ := hmax
    have h := f06LowDualDegreeWitness (K := K) caps b B hN (caps.sum - T) hlow i hi
    exact (congrArg (F06LateRankWitness K caps b) (Nat.sub_sub_self hT)).mp h
  · exact f06ExistsLateBoundaryMaximalRank caps T B b (by omega) hb

/-- Reduction for the smaller maxima in §736. The only remaining hypotheses
are middle witnesses before the first zero. For `B≤2` this interval is empty,
including the equality case `B=2, u=1`. -/
public theorem f06GenericHilbertSeries_of_middleWitnesses [Infinite K] [CharZero K]
    (cs : List Nat) (b : ι → Nat) (B : Nat) (hN : 2 * B < cs.sum) (hb : ∀ i, b i ≤ B)
    (hmax : ∃ i, b i = B) :
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    (∀ u, B < 2 * u → u < B →
      (∀ j < cs.sum - u,
        lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b j < f06PowerCount cs j) →
      F06LateRankWitness K cs b (cs.sum - u)) →
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  dsimp only
  intro hmiddle
  apply f06GenericHilbertSeriesFromLayerWitnesses (K := K) cs b hN hb
  intro T hT hprefix
  change F06LateRankWitness K cs b T
  by_cases hm : B < 2 * (cs.sum - T) ∧ cs.sum - T < B
  · simpa only [Nat.sub_sub_self hT] using
      hmiddle (cs.sum - T) hm.1 hm.2 (by simpa only [Nat.sub_sub_self hT] using hprefix)
  · exact f06WitnessOutsideMiddle cs b B (by omega) hb hmax T hT (by omega)

/-- The complete positive-truncation series for an attained maximum `B≤2`,
including §22's exceptional boundary, needs no interior witness premise. -/
public theorem f06GenericHilbertSeries_maxAtMostTwo [Infinite K] [CharZero K]
    (cs : List Nat) (b : ι → Nat) (B : Nat) (hN : 2 * B < cs.sum) (hb : ∀ i, b i ≤ B)
    (hmax : ∃ i, b i = B) (hsmall : B ≤ 2) :
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 :=
  f06GenericHilbertSeries_of_middleWitnesses cs b B hN hb hmax (by omega)

/-- The §736 range `B≤2` for a declared bound, not necessarily attained.
Repeated generators and the empty list are included. -/
public theorem f06GenericHilbertSeries_boundedByTwo [Infinite K] [CharZero K]
    (cs : List Nat) (b : ι → Nat) (B : Nat) (hN : 2 * B < cs.sum) (hb : ∀ i, b i ≤ B)
    (hsmall : B ≤ 2) :
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  by_cases h2 : ∃ i, b i = 2
  · obtain ⟨i, hi⟩ := h2
    have hBi := hb i
    exact f06GenericHilbertSeries_maxAtMostTwo cs b 2 (by omega) (fun j => (hb j).trans hsmall)
      ⟨i, hi⟩ (by decide)
  · have hlow (i : ι) : b i ≤ 1 := by
      have hBi := hb i
      have hne : b i ≠ 2 := fun hi => h2 ⟨i, hi⟩
      omega
    by_cases h1 : ∃ i, b i = 1
    · obtain ⟨i, hi⟩ := h1
      have hBi := hb i
      exact f06GenericHilbertSeries_maxAtMostTwo cs b 1 (by omega) hlow ⟨i, hi⟩ (by decide)
    · have hzero (i : ι) : b i ≤ 0 := by
        have hh := hlow i
        have hne : b i ≠ 1 := fun hi => h1 ⟨i, hi⟩
        omega
      apply f06GenericHilbertSeriesFromLayerWitnesses (K := K) cs b (B := 0) (by omega) hzero
      intro T hT _
      exact f06ExistsLateBoundaryMaximalRank cs T 0 b (by simpa only [Nat.sub_zero] using hT) hzero

/-- MIXED-23-TOP: a nonempty principal open of maximal rank in exactly
the layer N-B+1 for a fixed finite list of late degrees. Includes B=2
whether or not the list has a block of bound B. No full-series assertion. -/
public theorem f06MixedTopLayerMaximalRankOpen [Infinite K] [CharZero K]
    (squares cubes B : Nat) (b : ι → Nat) (hB : 2 ≤ B)
    (hN : 2 * B < 2 * cubes + squares) (hb : ∀ i, b i ≤ B) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    let T := cs.sum - (B - 1)
    ∃ Q : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x Q ≠ 0) ∧
      ∀ x, MvPolynomial.eval x Q ≠ 0 →
        Module.finrank K (f06LayerRelations cap T (f06FamilyFromCoefficients cap degree x) degree) =
          min (f06PowerCount cs T) (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b T) := by
  by_cases h3 : 3 ≤ B
  · exact f06LateUpperLinearMixedMaximalRankOpen squares cubes (B - 1) b
      (by omega) (by omega) (fun i => by have hi := hb i; omega)
  · have h2 : B = 2 := by omega
    subst B
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let T := cs.sum - 1
    have hs : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
    have hWitness : F06LateRankWitness K cs b T := by
      by_cases hmax : ∃ i, b i = 2
      · exact f06WitnessOutsideMiddle cs b 2 (by omega) hb hmax T
          (Nat.sub_le _ _) (Or.inl (by dsimp [T]; omega))
      · exact f06ExistsLateBoundaryMaximalRank cs T 1 b (by rfl) (fun i => by
          have hi := hb i
          have hne : b i ≠ 2 := fun h => hmax ⟨i, h⟩
          omega)
    obtain ⟨Q, hQ, hf⟩ := f06CommonMaximalRankOpen (K := K) cs b {T} (by
      intro s hmem
      rw [Finset.mem_singleton.mp hmem]
      exact hWitness)
    exact ⟨Q, hQ, fun x hx => hf x hx T (Finset.mem_singleton_self T)⟩

/-- For all maxima through 9 the linear and direct layers are also proved.
Only layers in `B/2 < u ≤ B-2` before the first zero still need witnesses. -/
public theorem f06MixedHilbertSeries_of_nonlinearWitnesses [Infinite K] [CharZero K]
    (squares cubes : Nat) (b : ι → Nat) (B : Nat) (hN : 2 * B < 2 * cubes + squares)
    (hb : ∀ i, b i ≤ B) (hmax : ∃ i, b i = B) (h9 : B ≤ 9) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    (∀ u, B < 2 * u → u + 1 < B →
      (∀ j < cs.sum - u,
        lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b j < f06PowerCount cs j) →
      F06LateRankWitness K cs b (cs.sum - u)) →
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  have hcs : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
  dsimp only
  intro hnonlinear
  apply f06GenericHilbertSeries_of_middleWitnesses (K := K) cs b B (by omega) hb hmax
  intro u hmid hlt hprefix
  by_cases hu : u + 1 = B
  · let cap := exponentOfList cs.length cs
    have hr : F06LateRankWitness K cs b (f06Weight cap - u) :=
      f06ExistsLateUpperLinearMaximalRank_B9 (K := K) squares cubes u b
        (by omega) (by omega) (by omega) (fun i => by rw [hu]; exact hb i)
    have hw : f06Weight cap - u = cs.sum - u := congrArg (· - u) (f06Weight_capsList cs)
    exact (congrArg (F06LateRankWitness K cs b) hw).mp hr
  · exact hnonlinear u hmid (by omega) hprefix

/-- Unconditional positive-truncation formula for all mixed bases and
arbitrary fixed finite lists in the manuscript's range `B≤4`. -/
public theorem f06MixedHilbertSeries_boundedByFour [Infinite K] [CharZero K]
    (squares cubes : Nat) (b : ι → Nat) (B : Nat) (hN : 2 * B < 2 * cubes + squares)
    (hb : ∀ i, b i ≤ B) (h4 : B ≤ 4) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  classical
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  have hcs : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image _ b h
    have hBi := hb i
    exact f06MixedHilbertSeries_of_nonlinearWitnesses (K := K) squares cubes b (b i) (by omega)
      (fun j => hi j (Finset.mem_univ _)) ⟨i, rfl⟩ (by omega) (by omega)
  · have hzero (i : ι) : b i ≤ 0 := (h ⟨i, Finset.mem_univ _⟩).elim
    exact f06GenericHilbertSeries_boundedByTwo (K := K) cs b 0 (by omega) hzero (by decide)

/-- In the actual-maximum-9 branch, every degree except the three central
dual degrees follows from the already proved boundary and Lefschetz maps. -/
public theorem f06B9WitnessOutsideCenter [Infinite K] [CharZero K] (squares cubes : Nat)
    (b : ι → Nat) (hN : 19 ≤ 2 * cubes + squares) (hb : ∀ i, b i ≤ 9)
    (hmax : ∃ i, b i = 9) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    ∀ T ≤ cs.sum, (cs.sum - T ≤ 4 ∨ 8 ≤ cs.sum - T) → F06LateRankWitness K cs b T := by
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  have hcs : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
  dsimp only
  intro T hT hside
  change T ≤ cs.sum at hT
  change cs.sum - T ≤ 4 ∨ 8 ≤ cs.sum - T at hside
  change F06LateRankWitness K cs b T
  rcases hside with hlow | hhigh
  · obtain ⟨i, hi⟩ := hmax
    let u := cs.sum - T
    have h' : cs.sum - u = T := Nat.sub_sub_self hT
    have h := f06B9LowDualDegreeWitness (K := K) cs b (by omega) u hlow i hi
    exact (congrArg (F06LateRankWitness K cs b) h').mp h
  · have h8 : T ≤ cs.sum - 8 := by omega
    obtain ⟨q, ⟨x, hx⟩, hq⟩ := f06CommonEarlyAndUpperU8MaximalRankOpen (K := K) squares cubes b hN hb
    let g := f06FamilyFromCoefficients (exponentOfList cs.length cs) (fun i => cs.sum - b i) x
    exact ⟨g, f06FamilyFromCoefficients_homogeneous _ _ x, hq x hx T h8⟩

/-- Exact §736 reduction for actual maximum 9. Only u=5,6,7 before an
earlier zero are hypotheses. After the first zero, the positive truncation
is supplied by the existing full Hilbert-series theorem. -/
public theorem f06B9GenericHilbertSeries_of_centralWitnesses [Infinite K] [CharZero K]
    (squares cubes : Nat) (b : ι → Nat) (hN : 19 ≤ 2 * cubes + squares) (hb : ∀ i, b i ≤ 9)
    (hmax : ∃ i, b i = 9) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    (∀ u, 5 ≤ u → u ≤ 7 →
      (∀ j < cs.sum - u,
        lateRankLoad Finset.univ (f06PowerCount cs) cs.sum b j < f06PowerCount cs j) →
      F06LateRankWitness K cs b (cs.sum - u)) →
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  let cs := List.replicate cubes 2 ++ List.replicate squares 1
  have hcs : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
  dsimp only
  intro hcenter
  apply f06GenericHilbertSeriesFromLayerWitnesses (K := K) cs b (B := 9) (by omega) hb
  intro T hT hprefix
  let u := cs.sum - T
  have ht : cs.sum - u = T := Nat.sub_sub_self hT
  by_cases hmid : 5 ≤ u ∧ u ≤ 7
  · have hw : F06LateRankWitness K cs b (cs.sum - u) :=
      hcenter u hmid.1 hmid.2 (fun j hj => hprefix j (ht ▸ hj))
    exact (congrArg (F06LateRankWitness K cs b) ht).mp hw
  · exact f06B9WitnessOutsideCenter (K := K) squares cubes b hN hb hmax T hT (by
      change u ≤ 4 ∨ 8 ≤ u
      omega)

end PublicationFormalization.H1053
