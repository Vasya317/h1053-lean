module

public import PublicationFormalization.H1053.F06ArbitraryCapB4
public import PublicationFormalization.H1053.F06B9Assembly
public import PublicationFormalization.H1053.F06JointRegularLargeDimension

namespace PublicationFormalization.H1053

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Turn the rank of the normalized linear/direct matrix into the
common-coefficient witness, preserving every generator occurrence. -/
public theorem f06LateRankWitness_of_topLinearRank
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a) (b : ι → Nat) (u : Nat)
    (hN : u+1 ≤ cs.sum) (hnear : ∀ i, b i ≤ u+1)
    (hRank : ∀ m p : Nat,
      let cap := exponentOfList cs.length cs
      let N := f06Weight cap
      ∀ hb : u+(N-u) = N,
      ∃ (g : Fin m → F06LayerIndex cap (N-(u+1)) → K) (a : Fin p → F06LayerIndex cap (N-u) → K),
        (f06TopLinearRelationMatrix cap u (N-u) (N-(u+1)) m p hb g a).rank =
          min (m*cs.length+p) (f06PowerCount cs u)) :
    F06LateRankWitness K cs b (cs.sum-u) := by
  classical
  let n := cs.length
  let cap := exponentOfList n cs
  let N := f06Weight cap
  let T := N-u
  let d := N-(u+1)
  let degree (i : ι) := cs.sum-b i
  have hw : N = cs.sum := f06Weight_capsList cs
  have hT : u+T = N := by dsimp [T]; omega
  have hd : d+1 = T := by dsimp [d,T]; omega
  have hc (i : Fin n) : 1 ≤ cap i := f06PositiveCapOfList cs hcs i
  have hn (i : ι) : T ≤ degree i + 1 := by
    have hi := hnear i
    dsimp [T,degree]
    omega
  let m := Fintype.card {i // degree i+1 = T}
  let p := Fintype.card {i // degree i = T}
  let eL : Fin m ≃ {i // degree i+1 = T} := (Fintype.equivFin _).symm
  let eD : Fin p ≃ {i // degree i = T} := (Fintype.equivFin _).symm
  obtain ⟨g,a,hr⟩ := hRank m p hT
  rw [← f06BaselineLayer_card cs u] at hr
  obtain ⟨G,hG,hR⟩ := f06LiftLinearDirectWitness cap u T d hT hd degree hc hn eL eD g a hr
  have hResult : F06LateRankWitness K cs b T := by
    refine ⟨G,hG,?_⟩
    change Module.finrank K (f06LayerRelations cap T G degree) = _
    rw [hR,f06BaselineLayer_card,f06ActiveColumn_count]
  simpa only [T,hw] using hResult

variable [Infinite K]

/-- Turn a proved strict annihilator budget into the common-coefficient
rank witness, preserving every occurrence in the fixed generator list. -/
public theorem f06LateRankWitness_of_linearAnnihilatorMargin
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a) (b : ι → Nat) (u : Nat)
    (hN : u+1 ≤ cs.sum) (hnear : ∀ i, b i ≤ u+1)
    (hMargin : ∀ U : Submodule K (Fin cs.length → K),
      0 < Module.finrank K U → Module.finrank K U ≤ u →
      let n := cs.length
      let s := Module.finrank K U
      let A := Module.finrank K (f06LinearAnnihilator (exponentOfList n cs) u U)
      n*(s*(n-s)+(A-1)) < f06PowerCount cs u*(n-s)) :
    F06LateRankWitness K cs b (cs.sum-u) := by
  apply f06LateRankWitness_of_topLinearRank cs hcs b u hN hnear
  intro m p
  dsimp only
  intro hb
  rw [← f06BaselineLayer_card cs u]
  apply f06TopLinearMaxRank_of_surjectiveFamily
  intro q hq
  exact f06TopLinearSurjective_of_annihilatorMargin cs hcs u hN m q
    ((f06BaselineLayer_card cs u).ge.trans hq) hMargin hb

/-- Full positive truncation for arbitrary base powers in the range
`B≤4`, `n≥7` and `N>2B`. This includes all fixed finite lists, not just
lists whose maximum equals the declared bound. -/
public theorem f06MonomialHilbert_boundedByFour_largeN [CharZero K]
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a) (hn : 7 ≤ cs.length)
    (b : ι → Nat) (B : Nat) (hB : B ≤ 4) (hN : 2*B < cs.sum) (hb : ∀ i, b i ≤ B) :
    F06MonomialHilbertProductFormula K cs b := by
  classical
  by_cases h4 : ∃ i, b i = 4
  · have hB4 : B = 4 := by obtain ⟨i,hi⟩ := h4; have hh := hb i; omega
    subst B
    exact f06GenericHilbertSeries_of_middleWitnesses cs b 4 hN hb h4 (by
      intro u hu hl _
      have he : u = 3 := by omega
      subst u
      exact f06LateRankWitness_of_linearAnnihilatorMargin cs hcs b 3 (by omega) hb
        (f06LinearStrictMargin_B4_degreeThree cs hcs hn))
  · have hb3 (i : ι) : b i ≤ 3 := by
      have hi := hb i
      have hne : b i ≠ 4 := fun hi => h4 ⟨i,hi⟩
      omega
    by_cases h3 : ∃ i, b i = 3
    · have hB3 : 3 ≤ B := by obtain ⟨i,hi⟩ := h3; have hh := hb i; omega
      exact f06GenericHilbertSeries_of_middleWitnesses cs b 3 (by omega) hb3 h3 (by
        intro u hu hl _
        have he : u = 2 := by omega
        subst u
        exact f06LateRankWitness_of_linearAnnihilatorMargin cs hcs b 2 (by omega) hb3
          (f06LinearStrictMargin_B3_degreeTwo cs hcs hn))
    · have hb2 (i : ι) : b i ≤ min B 2 := by
        have hi := hb i
        have hi3 := hb3 i
        have hne : b i ≠ 3 := fun hi => h3 ⟨i,hi⟩
        exact Nat.le_min.mpr ⟨hi,by omega⟩
      have hsmall : min B 2 ≤ 2 := Nat.min_le_right _ _
      have hsum : 2*(min B 2) < cs.sum :=
        (Nat.mul_le_mul_left 2 (Nat.min_le_left B 2)).trans_lt hN
      exact f06GenericHilbertSeries_boundedByTwo cs b (min B 2) hsum hb2 hsmall

/-- The same complete result for jointly generic homogeneous forms and
an actually regular ordered base sequence, on one nonempty open. -/
public theorem f06JointRegularHilbert_boundedByFour_largeN [CharZero K]
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a) (hn : 7 ≤ cs.length)
    (b : ι → Nat) (B : Nat) (hB : B ≤ 4) (hN : 2*B < cs.sum) (hb : ∀ i, b i ≤ B) :
    F06JointRegularHilbertFormula K cs b := by
  apply f06JointHilbertProduct_with_regular cs b
  apply f06MonomialHilbertProduct_to_joint cs b B hN hb
  exact f06MonomialHilbert_boundedByFour_largeN cs hcs hn b B hB hN hb

end PublicationFormalization.H1053
