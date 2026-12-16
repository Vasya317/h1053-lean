module

public import PublicationFormalization.H1053.F06SupportedAnnihilatorCharts
public import PublicationFormalization.H1053.F06ProjectiveSocleAvoidance
public import PublicationFormalization.H1053.F06ArbitraryCapB4Assembly
public import PublicationFormalization.H1053.F06SmallB4Rank

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K] {n : Nat}

private theorem b3_num_scale (n s D : Nat) (hn : 0 < n)
    (hs : 2*D < (n-1)*(n-s)) : n*D < n.choose 2*(n-s) := by
  have hc : 2*n.choose 2 = n*(n-1) := by
    rw [← show n.descFactorial 2 = 2*n.choose 2 from Nat.descFactorial_eq_factorial_mul_choose n 2]
    simp [Nat.descFactorial_succ,Nat.mul_comm]
  have h : 2*(n*D) < 2*(n.choose 2*(n-s)) := calc
    _ = n*(2*D) := by ring
    _ < n*((n-1)*(n-s)) := Nat.mul_lt_mul_of_pos_left hs hn
    _ = (2*n.choose 2)*(n-s) := by rw [hc]; ring
    _ = _ := by ring
  by_contra! hb
  exact (not_le_of_gt h) (Nat.mul_le_mul_left 2 hb)

/-- Exact strict budgets for the three degree-two strata. At dimensions
3--5, one nonsquare cap is forced by the strict socle hypothesis. -/
public theorem f06B3IncidenceBudgets (n q r : Nat) (hn : 3 ≤ n)
    (hq : q+r = n) (hr : n ≤ 5 → 0 < r) :
    let H := n.choose 2+r
    n*(q+n-3) < H*(n-1) ∧
    n*(n-1) < H*(n-1) ∧
    n*(2*(q-2)) < H*(n-2) := by
  dsimp only
  by_cases hl : 6 ≤ n
  · have hp : 0 < n := by omega
    have he1 : 2*(q+n-3) < (n-1)*(n-1) := by
      obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le hl
      have h1 : n-1 = 5+t := by omega
      have hD : 2*(q+n-3) ≤ 2*(9+2*t) := by omega
      have hf : (5+t)*(5+t) = 2*(9+2*t)+(t^2+6*t+7) := by ring
      rw [h1,hf]
      omega
    have he2 : 2*(n-1) < (n-1)*(n-1) := by
      obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le hl
      have h1 : n-1 = 5+t := by omega
      have he' : (5+t)*(5+t) = 2*(5+t)+(t^2+8*t+15) := by ring
      rw [h1,he']
      omega
    have he3 : 2*(2*(q-2)) < (n-1)*(n-2) := by
      obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le hl
      have h1 : n-1 = 5+t := by omega
      have h2 : n-2 = 4+t := by omega
      have hD : 2*(2*(q-2)) ≤ 4*(4+t) := by omega
      have hf : (5+t)*(4+t) = 4*(4+t)+(t^2+5*t+4) := by ring
      rw [h1,h2,hf]
      omega
    have hH : n.choose 2 ≤ n.choose 2+r := Nat.le_add_right _ _
    exact ⟨(b3_num_scale n 1 _ hp he1).trans_le (Nat.mul_le_mul_right _ hH),
      (b3_num_scale n 1 _ hp he2).trans_le (Nat.mul_le_mul_right _ hH),
      (b3_num_scale n 2 _ hp he3).trans_le (Nat.mul_le_mul_right _ hH)⟩
  · have hr' : 0 < r := hr (by omega)
    interval_cases n <;> norm_num [Nat.choose] <;> omega

/-- Arbitrary-size supported charts and the exact finite-parameter
avoidance lemma, without any hypothesis on the shape of the support. -/
public theorem f06TopLinearSurjective_of_supportedBudgets [Infinite K]
    (cap : F06Exponent n) (u b d m p : Nat) (hb : u+b = f06Weight cap)
    (hd : u+1+d = f06Weight cap)
    (hbudget : ∀ w : F06LayerIndex cap u → K, w ≠ 0 →
      let U := LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin
      let s := Module.finrank K U
      ∃ W : Finset (Fin n), (∀ a : U, ∀ j ∉ W, a.val j = 0) ∧
        s*(W.card-s)+(Module.finrank K (f06LinearAnnihilator cap u U)-1) <
          (f06SocleConstraintMatrix cap u m p w).rank) :
    ∃ (g : Fin m → F06LayerIndex cap d → K) (a : Fin p → F06LayerIndex cap b → K),
      Function.Surjective (f06TopLinearRelationMatrix cap u b d m p hb g a).mulVec := by
  classical
  let h := Fintype.card (F06LayerIndex cap u)
  let e : Fin h ≃ F06LayerIndex cap u := (Fintype.equivFin _).symm
  let I := Σ _W : Finset (Fin n), Σ S : Finset (Fin n), Σ F : Finset (Fin h),
    F × ((Fᶜ : Finset (Fin h)) ↪ S × F06LayerIndex cap (u+1))
  let σ (i : I) := F06ProjectiveParameters (F06SupportedChartParameters i.2.1 i.1) i.2.2.2.1
  let _ (i : I) : Fintype (σ i) := by dsimp [σ]; infer_instance
  let P (i : I) := f06ProjectiveKernelFormula
    ((f06SupportedAnnihilatorMatrix (K := K) cap u i.2.1 i.1).submatrix id e)
      i.2.2.1 i.2.2.2.1 i.2.2.2.2
  apply f06TopLinearSurjective_of_projectiveCover cap u b d m p hb hd (σ := σ)
    (fun i t => (P i).2 (e.symm t))
  intro w hw
  let U := LinearMap.ker (f06FixedWLinearMatrix cap u w).mulVecLin
  have hmem : w ∈ f06LinearAnnihilator cap u U := by
    change ∀ t : U, f06LinearForm t.val * f06LayerRepresentative cap u w ∈ f06CapIdeal cap
    intro t
    exact (f06FixedWLinearMatrix_mem_ker cap u w t.val).mp t.property
  let wU : f06LinearAnnihilator cap u U := ⟨w,hmem⟩
  have hwU : wU ≠ 0 := fun he => hw (congrArg Subtype.val he)
  obtain ⟨W,hW,hB⟩ := hbudget w hw
  obtain ⟨S,F,k,r,c,x,hc,_,hs,hcount,hden,hcoords⟩ :=
    f06SupportedProjectiveAnnihilator_covers cap u h W U hW e wU hwU
  let i : I := ⟨W,S,F,k,r⟩
  let den := MvPolynomial.eval x (P i).1
  have hD : den ≠ 0 := hden
  have hCount : Fintype.card (σ i) < (f06SocleConstraintMatrix cap u m p w).rank := by
    change Fintype.card (F06ProjectiveParameters (F06SupportedChartParameters S W) k) < _
    rw [hcount,hs]
    exact hB
  refine ⟨i,x,c*den,mul_ne_zero hc hD,hCount,?_⟩
  intro t
  have he := congrFun hcoords (e.symm t)
  change c*w (e (e.symm t)) = MvPolynomial.eval x ((P i).2 (e.symm t))/den at he
  rw [e.apply_symm_apply] at he
  rw [← (eq_div_iff hD).mp he]
  ring

private theorem b3_remaining_caps (cap : F06Exponent n) (S : Finset (Fin n))
    (hcap : ∀ i, 1 ≤ cap i) :
    (f06RemainingCaps cap S).length = n-S.card ∧
      ∀ a ∈ f06RemainingCaps cap S, 1 ≤ a := by
  classical
  refine ⟨?_,?_⟩
  · rw [f06RemainingCaps,List.length_ofFn,Fintype.card_subtype_compl (fun j => j ∈ S),
      Fintype.card_fin,Fintype.card_subtype,Finset.filter_univ_mem]
  · intro a ha
    change a ∈ List.ofFn _ at ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hcap _

private theorem b3_square_annihilators (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hcap : ∀ i, 1 ≤ cap i)
    (hQ : ∀ a : U, ∀ j ∉ f06SquareCoordinates cap, a.val j = 0) :
    let s := Module.finrank K U
    let A := Module.finrank K (f06LinearAnnihilator cap 2 U)
    (s=1 → A ≤ n-1) ∧ (s=2 → A ≤ 1) := by
  classical
  let S := f06LinearPivotSet U
  let s := Module.finrank K U
  let A := Module.finrank K (f06LinearAnnihilator cap 2 U)
  let cs := f06RemainingCaps cap S
  have hS : S.card = s := f06LinearPivotSet_card U
  have hw : (∑ j ∈ S, cap j) = s := by
    rw [← hS]
    calc
      _ = ∑ _j ∈ S, (1 : Nat) := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨a,ha,_⟩ := (f06MemLinearPivotSet U j).mp hj
        have hp : j ∈ f06SquareCoordinates cap := by
          by_contra hb
          exact ha (hQ a j hb)
        exact (Finset.mem_filter.mp hp).2
      _ = _ := by simp
  have hb (h : s ≤ 2) : A ≤ f06PowerCount cs (2-s) := by
    have hh := f06LinearAnnihilator_finrank_le_coordinate cap 2 U
    change A ≤ Module.finrank K (f06CoordinateAnnihilator (K := K) cap S 2) at hh
    rwa [f06CoordinateAnnihilatorCount,hw,ite_eq_left h] at hh
  obtain ⟨hlen,hpos⟩ := b3_remaining_caps cap S hcap
  obtain ⟨h0,h1,_,_⟩ := f06PowerCount_degreeThree_arbitrary cs hpos
  change (s=1 → A ≤ n-1) ∧ (s=2 → A ≤ 1)
  refine ⟨fun hs => ?_,fun hs => ?_⟩
  · have hd := hb (by omega)
    rw [hs] at hd
    change A ≤ f06PowerCount cs 1 at hd
    rw [h1,hlen,hS,hs] at hd
    exact hd
  · have hd := hb (by omega)
    rw [hs] at hd
    change A ≤ f06PowerCount cs 0 at hd
    rwa [h0] at hd

private theorem b3_nonsquare_line (cap : F06Exponent n)
    (U : Submodule K (Fin n → K)) (hcap : ∀ i, 1 ≤ cap i)
    (hs : Module.finrank K U = 1) (i : Fin n) (hi : 2 ≤ cap i)
    (a : U) (ha : a.val i ≠ 0) :
    Module.finrank K (f06LinearAnnihilator cap 2 U) ≤ 1 := by
  classical
  let S : Finset (Fin n) := {i}
  have hS : S.card = Module.finrank K U := by simp [S,hs]
  have hw : (∑ j ∈ S, cap j) = cap i := Finset.sum_singleton _ _
  have hp := f06LinearAnnihilator_finrank_le_selectedCoordinates cap 2 U S hS
    (f06CoordinateRestriction_singleton_surjective U i a ha)
  rw [f06CoordinateAnnihilatorCount,hw] at hp
  by_cases he : cap i = 2
  · rw [he,ite_eq_left le_rfl] at hp
    exact hp.trans (f06PowerCount_degreeThree_arbitrary _ (b3_remaining_caps cap S hcap).2).1.le
  · rw [ite_eq_right (by omega : ¬cap i ≤ 2)] at hp
    exact hp.trans (by decide)

private theorem b3_actual_budgets (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (hn : 3 ≤ cs.length) (hN : 6 < cs.sum) (m p : Nat)
    (hD : f06PowerCount cs 2 ≤ m*cs.length+p) :
    let cap := exponentOfList cs.length cs
    ∀ w : F06LayerIndex cap 2 → K, w ≠ 0 →
      let U := LinearMap.ker (f06FixedWLinearMatrix cap 2 w).mulVecLin
      let s := Module.finrank K U
      ∃ W : Finset (Fin cs.length), (∀ a : U, ∀ j ∉ W, a.val j = 0) ∧
        s*(W.card-s)+(Module.finrank K (f06LinearAnnihilator cap 2 U)-1) <
          (f06SocleConstraintMatrix cap 2 m p w).rank := by
  classical
  let n := cs.length
  let cap := exponentOfList n cs
  let Q := f06SquareCoordinates cap
  let R := f06NonSquareCoordinates cap
  let q := Q.card
  let r := R.card
  have hcap : ∀ i, 1 ≤ cap i := f06PositiveCapOfList cs hcs
  have hsplit : q+r = n := by
    have hunion : Q ∪ R = Finset.univ := by
      ext i
      simp only [Finset.mem_union,Finset.mem_univ,iff_true]
      by_cases hi : cap i = 1
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      · have hp := hcap i
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    have hdisj : Disjoint Q R := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have h1 : cap i = 1 := (Finset.mem_filter.mp hi).2
      have h2 : 2 ≤ cap i := (Finset.mem_filter.mp hj).2
      omega
    rw [← Finset.card_union_of_disjoint hdisj,hunion,Finset.card_univ,Fintype.card_fin]
  have hr : n ≤ 5 → 0 < r := by
    intro hsmall
    by_contra! hz
    have hR : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    have h1 (i : Fin n) : cap i = 1 := by
      have hp := hcap i
      by_contra he
      have hm : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      rw [hR] at hm
      exact Finset.notMem_empty i hm
    have hw : f06Weight cap = n := by
      change (∑ i : Fin n, cap i) = n
      simp [h1]
    have hs := f06Weight_capsList cs
    change f06Weight cap = cs.sum at hs
    omega
  have hH : n.choose 2+r = f06PowerCount cs 2 := by
    rw [(f06PowerCount_degreeThree_arbitrary cs hcs).2.2.1]
    have hList : List.ofFn (fun i : Fin n => cap i) = cs := listOfExponent rfl
    have he : r = cs.countP (fun a => decide (2 ≤ a)) := by
      rw [← hList,List.countP_ofFn]
      simp only [decide_eq_true_eq]
      rfl
    change n.choose 2+r = n.choose 2+cs.countP (fun a => decide (2 ≤ a))
    rw [he]
  obtain ⟨hB1,hB2,hB3⟩ := f06B3IncidenceBudgets n q r hn hsplit hr
  rw [hH] at hB1 hB2 hB3
  dsimp only
  intro w hw
  let U := LinearMap.ker (f06FixedWLinearMatrix cap 2 w).mulVecLin
  let s := Module.finrank K U
  let Z := f06LinearAnnihilator cap 2 U
  let A := Module.finrank K Z
  have hD' : f06PowerCount cs 2 ≤ m*n+p := hD
  have hmem : w ∈ Z := by
    change ∀ a : U, f06LinearForm a.val * f06LayerRepresentative cap 2 w ∈ f06CapIdeal cap
    intro a
    exact (f06FixedWLinearMatrix_mem_ker cap 2 w a.val).mp a.property
  have hpos : 0 < A := by
    by_contra! hb
    have he : Z = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
    rw [he,Submodule.mem_bot] at hmem
    exact hw hmem
  have hR : (f06SocleConstraintMatrix cap 2 m p w).rank = m*(n-s)+p :=
    f06SocleConstraintMatrix_rank cap 2 m p w hw
  have hscale : f06PowerCount cs 2*(n-s) ≤ n*(m*(n-s)+p) := calc
    _ ≤ (m*n+p)*(n-s) := Nat.mul_le_mul_right _ hD'
    _ = n*(m*(n-s))+p*(n-s) := by ring
    _ ≤ n*(m*(n-s))+p*n := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
    _ = _ := by ring
  have hstrict (D : Nat) (h : n*D < f06PowerCount cs 2*(n-s)) :
      D < (f06SocleConstraintMatrix cap 2 m p w).rank := by
    rw [hR]
    by_contra! hb
    exact (not_le_of_gt (h.trans_le hscale)) (Nat.mul_le_mul_left n hb)
  change ∃ W : Finset (Fin n), (∀ a : U, ∀ j ∉ W, a.val j = 0) ∧
    s*(W.card-s)+(A-1) < (f06SocleConstraintMatrix cap 2 m p w).rank
  have huniv : ∀ a : U, ∀ j ∉ (Finset.univ : Finset (Fin n)), a.val j = 0 :=
    fun _ j hj => (hj (Finset.mem_univ j)).elim
  by_cases hs0 : s=0
  · have hA : A ≤ f06PowerCount cs 2 := by
      have hb := Submodule.finrank_le Z
      rwa [Module.finrank_fintype_fun_eq_card,f06BaselineLayer_card] at hb
    refine ⟨Finset.univ,huniv,?_⟩
    rw [hR,hs0,zero_mul,zero_add,Nat.sub_zero]
    omega
  have hs2 : s ≤ 2 := by
    by_contra! hb
    exact (Nat.ne_of_gt hpos) (f06LinearAnnihilator_zero_above_dimension cap 2 U hcap hb)
  have hs12 : s=1 ∨ s=2 := by omega
  rcases hs12 with hs1|hs2
  · by_cases hex : ∃ (a : U) (i : Fin n), 2 ≤ cap i ∧ a.val i ≠ 0
    · obtain ⟨a,i,hi,ha⟩ := hex
      have hA : A ≤ 1 := b3_nonsquare_line cap U hcap hs1 i hi a ha
      refine ⟨Finset.univ,huniv,?_⟩
      rw [hs1,one_mul,Finset.card_univ,Fintype.card_fin]
      have hh : n-1 < (f06SocleConstraintMatrix cap 2 m p w).rank :=
        hstrict _ (by rw [hs1]; exact hB2)
      omega
    · have hQ : ∀ a : U, ∀ i ∉ Q, a.val i=0 := by
        intro a i hi
        by_contra ha
        have hp := hcap i
        have hne : cap i ≠ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        exact hex ⟨a,i,by omega,ha⟩
      obtain ⟨S,_,hsub,hcard,_⟩ := f06SupportedGrassmannChart_covers Q U hQ
      have hq1 : 1 ≤ q := by
        have hcard' : S.card = s := hcard
        change 1 ≤ Q.card
        rw [← hs1,← hcard']
        exact Finset.card_le_card hsub
      have hA : A ≤ n-1 := (b3_square_annihilators cap U hcap hQ).1 hs1
      refine ⟨Q,hQ,?_⟩
      rw [hs1,one_mul]
      have hh : q+n-3 < (f06SocleConstraintMatrix cap 2 m p w).rank :=
        hstrict _ (by rw [hs1]; exact hB1)
      change q-1+(A-1) < _
      omega
  · have hQ : ∀ a : U, ∀ i ∉ Q, a.val i=0 := by
      intro a i hi
      have hne : cap i ≠ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have hp := hcap i
      exact f06Coordinate_eq_zero_of_pivotBudget cap 2 U hcap hpos i
        (by change 2 < s-1+cap i; omega) a
    have hA : A ≤ 1 := (b3_square_annihilators cap U hcap hQ).2 hs2
    refine ⟨Q,hQ,?_⟩
    rw [hs2]
    have hh : 2*(q-2) < (f06SocleConstraintMatrix cap 2 m p w).rank :=
      hstrict _ (by rw [hs2]; exact hB3)
    change 2*(q-2)+(A-1) < _
    omega

public theorem f06TopLinearMaxRank_B3_degreeTwo_of_three_le [Infinite K]
    (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a) (hn : 3 ≤ cs.length) (hN : 6 < cs.sum)
    (m p : Nat) :
    let cap := exponentOfList cs.length cs
    let N := f06Weight cap
    ∀ hb : 2+(N-2) = N,
    ∃ (g : Fin m → F06LayerIndex cap (N-3) → K) (a : Fin p → F06LayerIndex cap (N-2) → K),
      (f06TopLinearRelationMatrix cap 2 (N-2) (N-3) m p hb g a).rank =
        min (m*cs.length+p) (f06PowerCount cs 2) := by
  let cap := exponentOfList cs.length cs
  let N := f06Weight cap
  have hw : N = cs.sum := f06Weight_capsList cs
  have hd : 2+1+(N-3) = N := by omega
  dsimp only
  intro hb
  rw [← f06BaselineLayer_card cs 2]
  apply f06TopLinearMaxRank_of_surjectiveFamily
  intro q hq
  exact f06TopLinearSurjective_of_supportedBudgets cap 2 (N-2) (N-3) m q hb hd
    (b3_actual_budgets cs hcs hn hN m q ((f06BaselineLayer_card cs 2).ge.trans hq))

public theorem f06MonomialHilbert_attainedThree_of_three_le [Infinite K] [CharZero K]
    {ι : Type*} [Fintype ι] (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (hn : 3 ≤ cs.length) (hN : 6 < cs.sum)
    (b : ι → Nat) (hb : ∀ i, b i ≤ 3) (hmax : ∃ i, b i = 3) :
    F06MonomialHilbertProductFormula K cs b := by
  apply f06GenericHilbertSeries_of_middleWitnesses cs b 3 hN hb hmax
  intro u h1 h2 _
  have hu : u=2 := by omega
  subst u
  exact f06LateRankWitness_of_topLinearRank cs hcs b 2 (by omega) hb
    (f06TopLinearMaxRank_B3_degreeTwo_of_three_le cs hcs hn hN)

/-- All declared bounds through four in dimensions at least three. Both
the attained and unattained maxima are covered, as is an empty list. -/
public theorem f06JointRegularHilbert_boundedByFour_of_three_le [Infinite K] [CharZero K]
    {ι : Type*} [Fintype ι] (cs : List Nat) (hcs : ∀ a ∈ cs, 1 ≤ a)
    (hn : 3 ≤ cs.length) (b : ι → Nat) (B : Nat)
    (hB : B ≤ 4) (hN : 2*B < cs.sum) (hb : ∀ i, b i ≤ B) :
    F06JointRegularHilbertFormula K cs b := by
  classical
  by_cases h4 : ∃ i, b i = 4
  · have hB4 : B=4 := by obtain ⟨i,hi⟩ := h4; have := hb i; omega
    subst B
    exact f06JointRegularHilbert_attainedFour_of_three_le cs hcs hn hN b hb h4
  · have hb3 (i : ι) : b i ≤ 3 := by
      have hi := hb i
      have he : b i ≠ 4 := fun h => h4 ⟨i,h⟩
      omega
    apply f06JointHilbertProduct_with_regular cs b
    apply f06MonomialHilbertProduct_to_joint cs b B hN hb
    by_cases h3 : ∃ i, b i=3
    · have hB3 : 3 ≤ B := by obtain ⟨i,hi⟩ := h3; have := hb i; omega
      exact f06MonomialHilbert_attainedThree_of_three_le cs hcs hn (by omega) b hb3 h3
    · have hb2 (i : ι) : b i ≤ min B 2 := by
        have hi := hb3 i
        have he : b i ≠ 3 := fun h => h3 ⟨i,h⟩
        exact Nat.le_min.mpr ⟨hb i,by omega⟩
      have hN2 := (Nat.mul_le_mul_left 2 (Nat.min_le_left B 2)).trans_lt hN
      exact f06GenericHilbertSeries_boundedByTwo cs b (min B 2) hN2 hb2 (Nat.min_le_right _ _)

end PublicationFormalization.H1053
